import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s36210 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100066497314840) (lf 90117) (lf 90117)) (node (lf 3288670225) (lf 963856087935844376) (lf 3288670225) (lf 3288670225)) (node (lf 16174948553) (lf 88519813152776) (lf 16174948553) (lf 16174948553)) (node (lf 9445854496202495295672) (lf 10066640918) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 43433863667727) (lf 774711505823563816) (lf 43433863667727) (lf 43433863667727)) (node (lf 16711622839) (lf 8043600157037493141532) (lf 16711622839) (lf 16711622839)) (node (lf 5973401625) (lf 14093918290) (lf 5973401625) (lf 5973401625)) (node (lf 3244301) (lf 134148203626532) (lf 3244301) (lf 3244301))) (node (node (lf 50031738724379) (lf 1144013272338382900) (lf 50031738724379) (lf 50031738724379)) (node (lf 516157) (lf 9371927861033094037534) (lf 516157) (lf 516157)) (node (lf 1056857) (lf 74770146443272) (lf 1056857) (lf 1056857)) (node (lf 3522881) (lf 1108000964973576242) (lf 3522881) (lf 3522881))) (node (node (lf 1315079681447624741) (lf 963886879429279828) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 114912455614601) (lf 9297978763947629002798) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577896691) (lf 675618011847245838) (lf 16577896691) (lf 16577896691)) (lf 3162487))) (node (node (node (lf 40134926016521) (lf 756694358065217564) (lf 40134926016521) (lf 40134926016521)) (node (lf 168229171789875) (lf 819749693805658136) (lf 168229171789875) (lf 168229171789875)) (node (lf 1744981) (lf 130851413434382) (lf 1744981) (lf 1744981)) (node (lf 1711438235534524476) (lf 9076680872263355498518) (lf 1711438235534524476) (lf 1711438235534524476))) (node (node (lf 82209907356971112272592904) (lf 981877088682983464) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 137451705696443) (lf 8043708243428550230044) (lf 137451705696443) (lf 137451705696443)) (node (lf 52232909905947) (lf 1108013059601661985) (lf 52232909905947) (lf 52232909905947)) (node (lf 3490073) (lf 2048036) (lf 3490073) (lf 3490073))) (node (node (lf 981871590655615114) (lf 1144014371850010678) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1548465) (lf 7600959370658021179432) (lf 1548465) (lf 1548465)) (node (lf 66528037642313) (lf 1098953083654127624) (lf 66528037642313) (lf 66528037642313)) (node (lf 3539273) (lf 134153707094086) (lf 3539273) (lf 3539273))) (node (node (lf 57727112224777) (lf 1135026963804553306) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443753096) (lf 9371900851529957670964) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 139104664576181) (lf 1107963581577854990) (lf 139104664576181) (lf 139104664576181)) (lf 3391869))) (node (node (node (lf 9597722763) (lf 963859940924637212) (lf 9597722763) (lf 9597722763)) (node (lf 31339772698647) (lf 963872580610506776) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002018649834406084) (lf 127550328438817) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204578889919) (lf 1099009161029386262) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 7674638256168252850316) (lf 1080958479508570156) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685107381) (lf 6862972508620426952734) (lf 12685107381) (lf 12685107381)) (node (lf 8389369941) (lf 7748272096877392019464) (lf 8389369941) (lf 8389369941)) (node (lf 3195173) (lf 13288128550) (lf 3195173) (lf 3195173))) (node (node (lf 14832345229) (lf 927851487487967304) (lf 14832345229) (lf 14832345229)) (node (lf 1459212463857246212) (lf 9371927866530652176424) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 16980517069) (lf 1071984263790657544) (lf 16980517069) (lf 16980517069)) (node (lf 3424597) (lf 16779116648) (lf 3424597) (lf 3424597))) (node (node (lf 483375) (lf 918813493921251344) (lf 483375) (lf 483375)) (node (lf 44535523106831) (lf 9298113876334496874550) (lf 44535523106831) (lf 44535523106831)) (node (lf 1684412239320891446) (lf 1071965572495360014) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 734173610343907344))) (node (node (node (lf 95118293082253) (lf 900809546275553310) (lf 95118293082253) (lf 95118293082253)) (node (lf 1107989974287310998) (lf 8043492070646436053020) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 135804250415303) (lf 13153894433) (lf 135804250415303) (lf 135804250415303)) (node (lf 3187075) (lf 15973171226) (lf 3187075) (lf 3187075))) (node (node (lf 118209782210711) (lf 963877534318641198) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228309023) (lf 8043618172535514284062) (lf 4228309023) (lf 4228309023)) (node (lf 6376087639) (lf 1125982379341692936) (lf 6376087639) (lf 6376087639)) (node (lf 3162419) (lf 16779165734) (lf 3162419) (lf 3162419))) (node (node (lf 105014031999119) (lf 981896879892283468) (lf 105014031999119) (lf 105014031999119)) (node (lf 1646665) (lf 7822320301741961707564) (lf 1646665) (lf 1646665)) (node (lf 1974385) (lf 9395552268) (lf 1974385) (lf 1974385)) (lf 3178857)) (node (node (lf 11142112670088899641358) (lf 7895981161854204739600) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5436465225) (lf 9371900854828492554298) (lf 5436465225) (lf 5436465225)) (node (lf 113643749955258445950812216) (lf 693636809342795798) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 981874338628845584)))) (node (node (node (node (lf 13020446858) (lf 112161125400600) (lf 13020446858) (lf 13020446858)) (node (lf 11879702697) (lf 783713199668314136) (lf 11879702697) (lf 11879702697)) (node (lf 1728595) (lf 130852689346568) (lf 1728595) (lf 1728595)) (node (lf 139105067229403) (lf 1098960780235423766) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 96216999387275) (lf 819747502097350696) (lf 96216999387275) (lf 96216999387275)) (node (lf 1116994424628740264) (lf 7600896313666168111132) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 8120901705) (lf 17248878696) (lf 8120901705) (lf 8120901705)) (node (lf 3408145) (lf 1044942872669356068) (lf 3408145) (lf 3408145))) (node (node (lf 50031738707979) (lf 918834390481076278) (lf 50031738707979) (lf 50031738707979)) (node (lf 499761) (lf 7527055300772736909352) (lf 499761) (lf 499761)) (node (lf 1810649) (lf 945830694041731080) (lf 1810649) (lf 1810649)) (node (lf 3227973) (lf 9076689904751377694788) (lf 3227973) (lf 3227973))) (node (node (lf 30239724216359) (lf 1135023665269669972) (lf 30239724216359) (lf 30239724216359)) (node (lf 128107132035269) (lf 6863008549512073887796) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577880275) (lf 82472901722126) (lf 16577880275) (lf 16577880275)) (lf 3309943))) (node (node (node (lf 11275468937) (lf 810737553593761820) (lf 11275468937) (lf 11275468937)) (node (lf 33538661834789) (lf 954858784151683096) (lf 33538661834789) (lf 33538661834789)) (node (lf 12544308438262711230532) (lf 1107967980363235350) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 16980599029) (lf 9076689879462610255894) (lf 16980599029) (lf 16980599029))) (node (node (lf 79724190736521) (lf 1134999476013858856) (lf 79724190736521) (lf 79724190736521)) (node (lf 137451705688218) (lf 8043744272225569259548) (lf 137451705688218) (lf 137451705688218)) (node (lf 138003407855771) (lf 630578717978099720) (lf 138003407855771) (lf 138003407855771)) (node (lf 3375389) (lf 137454523580452) (lf 3375389) (lf 3375389))) (node (node (lf 1286173) (lf 954865386523361338) (lf 1286173) (lf 1286173)) (node (lf 1515681) (lf 9150485872852442087464) (lf 1515681) (lf 1515681)) (node (lf 1621361844068098120) (lf 8560172030501967134728) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3490125) (lf 1071984267951407174) (lf 3490125) (lf 3490125))) (node (node (lf 128104984289417) (lf 1135043456478969976) (lf 128104984289417) (lf 128104984289417)) (node (lf 1495245659191222340) (lf 7379535399074901999670) (lf 1495245659191222340) (lf 1495245659191222340)) (node (lf 139104664330421) (lf 891790796242862094) (lf 139104664330421) (lf 139104664330421)) (lf 3506557))) (node (node (node (lf 1155085) (lf 1080953531236483100) (lf 1155085) (lf 1155085)) (node (lf 30239992635415) (lf 963880277192015896) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426781003847) (lf 3355754529) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153061709118619838) (lf 1126035156840136726) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1474716) (lf 1144008874291871788) (lf 1474716) (lf 1474716)) (node (lf 12685058221) (lf 7896017198347805163550) (lf 12685058221) (lf 12685058221)) (node (lf 8389369885) (lf 9076437670186895654920) (lf 8389369885) (lf 8389369885)) (node (lf 3162407) (lf 137452241600550) (lf 3162407) (lf 3162407))) (node (node (lf 34636696870935) (lf 963880284506996808) (lf 34636696870935) (lf 34636696870935)) (node (lf 116561655931074) (lf 7527082324569524437036) (lf 116561655931074) (lf 116561655931074)) (node (lf 16913400012) (lf 1099009160089862152) (lf 16913400012) (lf 16913400012)) (node (lf 3473751) (lf 135256305746036) (lf 3473751) (lf 3473751))) (node (node (lf 1417261) (lf 7600761199080276983824) (lf 1417261) (lf 1417261)) (node (lf 12322848423588720590862) (lf 9371909859828724056118) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 136905775538359) (lf 15973072910) (lf 136905775538359) (lf 136905775538359)) (lf 783715955024183312))) (node (node (node (lf 774704907479523466) (lf 927831144039825438) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3825655861) (lf 9371657643955939688476) (lf 3825655861) (lf 3825655861)) (node (lf 118211661586583) (lf 945863684692525124) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293443) (lf 137454926643226) (lf 3293443) (lf 3293443))) (node (node (lf 117659959279767) (lf 1135002774548742190) (lf 117659959279767) (lf 117659959279767)) (node (lf 8523341855) (lf 9371783745845017919518) (lf 8523341855) (lf 8523341855)) (node (lf 6376054863) (lf 8559982879317617229832) (lf 6376054863) (lf 6376054863)) (node (lf 3309875) (lf 13153894450) (lf 3309875) (lf 3309875))) (node (node (lf 855771900802154638) (lf 1135019269370642508) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 40136939708425) (lf 7600977387255553949740) (lf 40136939708425) (lf 40136939708425)) (node (lf 13577380161131920359472) (lf 107761535320076) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3285391)) (node (node (lf 130854635831471) (lf 7822320286348798918672) (lf 130854635831471) (lf 130854635831471)) (node (lf 7583965261) (lf 9150566947541339553850) (lf 7583965261) (lf 7583965261)) (node (lf 136905775554777) (lf 1125984579304505366) (lf 136905775554777) (lf 136905775554777)) (lf 1135014318145765392)))) (node (node (node (node (lf 2483134469) (lf 119857706909720) (lf 2483134469) (lf 2483134469)) (node (lf 11879686289) (lf 981871586225405976) (lf 11879686289) (lf 11879686289)) (node (lf 185823505580115) (lf 725157614727577612) (lf 185823505580115) (lf 185823505580115)) (node (lf 140204578660539) (lf 10066739222) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 96217938911371) (lf 918826693899681832) (lf 96217938911371) (lf 96217938911371)) (node (lf 4228341811) (lf 9150422815860589019164) (lf 4228341811) (lf 4228341811)) (node (lf 14564384969) (lf 16375881844) (lf 14564384969) (lf 14564384969)) (node (lf 3522833) (lf 130855171833892) (lf 3522833) (lf 3522833))) (node (node (lf 102815008792731) (lf 954863187500105782) (lf 102815008792731) (lf 102815008792731)) (node (lf 401441) (lf 8043591156435308150824) (lf 401441) (lf 401441)) (node (lf 1777825) (lf 1107960283042988040) (lf 1777825) (lf 1777825)) (node (lf 3162439) (lf 134153572876356) (lf 3162439) (lf 3162439))) (node (node (lf 161631833538599) (lf 1080981569252753494) (lf 161631833538599) (lf 161631833538599)) (node (lf 128106595131529) (lf 7379535397975390371892) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727597867061) (lf 9076473702282449567758) (lf 68727597867061) (lf 68727597867061)) (lf 3424633))) (node (node (node (lf 109962438246537) (lf 900809546141335580) (lf 109962438246537) (lf 109962438246537)) (node (lf 64325524299813) (lf 918833285130780696) (lf 64325524299813) (lf 64325524299813)) (node (lf 134704470319301) (lf 10804838436) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980598973) (lf 15973138454) (lf 16980598973) (lf 16980598973))) (node (node (lf 114908697059465) (lf 819749701120606252) (lf 114908697059465) (lf 114908697059465)) (node (lf 4094124061) (lf 9371927859933582409756) (lf 4094124061) (lf 4094124061)) (node (lf 137453719216282) (lf 5534662808028219293704) (lf 137453719216282) (lf 137453719216282)) (node (lf 3490077) (lf 127550328553510) (lf 3490077) (lf 3490077))) (node (node (lf 85837127663781805736280076) (lf 1080966176089964602) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1614019) (lf 7896125290236420390952) (lf 1614019) (lf 1614019)) (node (lf 136905372803273) (lf 115457848393736) (lf 136905372803273) (lf 136905372803273)) (node (lf 3539279) (lf 127557442535506) (lf 3539279) (lf 3539279))) (node (node (lf 127555161366664) (lf 702640708586242064) (lf 127555161366664) (lf 127555161366664)) (node (lf 14027432133) (lf 8043618185729653817398) (lf 14027432133) (lf 14027432133)) (node (lf 1135041812513849524) (lf 130851413475342) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 3408255))) (node (node (node (lf 42334217707533) (lf 1144003926019784732) (lf 42334217707533) (lf 42334217707533)) (node (lf 65425170161703) (lf 6346391615862070296604) (lf 65425170161703) (lf 65425170161703)) (node (lf 65427317907479) (lf 115459526115366) (lf 65427317907479) (lf 65427317907479)) (node (lf 1056893) (lf 10335076378) (lf 1056893) (lf 1056893))) (node (node (lf 14228553884) (lf 900815593925050414) (lf 14228553884) (lf 14228553884)) (node (lf 16980091053) (lf 7600878300367170224158) (lf 16980091053) (lf 16980091053)) (node (lf 14832853149) (lf 675614714251886600) (lf 14832853149) (lf 14832853149)) (node (lf 3309863) (lf 16375513126) (lf 3309863) (lf 3309863))) (node (node (lf 86440483642843358226989070) (lf 1117002669690388552) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 179225630408775) (lf 7527091331768779194412) (lf 179225630408775) (lf 179225630408775)) (node (lf 140203907735759) (lf 1071934786035105804) (lf 140203907735759) (lf 140203907735759)) (node (lf 3318163) (lf 1108016365787070568) (lf 3318163) (lf 3318163))) (node (node (lf 33538124849165) (lf 6346391609265000529936) (lf 33538124849165) (lf 33538124849165)) (node (lf 131405532684431) (lf 7896107285733515526202) (lf 131405532684431) (lf 131405532684431)) (node (lf 140204310421719) (lf 9076743918260092289038) (lf 140204310421719) (lf 140204310421719)) (lf 900809545336029200))) (node (node (node (lf 918828892453732493) (lf 963877533244899358) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 3825639465) (lf 7600833263271384809500) (lf 3825639465) (lf 3825639465)) (node (lf 972895731106496662) (lf 13288128545) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3416479) (lf 15972220964) (lf 3416479) (lf 3416479))) (node (node (lf 10330573028833030774806) (lf 900818892459933748) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 17114325179) (lf 8043699237328807100446) (lf 17114325179) (lf 17114325179)) (node (lf 6375989279) (lf 882780298319003656) (lf 6375989279) (lf 6375989279)) (node (lf 3424567) (lf 1044943972181000242) (lf 3424567) (lf 3424567))) (node (node (lf 270361) (lf 963883583041880142) (lf 270361) (lf 270361)) (node (lf 57729259970569) (lf 9371864818334892130348) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175194289) (lf 15973056524) (lf 16175194289) (lf 16175194289)) (lf 3457393)) (node (node (lf 1450033) (lf 711654505045000216) (lf 1450033) (lf 1450033)) (node (lf 7583965201) (lf 88520082333708) (lf 7583965201) (lf 7583965201)) (node (lf 136905775325369) (lf 10066624534) (lf 136905775325369) (lf 136905775325369)) (lf 89620801110040)))) (node (node (node (node (lf 13745036271621) (lf 138551552344088) (lf 13745036271621) (lf 13745036271621)) (node (lf 16174686353) (lf 927833887449874456) (lf 16174686353) (lf 16174686353)) (node (lf 981902380739748034) (lf 1098966829160628236) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1135045111048782010) (lf 1107967979624480790) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 927828394321764490) (lf 954855490918711336) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11584834534455804051482) (lf 7600977378459460927516) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 16711885001) (lf 2105594) (lf 16711885001) (lf 16711885001)) (node (lf 3375385) (lf 15570108452) (lf 3375385) (lf 3375385))) (node (node (lf 120409073885339) (lf 1080963977066709046) (lf 120409073885339) (lf 120409073885339)) (node (lf 1564849) (lf 7896026211044618059816) (lf 1564849) (lf 1564849)) (node (lf 1990819) (lf 9127215112) (lf 1990819) (lf 1990819)) (node (lf 3342663) (lf 1126035159927144516) (lf 3342663) (lf 3342663))) (node (node (lf 22542605918217) (lf 1144031964036055126) (lf 22542605918217) (lf 22542605918217)) (node (lf 7969930299079227113608) (lf 7896107282434980642868) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1675407239156768820) (lf 78067876003854) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3539321))) (node (node (node (lf 106507) (lf 927831143905607708) (lf 106507) (lf 106507)) (node (lf 16443220149) (lf 954863182198259736) (lf 16443220149) (lf 16443220149)) (node (lf 16443449557) (lf 1318948) (lf 16443449557) (lf 16443449557)) (node (lf 1720445434923499582) (lf 8560235088593331830806) (lf 1720445434923499582) (lf 1720445434923499582))) (node (node (lf 114910844559501) (lf 927836092177694764) (lf 114910844559501) (lf 114910844559501)) (node (lf 8389107765) (lf 8043537107742221467678) (lf 8389107765) (lf 8389107765)) (node (lf 6241869901) (lf 639585917232857096) (lf 6241869901) (lf 6241869901)) (node (lf 3473695) (lf 13153894438) (lf 3473695) (lf 3473695))) (node (node (lf 14832345243) (lf 1144016570873266234) (lf 14832345243) (lf 14832345243)) (node (lf 46734412161093) (lf 8043735271623384268840) (lf 46734412161093) (lf 46734412161093)) (node (lf 136355549880520) (lf 135249057988616) (lf 136355549880520) (lf 136355549880520)) (node (lf 3293523) (lf 16778936402) (lf 3293523) (lf 3293523))) (node (node (lf 3959808045) (lf 783705503086870544) (lf 3959808045) (lf 3959808045)) (node (lf 13758931085) (lf 9298059833138968330294) (lf 13758931085) (lf 13758931085)) (node (lf 66528440148023) (lf 107761669537806) (lf 66528440148023) (lf 66528440148023)) (lf 3539327))) (node (node (node (lf 95117487743115) (lf 810737553727979550) (lf 95117487743115) (lf 95117487743115)) (node (lf 135802102669463) (lf 7526983236581629083676) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215052822) (lf 1318962) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2105597) (lf 107762474844186) (lf 2105597) (lf 2105597))) (node (node (lf 47832447000599) (lf 927837191689322542) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228341807) (lf 7527109338470707314718) (lf 4228341807) (lf 4228341807)) (node (lf 16980353229) (lf 8559964864919107715080) (lf 16980353229) (lf 16980353229)) (node (lf 3522857) (lf 130857453813798) (lf 3522857) (lf 3522857))) (node (node (lf 86441664369572614550765582) (lf 1144024269602144328) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 963883583378350274) (lf 7379535393577343860780) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 139654084813006) (lf 84671790792716) (lf 139654084813006) (lf 139654084813006)) (node (lf 3473761) (lf 1126035163148370036) (lf 3473761) (lf 3473761))) (node (node (lf 1433647) (lf 9297870661063897497616) (lf 1433647) (lf 1433647)) (node (lf 1071971074416623758) (lf 8043699252721969889338) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1117028513516011702) (lf 1108016359747272718) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 927848735286345744))) (node (node (node (lf 43433863553039) (lf 1116982328389730334) (lf 43433863553039) (lf 43433863553039)) (node (lf 8120639529) (lf 9297942725255005323292) (lf 8120639529) (lf 8120639529)) (node (lf 1777753) (lf 1044943972181000225) (lf 1777753) (lf 1777753)) (node (lf 3547567) (lf 108856349179940) (lf 3547567) (lf 3547567))) (node (node (lf 17044376608779) (lf 981883685752750132) (lf 17044376608779) (lf 17044376608779)) (node (lf 12819226783) (lf 8043744273325080887326) (lf 12819226783) (lf 12819226783)) (node (lf 778321) (lf 1044909887320260616) (lf 778321) (lf 778321)) (node (lf 3408193) (lf 1949746) (lf 3408193) (lf 3408193))) (node (node (lf 1319057) (lf 1117005968225271886) (lf 1319057) (lf 1319057)) (node (lf 119310502125765) (lf 8043744281021662281772) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175145169) (lf 9076842996352382992396) (lf 16175145169) (lf 16175145169)) (lf 3178869)) (node (node (lf 7583703087) (lf 837755296490422296) (lf 7583703087) (lf 7583703087)) (node (lf 14027448465) (lf 630578723279699976) (lf 14027448465) (lf 14027448465)) (node (lf 9445854497302812360920) (lf 1098960780235407382) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 107213926793240))))) (node (node (node (node (node (lf 17314168836) (lf 102265520603160) (lf 17314168836) (lf 17314168836)) (node (lf 7583703081) (lf 981870486713761816) (lf 7583703081) (lf 7583703081)) (node (lf 14027399313) (lf 10805641224) (lf 14027399313) (lf 14027399313)) (node (lf 140204713140467) (lf 945838390623125526) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 9961448981879765196810) (lf 783718705078321192) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 12416622761) (lf 9297978754052024352796) (lf 12416622761) (lf 12416622761)) (node (lf 5973385289) (lf 15570108449) (lf 5973385289) (lf 5973385289)) (node (lf 3211535) (lf 135247849472036) (lf 3211535) (lf 3211535))) (node (node (lf 32437673615371) (lf 837769597188259894) (lf 32437673615371) (lf 32437673615371)) (node (lf 516153) (lf 9372080983420424912926) (lf 516153) (lf 516153)) (node (lf 1056849) (lf 882780298319020040) (lf 1056849) (lf 1056849)) (node (lf 3547567) (lf 1108013059601662002) (lf 3547567) (lf 3547567))) (node (node (lf 1315075283132653572) (lf 963886881576763476) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 128107668906183) (lf 8043618181331607306286) (lf 128107668906183) (lf 128107668906183)) (node (lf 16846332147) (lf 675618011981463566) (lf 16846332147) (lf 16846332147)) (lf 3211639))) (node (node (node (lf 40134926082057) (lf 774708756574732316) (lf 40134926082057) (lf 40134926082057)) (node (lf 168229171806259) (lf 918828887084204056) (lf 168229171806259) (lf 168229171806259)) (node (lf 64327135158341) (lf 130851414220814) (lf 64327135158341) (lf 64327135158341)) (node (lf 14020102025498824769596) (lf 108861718052886) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 82209907429036952849072140) (lf 1080956280485314600) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1126004373065261210) (lf 9298086840443081441308) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1558297154291458074) (lf 1108019656671526945) (lf 1558297154291458074) (lf 1558297154291458074)) (node (lf 3522841) (lf 1108000964973576228) (lf 3522841) (lf 3522841))) (node (node (lf 981886983952629915) (lf 900822190994817082) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1548449) (lf 7822320299542938452008) (lf 1548449) (lf 1548449)) (node (lf 66528037642281) (lf 1107960283043086344) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375437) (lf 135253218738246) (lf 3375437) (lf 3375437))) (node (node (lf 57727649128457) (lf 1117024659922944112) (lf 57727649128457) (lf 57727649128457)) (node (lf 1679437) (lf 8043744285419708792884) (lf 1679437) (lf 1679437)) (node (lf 139104933028053) (lf 137448483225614) (lf 139104933028053) (lf 139104933028053)) (lf 3416479))) (node (node (node (lf 10403029131) (lf 963877533110681628) (lf 10403029131) (lf 10403029131)) (node (lf 34638307680295) (lf 981886979388424216) (lf 34638307680295) (lf 34638307680295)) (node (lf 1761367) (lf 127554154201124) (lf 1761367) (lf 1761367)) (node (lf 140204578824383) (lf 1108016360284143638) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 7674638256168252850312) (lf 1116987276527599660) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12685107373) (lf 7822203200455068467230) (lf 12685107373) (lf 12685107373)) (node (lf 6241820701) (lf 8559928836122088685576) (lf 6241820701) (lf 6241820701)) (node (lf 3260709) (lf 945864778902454310) (lf 3260709) (lf 3260709))) (node (node (lf 8117414157133615939724) (lf 954873083104755784) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 117111747322053) (lf 9372062974519473537064) (lf 117111747322053) (lf 117111747322053)) (node (lf 16980517037) (lf 9003056017858387312648) (lf 16980517037) (lf 16980517037)) (node (lf 3359063) (lf 16376512628) (lf 3359063) (lf 3359063))) (node (node (lf 385035) (lf 954842291477086224) (lf 385035) (lf 385035)) (node (lf 52232104501263) (lf 9371900852629469298742) (lf 52232104501263) (lf 52232104501263)) (node (lf 1684415537855774774) (lf 9076689875064563744782) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 756694357259911184))) (node (node (node (lf 112710479126669) (lf 900827138461597726) (lf 112710479126669) (lf 112710479126669)) (node (lf 135252279746710) (lf 8855148809891132719132) (lf 135252279746710) (lf 135252279746710)) (node (lf 119311441649815) (lf 13154656324) (lf 119311441649815) (lf 119311441649815)) (node (lf 3195139) (lf 134150754304026) (lf 3195139) (lf 3195139))) (node (node (lf 12215107735) (lf 981880387217866798) (lf 12215107735) (lf 12215107735)) (node (lf 8523341879) (lf 8855274911780210950174) (lf 8523341879) (lf 8523341879)) (node (lf 6376087631) (lf 693629111821877256) (lf 6376087631) (lf 6376087631)) (node (lf 3195187) (lf 1108019656671526950) (lf 3195187) (lf 3195187))) (node (node (lf 720663361889681550) (lf 1080976071694614604) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 44535120453701) (lf 7896107278036934131756) (lf 44535120453701) (lf 44535120453701)) (node (lf 1657395039200673872) (lf 1107962482066243596) (lf 1657395039200673872) (lf 1657395039200673872)) (lf 3211625)) (node (node (lf 131403519221903) (lf 7822203192758487072784) (lf 131403519221903) (lf 131403519221903)) (node (lf 7583965263) (lf 8043744288718243676218) (lf 7583965263) (lf 7583965263)) (node (lf 113643749955258445145505848) (lf 84672461881366) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 1080953530431176720)))) (node (node (node (node (lf 872488965) (lf 113260637044760) (lf 872488965) (lf 872488965)) (node (lf 11879702673) (lf 810734797835190296) (lf 11879702673) (lf 11879702673)) (node (lf 50033618231379) (lf 1098966828892192776) (lf 50033618231379) (lf 50033618231379)) (node (lf 139105067229371) (lf 1107967979624382486) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 96217938927759) (lf 837761900606865448) (lf 96217938927759) (lf 96217938927759)) (node (lf 1531963) (lf 7822257242551085383708) (lf 1531963) (lf 1531963)) (node (lf 5973286937) (lf 1949857) (lf 5973286937) (lf 5973286937)) (node (lf 3440913) (lf 13288128548) (lf 3440913) (lf 3440913))) (node (node (lf 10404224882845128286218) (lf 918841538581725238) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1056829) (lf 7822203205952626606120) (lf 1056829) (lf 1056829)) (node (lf 1810641) (lf 1044909887320277000) (lf 1810641) (lf 1810641)) (node (lf 3260741) (lf 115461874925636) (lf 3260741) (lf 3260741))) (node (node (lf 1324087980348211239) (lf 1135023667417153620) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 114912455598217) (lf 7379517383576880857140) (lf 114912455598217) (lf 114912455598217)) (node (lf 16846315731) (lf 7748308128972945932302) (lf 16846315731) (lf 16846315731)) (lf 3342711))) (node (node (node (lf 13422952585) (lf 819744752848519196) (lf 13422952585) (lf 13422952585)) (node (lf 64325524299827) (lf 819754091852234776) (lf 64325524299827) (lf 64325524299827)) (node (lf 119311307530437) (lf 137449759227926) (lf 119311307530437) (lf 119311307530437)) (node (lf 139105067245789) (lf 1126008768560676886) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 97316511015053) (lf 1135014319756378152) (lf 97316511015053) (lf 97316511015053)) (node (lf 1548349) (lf 8855419025868775440412) (lf 1548349) (lf 1548349)) (node (lf 137453719216338) (lf 7231754255613330292744) (lf 137453719216338) (lf 137453719216338)) (node (lf 3391773) (lf 135255903092772) (lf 3391773) (lf 3391773))) (node (node (lf 33537051025421) (lf 963872585778118714) (lf 33537051025421) (lf 33537051025421)) (node (lf 1450145) (lf 9371846801737359360040) (lf 1450145) (lf 1450145)) (node (lf 1621361844068098088) (lf 1071964472581062664) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3359055) (lf 9003056051943247773766) (lf 3359055) (lf 3359055))) (node (node (lf 128105521160329) (lf 1144050655733727352) (lf 128105521160329) (lf 128105521160329)) (node (lf 12249052440094493409292) (lf 7527109351664846848054) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1135043461982863572) (lf 9529769998) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 3539325))) (node (node (node (lf 42334217674763) (lf 1116982328255512604) (lf 42334217674763) (lf 42334217674763)) (node (lf 65424633258023) (lf 981894675969933336) (lf 65424633258023) (lf 65424633258023)) (node (lf 47834326425623) (lf 311329) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153061709118554302) (lf 84664945770522) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 1736860) (lf 810743601377476654) (lf 1736860) (lf 1736860)) (node (lf 12685058205) (lf 8043591150937750011934) (lf 12685058205) (lf 12685058205)) (node (lf 14832853205) (lf 1125977981295116296) (lf 14832853205) (lf 14832853205)) (node (lf 3211559) (lf 14093533222) (lf 3211559) (lf 3211559))) (node (node (lf 52228882915351) (lf 981894680869027912) (lf 52228882915351) (lf 52228882915351)) (node (lf 116561924366530) (lf 7896017206044386557996) (lf 116561924366530) (lf 116561924366530)) (node (lf 16913399980) (lf 137454926495752) (lf 16913399980) (lf 16913399980)) (node (lf 3539287) (lf 16779214964) (lf 3539287) (lf 3539287))) (node (node (lf 3288703013) (lf 7895909104260166680592) (lf 3288703013) (lf 3288703013)) (node (lf 131405666967751) (lf 9371927874227233570870) (lf 131405666967751) (lf 131405666967751)) (node (lf 140204444672215) (lf 134149948997646) (lf 140204444672215) (lf 140204444672215)) (lf 810737552788455440))) (node (node (node (lf 918820095555379338) (lf 954852741804097566) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 3825655849) (lf 6862945485923151052828) (lf 3825655849) (lf 3825655849)) (node (lf 135804116164759) (lf 945863682545041476) (lf 135804116164759) (lf 135804116164759)) (node (lf 3318163) (lf 3355754532) (lf 3318163) (lf 3318163))) (node (node (lf 117659959279767) (lf 1144009973803499566) (lf 117659959279767) (lf 117659959279767)) (node (lf 12819325111) (lf 7896107270340352737310) (lf 12819325111) (lf 12819325111)) (node (lf 8523604055) (lf 9002704737087451774984) (lf 8523604055) (lf 8523604055)) (node (lf 3326259) (lf 945863679390810162) (lf 3326259) (lf 3326259))) (node (node (lf 1318945) (lf 1144026466477916236) (lf 1318945) (lf 1318945)) (node (lf 44535120453641) (lf 7822338316140471222316) (lf 44535120453641) (lf 44535120453641)) (node (lf 13577380161131920359472) (lf 108861046964236) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3375473)) (node (node (lf 130853696299150) (lf 8043681215233716191248) (lf 130853696299150) (lf 130853696299150)) (node (lf 5436448785) (lf 9298140900131284402234) (lf 5436448785) (lf 5436448785)) (node (lf 136905775554745) (lf 82465922514966) (lf 136905775554745) (lf 136905775554745)) (lf 1144003925214478352)))) (node (node (node (node (lf 4630618117) (lf 131952334995480) (lf 4630618117) (lf 4630618117)) (node (lf 16174686381) (lf 774711497837576216) (lf 16174686381) (lf 16174686381)) (node (lf 185823505596499) (lf 9395511308) (lf 185823505596499) (lf 185823505596499)) (node (lf 1144052860663513306) (lf 945838390623223830) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 113810124955787) (lf 918841537642201128) (lf 113810124955787) (lf 113810124955787)) (node (lf 34638576115739) (lf 9297996768450533867548) (lf 34638576115739) (lf 34638576115739)) (node (lf 16711885015) (lf 16375619700) (lf 16711885015) (lf 16711885015)) (node (lf 3211543) (lf 1107994367903711268) (lf 3211543) (lf 3211543))) (node (node (lf 120407194837147) (lf 963870386754863158) (lf 120407194837147) (lf 120407194837147)) (node (lf 96718788214909369626001440) (lf 9371756729744811786280) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1712289) (lf 137448080588808) (lf 1712289) (lf 1712289)) (node (lf 3211591) (lf 135253084520516) (lf 3211591) (lf 3211591))) (node (node (lf 1384489) (lf 1117010366271782998) (lf 1384489) (lf 1384489)) (node (lf 128107132035209) (lf 7896044232040197341236) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528305913909) (lf 1125982379744346126) (lf 66528305913909) (lf 66528305913909)) (lf 3449251))) (node (node (node (lf 1138699) (lf 900827138327379996) (lf 1138699) (lf 1138699)) (node (lf 11363464596172608782372) (lf 954862082686615576) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14295916741) (lf 3355738145) (lf 14295916741) (lf 14295916741)) (node (lf 16980549853) (lf 134150485868566) (lf 16980549853) (lf 16980549853))) (node (node (lf 114910844559503) (lf 837764099630121004) (lf 114910844559503) (lf 114910844559503)) (node (lf 8389107771) (lf 9372080982320913285148) (lf 8389107771) (lf 8389107771)) (node (lf 137453652033690) (lf 5682236760618164142088) (lf 137453652033690) (lf 137453652033690)) (node (lf 3359007) (lf 15972319270) (lf 3359007) (lf 3359007))) (node (node (lf 10478164998020239958028) (lf 1116994973108994106) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1630403) (lf 8043699242826365239336) (lf 1630403) (lf 1630403)) (node (lf 136905372803241) (lf 127552476479496) (lf 136905372803241) (lf 136905372803241)) (node (lf 3162451) (lf 15973630034) (lf 3162451) (lf 3162451))) (node (node (lf 127555698237576) (lf 711647907975200784) (lf 127555698237576) (lf 127555698237576)) (node (lf 14027432077) (lf 7822320307239519846454) (lf 14027432077) (lf 14027432077)) (node (lf 2023543) (lf 1098956382188912654) (lf 2023543) (lf 2023543)) (lf 3441023))) (node (node (node (lf 42334217805837) (lf 756694358199435294) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424633159703) (lf 6715326497336932417564) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426780905495) (lf 127554154201126) (lf 65426780905495) (lf 65426780905495)) (node (lf 1056889) (lf 10335174682) (lf 1056889) (lf 1056889))) (node (node (lf 1237015) (lf 900827139535339566) (lf 1237015) (lf 1237015)) (node (lf 16980091037) (lf 8043600158137004769310) (lf 16980091037) (lf 16980091037)) (node (lf 14832804045) (lf 7231799291609604079624) (lf 14832804045) (lf 14832804045)) (node (lf 3326247) (lf 16509747238) (lf 3326247) (lf 3326247))) (node (node (lf 86441664234464075638292494) (lf 1135017068199903304) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 179226167279687) (lf 7822239236948668891180) (lf 179226167279687) (lf 179226167279687)) (node (lf 140203907735727) (lf 82472767504396) (lf 140203907735727) (lf 140203907735727)) (node (lf 3375457) (lf 137454927282280) (lf 3375457) (lf 3375457))) (node (node (lf 11879686285) (lf 6862900443329807499280) (lf 11879686285) (lf 11879686285)) (node (lf 130855844044998) (lf 8043681238323460374586) (lf 130855844044998) (lf 130855844044998)) (node (lf 140204310192311) (lf 1071984264193310734) (lf 140204310192311) (lf 140204310192311)) (lf 900827137522073616))) (node (node (node (lf 1171471) (lf 981874339568369694) (lf 1171471) (lf 1171471)) (node (lf 3825639449) (lf 8043555121041219354652) (lf 3825639449) (lf 3825639449)) (node (lf 1108004270019068054) (lf 13288874054) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3449251) (lf 135247849373732) (lf 3449251) (lf 3449251))) (node (node (lf 84628054252200188107210760) (lf 918833290969448500) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12819292335) (lf 9298086841542593069086) (lf 12819292335) (lf 12819292335)) (node (lf 8523603999) (lf 891787497707962376) (lf 8523603999) (lf 8523603999)) (node (lf 3391803) (lf 1107994367903711282) (lf 3391803) (lf 3391803))) (node (node (lf 270353) (lf 981897979403911246) (lf 270353) (lf 270353)) (node (lf 99135754527527676485877768) (lf 7896161321232462676012) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132507192074449) (lf 134149814779916) (lf 132507192074449) (lf 132507192074449)) (lf 3482023)) (node (node (lf 3288719405) (lf 756690501989793816) (lf 3288719405) (lf 3288719405)) (node (lf 14027448525) (lf 1319041) (lf 14027448525) (lf 14027448525)) (node (lf 136905641238745) (lf 945838390623109142) (lf 136905641238745) (lf 136905641238745)) (lf 107212987154456)))) (node (node (node (node (lf 40133852209157) (lf 139648916504600) (lf 40133852209157) (lf 40133852209157)) (node (lf 8855234388183685070992) (lf 954855485616750616) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1089988771796639938) (lf 9529729038) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 1144052310303523002) (lf 7305793441184017317910) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 927837190414786698) (lf 954870334661230632) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 138001394393243) (lf 7822338307344378200092) (lf 138001394393243) (lf 138001394393243)) (node (lf 1117012018962530504) (lf 1044950569250865185) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3408153) (lf 1949732) (lf 3408153) (lf 3408153))) (node (node (lf 102815008776331) (lf 1116992774085738550) (lf 102815008776331) (lf 102815008776331)) (node (lf 1564833) (lf 9297978760649094119464) (lf 1564833) (lf 1564833)) (node (lf 1597603) (lf 945830694041829384) (lf 1597603) (lf 1597603)) (node (lf 3424585) (lf 115462009143366) (lf 3424585) (lf 3424585))) (node (node (lf 57727112241189) (lf 1144031966183538774) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560226109437932765320) (lf 9371846808334429126708) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1675405039931916340) (lf 9529753614) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3187075))) (node (node (node (lf 1812062219) (lf 927848736091652124) (lf 1812062219) (lf 1812062219)) (node (lf 134153036562613) (lf 963870381587218456) (lf 134153036562613) (lf 134153036562613)) (node (lf 14832804037) (lf 2105380) (lf 14832804037) (lf 14832804037)) (node (lf 1720445434923302974) (lf 9076743922658138800150) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 114910844559497) (lf 954857689941966892) (lf 114910844559497) (lf 114910844559497)) (node (lf 4094009373) (lf 6862963501421172195358) (lf 4094009373) (lf 4094009373)) (node (lf 8389369947) (lf 7231763262812585050120) (lf 8389369947) (lf 8389369947)) (node (lf 3490079) (lf 1044942872669356070) (lf 3490079) (lf 3490079))) (node (node (lf 103914386186381) (lf 918844286085726280) (lf 103914386186381) (lf 103914386186381)) (node (lf 46734143692805) (lf 9371900844932887904296) (lf 46734143692805) (lf 46734143692805)) (node (lf 136355549880488) (lf 16778330120) (lf 136355549880488) (lf 136355549880488)) (node (lf 3342675) (lf 15973810280) (lf 3342675) (lf 3342675))) (node (node (lf 385069) (lf 810727101253746704) (lf 385069) (lf 385069)) (node (lf 14832738445) (lf 9371846809433940754486) (lf 14832738445) (lf 14832738445)) (node (lf 69826975031351) (lf 1071964472983715854) (lf 69826975031351) (lf 69826975031351)) (lf 89619861536784))) (node (node (node (lf 112709673787531) (lf 819744752982736926) (lf 112709673787531) (lf 112709673787531)) (node (lf 135802505322647) (lf 7600770212876601507868) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311441748167) (lf 1056818) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105593) (lf 108861986488346) (lf 2105593) (lf 2105593))) (node (node (lf 47832447049751) (lf 927848737299611694) (lf 47832447049751) (lf 47832447049751)) (node (lf 4228341791) (lf 7600896314765679738910) (lf 4228341791) (lf 4228341791)) (node (lf 14832738461) (lf 1071939183813246984) (lf 14832738461) (lf 14832738461)) (node (lf 3244331) (lf 1108013059601661990) (lf 3244331) (lf 3244331))) (node (node (lf 87421577519247) (lf 927853684363739212) (lf 87421577519247) (lf 87421577519247)) (node (lf 113263121064130) (lf 7527109346167288709164) (lf 113263121064130) (lf 113263121064130)) (node (lf 139654084812974) (lf 882782497342259212) (lf 139654084812974) (lf 139654084812974)) (lf 3490145)) (node (node (lf 3288719399) (lf 6420223621556246741008) (lf 3288719399) (lf 3288719399)) (node (lf 130855776862350) (lf 9371864826031473524794) (lf 130855776862350) (lf 130855776862350)) (node (lf 1144050111280234678) (lf 137454926544910) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 954852740864573456))) (node (node (node (lf 25840603750411) (lf 1134996726899245086) (lf 25840603750411) (lf 25840603750411)) (node (lf 8120639513) (lf 8043591149838238384156) (lf 8120639513) (lf 8120639513)) (node (lf 5973401685) (lf 1107994367903711265) (lf 5973401685) (lf 5973401685)) (node (lf 3383707) (lf 409636) (lf 3383707) (lf 3383707))) (node (node (lf 32437673631771) (lf 1080962877555081268) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325167) (lf 8855419026968287068190) (lf 17114325167) (lf 17114325167)) (node (lf 761945) (lf 130851010805768) (lf 761945) (lf 761945)) (node (lf 3440961) (lf 16375513138) (lf 3440961) (lf 3440961))) (node (node (lf 29140078370853) (lf 1135020366734786638) (lf 29140078370853) (lf 29140078370853)) (node (lf 128106595147973) (lf 9371909854331165917228) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175145137) (lf 9076897039547911536652) (lf 16175145137) (lf 16175145137)) (lf 3277173)) (node (node (lf 3288703017) (lf 900805692213133336) (lf 3288703017) (lf 3288703017)) (node (lf 14027432137) (lf 725162012505718792) (lf 14027432137) (lf 14027432137)) (node (lf 9445854497302812360888) (lf 1107967979624366102) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 95668450738200))))) (node (node (node (node (node (lf 1335435) (lf 107214866432024) (lf 1335435) (lf 1335435)) (node (lf 7583703057) (lf 756691601501437976) (lf 7583703057) (lf 7583703057)) (node (lf 16174948497) (lf 945844441561317384) (lf 16174948497) (lf 16174948497)) (node (lf 140204713140443) (lf 1044917583901671446) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 9961593105863934074890) (lf 878297596123529256) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 16711622837) (lf 7379535384781250838556) (lf 16711622837) (lf 16711622837)) (node (lf 8120901717) (lf 15570575464) (lf 8120901717) (lf 8120901717)) (node (lf 3244303) (lf 13153894436) (lf 3244303) (lf 3244303))) (node (node (lf 50029859659787) (lf 900819991971561526) (lf 50029859659787) (lf 50029859659787)) (node (lf 516145) (lf 7895981175048344272936) (lf 516145) (lf 516145)) (node (lf 663585) (lf 891787497707978760) (lf 663585) (lf 663585)) (node (lf 3178821) (lf 137455463219250) (lf 3178821) (lf 3178821))) (node (node (lf 1315079681179164676) (lf 981901277938794580) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 119310502125705) (lf 7822320302841473335342) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443662547) (lf 675618012786769934) (lf 16443662547) (lf 16443662547)) (lf 3252619))) (node (node (node (lf 9740205152083120300036) (lf 878296495806578716) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1482805) (lf 954857684640038936) (lf 1482805) (lf 1482805)) (node (lf 12544200349672429731908) (lf 10805755926) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1711438235534327868) (lf 7748524306153106620438) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 82209907429036952849072136) (lf 1080971124227833896) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1126004373065261210) (lf 8043735265026314502172) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 138003542139091) (lf 630578717038575624) (lf 138003542139091) (lf 138003542139091)) (node (lf 3195163) (lf 130857453813796) (lf 3195163) (lf 3195163))) (node (node (lf 981886983818403978) (lf 918836589504331834) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 2105533) (lf 7896107275837910876200) (lf 2105533) (lf 2105533)) (node (lf 62129453998121) (lf 137448080687112) (lf 62129453998121) (lf 62129453998121)) (node (lf 3391821) (lf 16778838086) (lf 3391821) (lf 3391821))) (node (node (lf 89464347826477860678582280) (lf 1135039058432458864) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 44535388872717) (lf 9371909858729212428340) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104933028021) (lf 78068681326606) (lf 139104933028021) (lf 139104933028021)) (lf 3441021))) (node (node (node (lf 10403045515) (lf 981874339434151964) (lf 10403045515) (lf 10403045515)) (node (lf 34638307680279) (lf 1144016568389681176) (lf 34638307680279) (lf 34638307680279)) (node (lf 48934106587207) (lf 134151224066084) (lf 48934106587207) (lf 48934106587207)) (node (lf 140204310388927) (lf 137454926610454) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 7674638256168252833928) (lf 1135001675037114412) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12685107357) (lf 9297942726354516951070) (lf 12685107357) (lf 12685107357)) (node (lf 8389369933) (lf 1071934785766670344) (lf 8389369933) (lf 8389369933)) (node (lf 3309861) (lf 1044943972181000230) (lf 3309861) (lf 3309861))) (node (node (lf 1302559) (lf 954873085252239432) (lf 1302559) (lf 1302559)) (node (lf 954875284611965122) (lf 7379481350381815316524) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 16174915757) (lf 9076842994153359736840) (lf 16174915757) (lf 16174915757)) (node (lf 3408215) (lf 16510730358) (lf 3408215) (lf 3408215))) (node (node (lf 483339) (lf 5829873768000938803216) (lf 483339) (lf 483339)) (node (lf 12322848423588720590862) (lf 8043744286519220420662) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 140204444672243) (lf 115458251046926) (lf 140204444672243) (lf 140204444672243)) (lf 878294295977984016))) (node (node (node (lf 112711552868493) (lf 918823944785068062) (lf 112711552868493) (lf 112711552868493)) (node (lf 135252682399894) (lf 9150296715071022415900) (lf 135252682399894) (lf 135252682399894)) (node (lf 135804250415255) (lf 13154394180) (lf 135804250415255) (lf 135804250415255)) (node (lf 3219847) (lf 135250265948186) (lf 3219847) (lf 3219847))) (node (node (lf 14362591383) (lf 1080959579020197934) (lf 14362591383) (lf 14362591383)) (node (lf 4228243487) (lf 9150422816960100646942) (lf 4228243487) (lf 4228243487)) (node (lf 8523604059) (lf 7231817306008113594376) (lf 8523604059) (lf 8523604059)) (node (lf 3227955) (lf 137455463219238) (lf 3227955) (lf 3227955))) (node (node (lf 855771900802187414) (lf 1117004868713644108) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 48933166964805) (lf 8043681230626878980140) (lf 48933166964805) (lf 48933166964805)) (node (lf 1657395039200673840) (lf 9395650572) (lf 1657395039200673840) (lf 1657395039200673840)) (lf 3309929)) (node (node (lf 131404458745999) (lf 9297978747454954586128) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436465169) (lf 9371909862027747311674) (lf 5436465169) (lf 5436465169)) (node (lf 113643749955257345633878072) (lf 1071941383776059414) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 1116982327450206224)))) (node (node (node (node (lf 2483101701) (lf 116559171977240) (lf 2483101701) (lf 2483101701)) (node (lf 16174686383) (lf 837756396002066456) (lf 16174686383) (lf 16174686383)) (node (lf 1522266157846528083) (lf 1107960283781840904) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139105067032763) (lf 882787994900512790) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 113810124972175) (lf 900812295390167080) (lf 113810124972175) (lf 113810124972175)) (node (lf 33539064487963) (lf 8043618171436002656284) (lf 33539064487963) (lf 33539064487963)) (node (lf 8120901657) (lf 2105582) (lf 8120901657) (lf 8120901657)) (node (lf 3457297) (lf 945864778902454308) (lf 3457297) (lf 3457297))) (node (node (lf 10404369013426501148682) (lf 927841589735833654) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 466993) (lf 7379508369780556333096) (lf 466993) (lf 466993)) (node (lf 1810593) (lf 130851010822152) (lf 1810593) (lf 1810593)) (node (lf 3293509) (lf 127556503011396) (lf 3293509) (lf 3293509))) (node (node (lf 161631296618535) (lf 1144030864524427348) (lf 161631296618535) (lf 161631296618535)) (node (lf 128107668906181) (lf 7896026217641687826484) (lf 128107668906181) (lf 128107668906181)) (node (lf 2007157) (lf 8559964868217642598414) (lf 2007157) (lf 2007157)) (lf 3375481))) (node (node (node (lf 109962438246537) (lf 837759151358033948) (lf 109962438246537) (lf 109962438246537)) (node (lf 64324987412517) (lf 837768490630152216) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564368595) (lf 10335035418) (lf 14564368595) (lf 14564368595)) (node (lf 139105067245757) (lf 115458787917846) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 114908697059469) (lf 1144006675268616232) (lf 114908697059469) (lf 114908697059469)) (node (lf 4094124085) (lf 9150566931048665137180) (lf 4094124085) (lf 4094124085)) (node (lf 120960977617050) (lf 76974940848136) (lf 120960977617050) (lf 120960977617050)) (node (lf 3440925) (lf 16779165732) (lf 3440925) (lf 3440925))) (node (node (lf 51129237069837) (lf 981886984287633466) (lf 51129237069837) (lf 51129237069837)) (node (lf 2105521) (lf 7600977385056530694184) (lf 2105521) (lf 2105521)) (node (lf 1621357445551554600) (lf 108860778528776) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3457359) (lf 9076843028238220197958) (lf 3457359) (lf 3457359))) (node (node (lf 101166882300040) (lf 1144052854756982908) (lf 101166882300040) (lf 101166882300040)) (node (lf 1495245659191222284) (lf 7822257256844736544822) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 1135043461982863540) (lf 945833992576614414) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 3359103))) (node (node (node (lf 24740957921293) (lf 1134996726765027356) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424633258007) (lf 1144050653250650136) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426781003799) (lf 1318950) (lf 65426781003799) (lf 65426781003799)) (node (lf 1153061708850118846) (lf 10335059994) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 14228553884) (lf 819750800632234030) (lf 14228553884) (lf 14228553884)) (node (lf 16980091061) (lf 6863008537417445982238) (lf 16980091061) (lf 16980091061)) (node (lf 14832853197) (lf 675614713312362504) (lf 14832853197) (lf 14832853197)) (node (lf 3227943) (lf 15570108454) (lf 3227943) (lf 3227943))) (node (node (lf 52228882915343) (lf 1080973872671359048) (lf 52228882915343) (lf 52228882915343)) (node (lf 1630279) (lf 9371756731943835041836) (lf 1630279) (lf 1630279)) (node (lf 16107798700) (lf 1126035155900612616) (lf 16107798700) (lf 16107798700)) (node (lf 3359067) (lf 16779231350) (lf 3359067) (lf 3359067))) (node (node (lf 4094009381) (lf 8043483056850111528976) (lf 4094009381) (lf 4094009381)) (node (lf 114912858267791) (lf 9298239977124063477814) (lf 114912858267791) (lf 114912858267791)) (node (lf 140204444672183) (lf 135249460641806) (lf 140204444672183) (lf 140204444672183)) (lf 819744752043212816))) (node (node (node (lf 918828891648401546) (lf 954870333990141982) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3825655833) (lf 8043537106642709839900) (lf 3825655833) (lf 3825655833)) (node (lf 135804116066455) (lf 1107993268392067105) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326211) (lf 107756703236132) (lf 3326211) (lf 3326211))) (node (node (lf 10330428900450345598984) (lf 819754099167117364) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12819325103) (lf 8043681222930297585694) (lf 12819325103) (lf 12819325103)) (node (lf 6376054815) (lf 74769341120520) (lf 6376054815) (lf 6376054815)) (node (lf 3391797) (lf 1044942872669356082) (lf 3391797) (lf 3391797))) (node (node (lf 270367) (lf 954876381639639118) (lf 270367) (lf 270367)) (node (lf 57729259986953) (lf 7896125292435443646508) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194345) (lf 115458116829196) (lf 16175194345) (lf 16175194345)) (lf 3408241)) (node (node (lf 1071961176731410574) (lf 7600977371862391160848) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7583965257) (lf 9371927876426256826426) (lf 7583965257) (lf 7583965257)) (node (lf 136905775456473) (lf 82466727821334) (lf 136905775456473) (lf 136905775456473)) (lf 89620666875928)))) (node (node (node (node (lf 4630814725) (lf 136350381572120) (lf 4630814725) (lf 4630814725)) (node (lf 11879653521) (lf 783718697226534936) (lf 11879653521) (lf 11879653521)) (node (lf 120410953392339) (lf 10805673996) (lf 120410953392339) (lf 120410953392339)) (node (lf 1144052860663513274) (lf 130851950444566) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 113811198828687) (lf 927833893154439208) (lf 113811198828687) (lf 113811198828687)) (node (lf 4228341787) (lf 9371783744745506291740) (lf 4228341787) (lf 4228341787)) (node (lf 14564368585) (lf 17248977012) (lf 14564368585) (lf 14564368585)) (node (lf 3277079) (lf 137452241600548) (lf 3277079) (lf 3277079))) (node (node (lf 102814874558603) (lf 963877534855512118) (lf 102814874558603) (lf 102814874558603)) (node (lf 1564861) (lf 6863008542915004121128) (lf 1564861) (lf 1564861)) (node (lf 1153042465383121056) (lf 882780298319118344) (lf 1153042465383121056) (lf 1153042465383121056)) (node (lf 3260743) (lf 16778821700) (lf 3260743) (lf 3260743))) (node (node (lf 26940786663461) (lf 1135024764781297750) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107668906121) (lf 8043618184630142189620) (lf 128107668906121) (lf 128107668906121)) (node (lf 68727329169461) (lf 1071941383239188494) (lf 68727329169461) (lf 68727329169461)) (lf 3473785))) (node (node (node (lf 1006739467) (lf 918823944650850332) (lf 1006739467) (lf 1006739467)) (node (lf 11363716799950966136868) (lf 963869282075574296) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16443416787) (lf 8657453092) (lf 16443416787) (lf 16443416787)) (node (lf 9445872513900345000124) (lf 135249997512726) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 97316510998665) (lf 900814494413422636) (lf 97316510998665) (lf 97316510998665)) (node (lf 4094074925) (lf 6346436652957855711262) (lf 4094074925) (lf 4094074925)) (node (lf 1810525) (lf 639585916293333000) (lf 1810525) (lf 1810525)) (node (lf 3408159) (lf 135247849472038) (lf 3408159) (lf 3408159))) (node (node (lf 10537361549) (lf 1135009371618508858) (lf 10537361549) (lf 10537361549)) (node (lf 1728707) (lf 9371864816135868874792) (lf 1728707) (lf 1728707)) (node (lf 132506789159081) (lf 15973023752) (lf 132506789159081) (lf 132506789159081)) (node (lf 3195219) (lf 134154512400466) (lf 3195219) (lf 3195219))) (node (node (lf 1044936280432255112) (lf 756683904919994384) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 14832738501) (lf 7896107283534492270646) (lf 14832738501) (lf 14832738501)) (node (lf 69827109511255) (lf 9529868302) (lf 69827109511255) (lf 69827109511255)) (lf 3473791))) (node (node (node (lf 81000834017453136196747268) (lf 774708756708950046) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 93696104730989123407855638) (lf 6862900449926877265948) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103366625961301253300994070) (lf 15972220961) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1056881) (lf 1107970178647736346) (lf 1056881) (lf 1056881))) (node (node (lf 30238650343447) (lf 918829992434565166) (lf 30238650343447) (lf 30238650343447)) (node (lf 1564735) (lf 9297978755151535980574) (lf 1564735) (lf 1564735)) (node (lf 16980353237) (lf 7305586267904576503816) (lf 16980353237) (lf 16980353237)) (node (lf 3408169) (lf 2048038) (lf 3408169) (lf 3408169))) (node (node (lf 86441664369572614550798358) (lf 1135017070347386952) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 179226167328839) (lf 8043600165833586163756) (lf 179226167328839) (lf 179226167328839)) (node (lf 132507191861423) (lf 7748308127873434304524) (lf 132507191861423) (lf 132507191861423)) (node (lf 3408225) (lf 137455329984628) (lf 3408225) (lf 3408225))) (node (node (lf 12684992653) (lf 7526983229984559317008) (lf 12684992653) (lf 12684992653)) (node (lf 114363102445710) (lf 9371846811632964010042) (lf 114363102445710) (lf 114363102445710)) (node (lf 1144050661371822294) (lf 9076842997451894620174) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 918823943845543952))) (node (node (node (lf 25840603766799) (lf 981891931754414110) (lf 25840603766799) (lf 25840603766799)) (node (lf 8120639541) (lf 9297933718055750565916) (lf 8120639541) (lf 8120639541)) (node (lf 1108004270018969750) (lf 17248600134) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3482023) (lf 16777527332) (lf 3482023) (lf 3482023))) (node (node (lf 10330573028833030774792) (lf 927840490224205876) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12819292319) (lf 8043735266125826129950) (lf 12819292319) (lf 12819292319)) (node (lf 778333) (lf 9127100424) (lf 778333) (lf 778333)) (node (lf 3350935) (lf 14093533234) (lf 3350935) (lf 3350935))) (node (node (lf 1319071) (lf 1080977171206242382) (lf 1319071) (lf 1319071)) (node (lf 99135754527527676485861384) (lf 8043735273822407524396) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132507192074417) (lf 135249326424076) (lf 132507192074417) (lf 132507192074417)) (lf 3506545)) (node (node (lf 3288719401) (lf 774704900767711256) (lf 3288719401) (lf 3288719401)) (node (lf 14027448521) (lf 134151224172660) (lf 14027448521) (lf 14027448521)) (node (lf 136905641238713) (lf 1044917583901655062) (lf 136905641238713) (lf 136905641238713)) (lf 92369915805720)))) (node (node (node (node (lf 22541666230281) (lf 734173611149213724) (lf 22541666230281) (lf 22541666230281)) (node (lf 32439284441139) (lf 963862685005709336) (lf 32439284441139) (lf 32439284441139)) (node (lf 1089990970819895490) (lf 10805690382) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 2072701) (lf 107762206408726) (lf 2072701) (lf 2072701))) (node (node (lf 927837191354310794) (lf 963862690173468712) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 138001528610971) (lf 8043699236229295472668) (lf 138001528610971) (lf 138001528610971)) (node (lf 1794139) (lf 1044950573076250706) (lf 1794139) (lf 1794139)) (node (lf 3424537) (lf 16375513124) (lf 3424537) (lf 3424537))) (node (node (lf 120409073901723) (lf 1135007172595253302) (lf 120409073901723) (lf 120409073901723)) (node (lf 2105535) (lf 7379535391378320605224) (lf 2105535) (lf 2105535)) (node (lf 16241934498) (lf 1044909887320375304) (lf 16241934498) (lf 16241934498)) (node (lf 3457353) (lf 127556637229126) (lf 3457353) (lf 3457353))) (node (node (lf 57727112241161) (lf 1080983768276009050) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262138234951729288) (lf 7896125296833490157620) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1675407238955171892) (lf 1044913185855143950) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3219847))) (node (node (node (lf 122891) (lf 954852741669879836) (lf 122891) (lf 122891)) (node (lf 1499191) (lf 981884780365135896) (lf 1499191) (lf 1499191)) (node (lf 16443482325) (lf 115454224138273) (lf 16443482325) (lf 16443482325)) (node (lf 14093889002893308837950) (lf 1071984264730181654) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 6493974569610265067656) (lf 963864889196724268) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8389107757) (lf 7527046288075924013086) (lf 8389107757) (lf 8389107757)) (node (lf 6241869853) (lf 7305550239107557474312) (lf 6241869853) (lf 6241869853)) (node (lf 3522847) (lf 130855037599782) (lf 3522847) (lf 3522847))) (node (node (lf 121506572230797) (lf 918844288233209928) (lf 121506572230797) (lf 121506572230797)) (node (lf 1459208065542299652) (lf 8043744278822639026216) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 131957033337000) (lf 8560235080896750436360) (lf 131957033337000) (lf 131957033337000)) (node (lf 3375445) (lf 134155988795496) (lf 3375445) (lf 3375445))) (node (node (lf 483373) (lf 837748699420622864) (lf 483373) (lf 483373)) (node (lf 990906280989720716) (lf 9371864823832450269238) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1684415537923154006) (lf 9076680867865308987406) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 107212047581200))) (node (node (node (lf 112710479093899) (lf 837759151492251678) (lf 112710479093899) (lf 112710479093899)) (node (lf 104465954168982) (lf 7822131141761518780444) (lf 104465954168982) (lf 104465954168982)) (node (lf 135804250415315) (lf 2105394) (lf 135804250415315) (lf 135804250415315)) (node (lf 2105585) (lf 115459056353306) (lf 2105585) (lf 2105585))) (node (node (lf 1252047979033067543) (lf 954858789453594670) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8523341883) (lf 7822257243650597011486) (lf 8523341883) (lf 8523341883)) (node (lf 16980353181) (lf 9002686722688942260232) (lf 16980353181) (lf 16980353181)) (node (lf 3309867) (lf 137454523580454) (lf 3309867) (lf 3309867))) (node (node (lf 105014032031895) (lf 963882481382768716) (lf 105014032031895) (lf 105014032031895)) (node (lf 117661167575234) (lf 8043618180232095678508) (lf 117661167575234) (lf 117661167575234)) (node (lf 131957436039342) (lf 9395535884) (lf 131957436039342) (lf 131957436039342)) (lf 3514795)) (node (node (lf 4228243495) (lf 7600815242275805528080) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 8043708259921224646714) (lf 1712209) (lf 1712209)) (node (lf 2039929) (lf 9076897040647423164430) (lf 2039929) (lf 2039929)) (lf 963859940119330832))) (node (node (node (lf 43432789794827) (lf 1135014319085289502) (lf 43432789794827) (lf 43432789794827)) (node (lf 12416639157) (lf 6863008536317934354460) (lf 12416639157) (lf 12416639157)) (node (lf 5973401673) (lf 14093533217) (lf 5973401673) (lf 5973401673)) (node (lf 3178761) (lf 115454224252964) (lf 3178761) (lf 3178761))) (node (node (lf 50029859676187) (lf 1116991674574110772) (lf 50029859676187) (lf 50029859676187)) (node (lf 17114325151) (lf 9150566932148176764958) (lf 17114325151) (lf 17114325151)) (node (lf 761937) (lf 1107960283042971656) (lf 761937) (lf 761937)) (node (lf 3473729) (lf 16509747250) (lf 3473729) (lf 3473729))) (node (node (lf 24741763391493) (lf 1135020368882270286) (lf 24741763391493) (lf 24741763391493)) (node (lf 110514274869385) (lf 9371927868729675431980) (lf 110514274869385) (lf 110514274869385)) (node (lf 16174948529) (lf 1126035156169048076) (lf 16174948529) (lf 16174948529)) (lf 3309941)) (node (node (lf 3288702993) (lf 918820090991050776) (lf 3288702993) (lf 3288702993)) (node (lf 16174948557) (lf 74769206878216) (lf 16174948557) (lf 16174948557)) (node (lf 9445854497302812229816) (lf 882787994900414486) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 107214061027352))))) (node (node (node (node (node (lf 1597579) (lf 109962102112280) (lf 1597579) (lf 1597579)) (node (lf 11879702701) (lf 774706000279355416) (lf 11879702701) (lf 11879702701)) (node (lf 8855378520966094717072) (lf 1044923633363648520) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 140204713140411) (lf 130851950346262) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 87420906365067) (lf 810740302842593320) (lf 87420906365067) (lf 87420906365067)) (node (lf 16711622825) (lf 7527109337371195686940) (lf 16711622825) (lf 16711622825)) (node (lf 5973385241) (lf 15570313320) (lf 5973385241) (lf 5973385241)) (node (lf 3375377) (lf 945863679390810148) (lf 3375377) (lf 3375377))) (node (node (lf 50031738740763) (lf 900827140072210486) (lf 50031738740763) (lf 50031738740763)) (node (lf 499769) (lf 7379481348182792060968) (lf 499769) (lf 499769)) (node (lf 106390194915959185433296928) (lf 9127116808) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3195205) (lf 108864805060676) (lf 3195205) (lf 3195205))) (node (node (lf 1315079681447600132) (lf 1117009266760155220) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 128106595147913) (lf 9371900848231422787630) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846348531) (lf 7305586271203111387150) (lf 16846348531) (lf 16846348531)) (lf 3277175))) (node (node (node (lf 110512261177481) (lf 783715955829489692) (lf 110512261177481) (lf 110512261177481)) (node (lf 31339638579237) (lf 963864884028997656) (lf 31339638579237) (lf 31339638579237)) (node (lf 12544308438262711230546) (lf 1044917583901630486) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 14020102025498824769596) (lf 8560181045397803286550) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 82209907429036952849055752) (lf 1116985077504344104) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 137451571470490) (lf 9298113862040845713436) (lf 137451571470490) (lf 137451571470490)) (node (lf 138003542139035) (lf 630578717172793352) (lf 138003542139035) (lf 138003542139035)) (node (lf 3277083) (lf 1108013059601661988) (lf 3277083) (lf 3277083))) (node (node (lf 981886983952621706) (lf 927843788759089210) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1515697) (lf 8043681228427855724584) (lf 1515697) (lf 1515697)) (node (lf 66527500509225) (lf 107761266884616) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457357) (lf 8560235114981610897478) (lf 3457357) (lf 3457357))) (node (node (lf 89464347826477860678565896) (lf 1144046257687216240) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 51132458639373) (lf 9371927873127721943092) (lf 51132458639373) (lf 51132458639373)) (node (lf 136905641074869) (lf 882783596853903374) (lf 136905641074869) (lf 136905641074869)) (lf 3473789))) (node (node (node (lf 84671925944459) (lf 981891931620196380) (lf 84671925944459) (lf 84671925944459)) (node (lf 65425170161715) (lf 954873077803057176) (lf 65425170161715) (lf 65425170161715)) (node (lf 52232641470535) (lf 135247849357345) (lf 52232641470535) (lf 52232641470535)) (node (lf 1153061709118619886) (lf 9076897045045469675542) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 14295670941) (lf 1135014320024813612) (lf 14295670941) (lf 14295670941)) (node (lf 16980091067) (lf 6715425577628246376478) (lf 16980091067) (lf 16980091067)) (node (lf 6241755165) (lf 9002650693891923230728) (lf 6241755165) (lf 6241755165)) (node (lf 3326245) (lf 1107994367903711270) (lf 3326245) (lf 3326245))) (node (node (lf 17044242358287) (lf 963880282359513160) (lf 17044242358287) (lf 17044242358287)) (node (lf 112163609419970) (lf 7379508371979579588652) (lf 112163609419970) (lf 112163609419970)) (node (lf 16980222125) (lf 1126027459319103496) (lf 16980222125) (lf 16980222125)) (node (lf 3424599) (lf 2048238) (lf 3424599) (lf 3424599))) (node (node (lf 1342104577880981514) (lf 6862891436130552741904) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 1504253957957607438) (lf 9150548930943806783542) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 136905775538391) (lf 127552879132686) (lf 136905775538391) (lf 136905775538391)) (lf 774708755769425936))) (node (node (node (lf 112711552966797) (lf 918841536971112478) (lf 112711552966797) (lf 112711552966797)) (node (lf 1515577) (lf 9297870667660967264284) (lf 1515577) (lf 1515577)) (node (lf 135804116164807) (lf 17248583748) (lf 135804116164807) (lf 135804116164807)) (node (lf 3260675) (lf 16778477594) (lf 3260675) (lf 3260675))) (node (node (lf 14362787991) (lf 1116988376039227438) (lf 14362787991) (lf 14362787991)) (node (lf 8523341871) (lf 9297996769550045495326) (lf 8523341871) (lf 8523341871)) (node (lf 6376087583) (lf 84671522357256) (lf 6376087583) (lf 6376087583)) (node (lf 3277107) (lf 891820483057057842) (lf 3277107) (lf 3277107))) (node (node (lf 855771900802187406) (lf 1135019267223158860) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 57729259987013) (lf 9371846803936382615596) (lf 57729259987013) (lf 57729259987013)) (node (lf 1657395039200477232) (lf 1107962482066341900) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 3342697)) (node (node (lf 104465417232526) (lf 8043618164838932889616) (lf 104465417232526) (lf 104465417232526)) (node (lf 5436448841) (lf 8855419042361449857082) (lf 5436448841) (lf 5436448841)) (node (lf 136905775554793) (lf 9076491721079005593622) (lf 136905775554793) (lf 136905775554793)) (lf 1134996725959720976)))) (node (node (node (node (lf 4630585349) (lf 117658683621400) (lf 4630585349) (lf 4630585349)) (node (lf 11879686313) (lf 900806791724777496) (lf 11879686313) (lf 11879686313)) (node (lf 185823237144659) (lf 137449759113224) (lf 185823237144659) (lf 185823237144659)) (node (lf 140204578857147) (lf 891795194289471510) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 113811198713999) (lf 900827139132686376) (lf 113811198713999) (lf 113811198713999)) (node (lf 4094124059) (lf 8855274910680699322396) (lf 4094124059) (lf 4094124059)) (node (lf 14564384981) (lf 16375513121) (lf 14564384981) (lf 14564384981)) (node (lf 3490065) (lf 1044943972181000228) (lf 3490065) (lf 3490065))) (node (node (lf 87421711769739) (lf 927848737836482614) (lf 87421711769739) (lf 87421711769739)) (node (lf 1056825) (lf 7527082322370501181480) (lf 1056825) (lf 1056825)) (node (lf 1777873) (lf 1098953083654029320) (lf 1777873) (lf 1777873)) (node (lf 3342661) (lf 15973515332) (lf 3342661) (lf 3342661))) (node (node (lf 161631833489447) (lf 981902377450422358) (lf 161631833489447) (lf 161631833489447)) (node (lf 119310502109321) (lf 9371765743541136310324) (lf 119310502109321) (lf 119310502109321)) (node (lf 68727597867093) (lf 1071939184215900174) (lf 68727597867093) (lf 68727597867093)) (lf 3408249))) (node (node (node (lf 13423149193) (lf 878304192388087836) (lf 13423149193) (lf 13423149193)) (node (lf 64325255864357) (lf 900818886352863256) (lf 64325255864357) (lf 64325255864357)) (node (lf 14832804051) (lf 10805788698) (lf 14832804051) (lf 14832804051)) (node (lf 16980599005) (lf 127553416003606) (lf 16980599005) (lf 16980599005))) (node (node (lf 97316511015049) (lf 783720904101576748) (lf 97316511015049) (lf 97316511015049)) (node (lf 4094124077) (lf 9298140883638609985564) (lf 4094124077) (lf 4094124077)) (node (lf 1126020867820241050) (lf 8559919828922833928200) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3473693) (lf 409638) (lf 3473693) (lf 3473693))) (node (node (lf 10478164998020239958042) (lf 981891933633462330) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 9445588753034933305504) (lf 7822338313941447966760) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1621361843598065704) (lf 8560181037701221892104) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3490127) (lf 1126035160061362246) (lf 3490127) (lf 3490127))) (node (node (lf 127555698294953) (lf 1144052856904466556) (lf 127555698294953) (lf 127555698294953)) (node (lf 12249052440094493409292) (lf 7896044233139708969014) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1117027414004367540) (lf 1044913185855160334) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 3383707))) (node (node (node (lf 42333143965709) (lf 1135014318951071772) (lf 42333143965709) (lf 42333143965709)) (node (lf 34638307581975) (lf 6198817663272125448220) (lf 34638307581975) (lf 34638307581975)) (node (lf 65427317907527) (lf 1056806) (lf 65427317907527) (lf 65427317907527)) (node (lf 1056895) (lf 84665751093274) (lf 1056895) (lf 1056895))) (node (node (lf 1736884) (lf 837765199141748782) (lf 1736884) (lf 1736884)) (node (lf 12684992669) (lf 7379517371482252951582) (lf 12684992669) (lf 12684992669)) (node (lf 16980353243) (lf 675614713446580232) (lf 16980353243) (lf 16980353243)) (node (lf 3260711) (lf 1949734) (lf 3260711) (lf 3260711))) (node (node (lf 52231030431771) (lf 1080973874818842696) (lf 52231030431771) (lf 52231030431771)) (node (lf 47834058006599) (lf 7379517379178834346028) (lf 47834058006599) (lf 47834058006599)) (node (lf 16913105068) (lf 78074720927756) (lf 16913105068) (lf 16913105068)) (node (lf 3391835) (lf 1126035160866668626) (lf 3391835) (lf 3391835))) (node (node (lf 3020201997) (lf 6198817656675055681552) (lf 3020201997) (lf 3020201997)) (node (lf 131405666967695) (lf 9372080996614564446262) (lf 131405666967695) (lf 131405666967695)) (node (lf 136905775308983) (lf 16778379278) (lf 136905775308983) (lf 136905775308983)) (lf 837759150552727568))) (node (node (node (lf 918828892453707914) (lf 963859941058854942) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 8120639543) (lf 6862963500321660567580) (lf 8120639543) (lf 8120639543)) (node (lf 1108004270019068102) (lf 137452108128324) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3350935) (lf 311332) (lf 3350935) (lf 3350935))) (node (node (lf 10330573015638421454856) (lf 837768497676632116) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12819325087) (lf 9298059819944828796958) (lf 12819325087) (lf 12819325087)) (node (lf 8523604047) (lf 74770146426888) (lf 8523604047) (lf 8523604047)) (node (lf 3359031) (lf 13288128562) (lf 3359031) (lf 3359031))) (node (node (lf 270365) (lf 963883580894396494) (lf 270365) (lf 270365)) (node (lf 57730333745221) (lf 8043699245025388494892) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175194321) (lf 127552744914956) (lf 16175194321) (lf 16175194321)) (lf 3441009)) (node (node (lf 130854635823246) (lf 7896125277042280857616) (lf 130854635823246) (lf 130854635823246)) (node (lf 5436416017) (lf 9298113888429124780108) (lf 5436416017) (lf 5436416017)) (node (lf 136905775456441) (lf 891795194289356822) (lf 136905775456441) (lf 136905775456441)) (lf 107212852920344)))) (node (node (node (node (lf 1122313) (lf 138549404860440) (lf 1122313) (lf 1122313)) (node (lf 16174686377) (lf 819747494782369816) (lf 16174686377) (lf 16174686377)) (node (lf 133605092925651) (lf 9396297740) (lf 133605092925651) (lf 133605092925651)) (node (lf 1144052860663316666) (lf 1098960780235522070) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 783713206245908618) (lf 927848736896958504) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 3959840795) (lf 8043681221830785957916) (lf 3959840795) (lf 3959840795)) (node (lf 16711885013) (lf 2048161) (lf 16711885013) (lf 16711885013)) (node (lf 3326231) (lf 14093533220) (lf 3326231) (lf 3326231))) (node (node (lf 120407060603019) (lf 981884785264377910) (lf 120407060603019) (lf 120407060603019)) (node (lf 1564857) (lf 7379517376979811090472) (lf 1564857) (lf 1564857)) (node (lf 1990851) (lf 891787497708077064) (lf 1990851) (lf 1990851)) (node (lf 3293511) (lf 1071984267817189444) (lf 3293511) (lf 3293511))) (node (node (lf 31338833174565) (lf 1135024766928781398) (lf 31338833174565) (lf 31338833174565)) (node (lf 8560262142083443769540) (lf 9371783757939645825076) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1675407239156768852) (lf 1125984578767634446) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3506553))) (node (node (node (lf 1812045835) (lf 918841536836894748) (lf 1812045835) (lf 1812045835)) (node (lf 16443187381) (lf 1144013269854748696) (lf 16443187381) (lf 16443187381)) (node (lf 14564368581) (lf 108856349065249) (lf 14564368581) (lf 14564368581)) (node (lf 2089087) (lf 16778444822) (lf 2089087) (lf 2089087))) (node (node (lf 114908697043081) (lf 918828892922937388) (lf 114908697043081) (lf 114908697043081)) (node (lf 4094074909) (lf 6862945487022662680606) (lf 4094074909) (lf 4094074909)) (node (lf 6241869909) (lf 639585916427550728) (lf 6241869909) (lf 6241869909)) (node (lf 3440927) (lf 891820483057057830) (lf 3440927) (lf 3440927))) (node (node (lf 12684861595) (lf 1135014320964337722) (lf 12684861595) (lf 12684861595)) (node (lf 1613893) (lf 7896161319033439420456) (lf 1613893) (lf 1613893)) (node (lf 136904835670185) (lf 134149546344456) (lf 136904835670185) (lf 136904835670185)) (node (lf 3277139) (lf 135254024044626) (lf 3277139) (lf 3277139))) (node (node (lf 1044936280432255112) (lf 774698303697911824) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 121509793800333) (lf 8043681236124437119030) (lf 121509793800333) (lf 121509793800333)) (node (lf 69827109511223) (lf 130851413573646) (lf 69827109511223) (lf 69827109511223)) (lf 3506559))) (node (node (node (lf 86321394720907) (lf 783715955963707422) (lf 86321394720907) (lf 86321394720907)) (node (lf 93696104730989123407757334) (lf 7379409283991684235292) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038939215151126) (lf 409633) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105599) (lf 7305793443383040573466) (lf 2105599) (lf 2105599))) (node (node (lf 47830836387863) (lf 918841538044854318) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228341815) (lf 7379535385880762466334) (lf 4228341815) (lf 4228341815)) (node (lf 14832803997) (lf 82472499068936) (lf 14832803997) (lf 14832803997)) (node (lf 3506473) (lf 1108000964973576230) (lf 3506473) (lf 3506473))) (node (node (lf 86441664369572614550798350) (lf 1144024267454660680) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 118211393167559) (lf 9371765739143089799212) (lf 118211393167559) (lf 118211393167559)) (node (lf 140203773255855) (lf 9076473701182937939980) (lf 140203773255855) (lf 140203773255855)) (node (lf 3440993) (lf 137455464202358) (lf 3440993) (lf 3440993))) (node (node (lf 103365905588364) (lf 8043492064049366286352) (lf 103365905588364) (lf 103365905588364)) (node (lf 130855844044942) (lf 7896125300132025040954) (lf 130855844044942) (lf 130855844044942)) (node (lf 1144050661371822262) (lf 1099009160492515342) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 927831143100301328))) (node (node (node (lf 43432789811215) (lf 1080953531370700830) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825541145) (lf 8043564128240474112028) (lf 3825541145) (lf 3825541145)) (node (lf 1108003719927611542) (lf 945864784204152902) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3514795) (lf 107756703334436) (lf 3514795) (lf 3514795))) (node (node (lf 1269787) (lf 963869287243235380) (lf 1269787) (lf 1269787)) (node (lf 17114325175) (lf 9298113863140357341214) (lf 17114325175) (lf 17114325175)) (node (lf 778329) (lf 945830694041714696) (lf 778329) (lf 778329)) (node (lf 3375425) (lf 15570108466) (lf 3375425) (lf 3375425))) (node (node (lf 1319069) (lf 1080977173353726030) (lf 1319069) (lf 1319069)) (node (lf 114912455614661) (lf 9371900847131911159852) (lf 114912455614661) (lf 114912455614661)) (node (lf 132507191877809) (lf 16778362892) (lf 132507191877809) (lf 132507191877809)) (lf 3539313)) (node (node (lf 3288719377) (lf 783712100156669976) (lf 3288719377) (lf 3288719377)) (node (lf 16174948559) (lf 16778535041) (lf 16174948559) (lf 16174948559)) (node (lf 136905641107641) (lf 130851950329878) (lf 136905641107641) (lf 136905641107641)) (lf 94568939094040)))) (node (node (node (node (lf 40133852274697) (lf 878288799225069596) (lf 40133852274697) (lf 40133852274697)) (node (lf 168228903354419) (lf 1144006672784883736) (lf 168228903354419) (lf 168228903354419)) (node (lf 1089990970954113218) (lf 9530515470) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1711438235534524508) (lf 8560172038198548529174) (lf 1711438235534524508) (lf 1711438235534524508))) (node (node (lf 1187857) (lf 963877533915988008) (lf 1187857) (lf 1187857)) (node (lf 104466222637210) (lf 9298077833243826683932) (lf 104466222637210) (lf 104466222637210)) (node (lf 51133398278171) (lf 137453047652434) (lf 51133398278171) (lf 51133398278171)) (node (lf 3473689) (lf 16509747236) (lf 3473689) (lf 3473689))) (node (node (lf 837756402579759242) (lf 1135014320695902262) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1548473) (lf 8043618178033072422952) (lf 1548473) (lf 1548473)) (node (lf 1908841) (lf 130851010920456) (lf 1908841) (lf 1908841)) (node (lf 3490121) (lf 15973531718) (lf 3490121) (lf 3490121))) (node (node (lf 57727649128485) (lf 1117012565295038554) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262142083443769480) (lf 9371864822732938641460) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 139104933028083) (lf 130851413458958) (lf 139104933028083) (lf 139104933028083)) (lf 3375485))) (node (node (node (lf 221195) (lf 954870333855924252) (lf 221195) (lf 221195)) (node (lf 31339772796967) (lf 1144014369366392856) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443416773) (lf 115459526115364) (lf 16443416773) (lf 16443416773)) (node (lf 140204578889967) (lf 9076843001849941131286) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 7674566190327676371080) (lf 963877534184423468) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8389107741) (lf 8043555122140730982430) (lf 8389107741) (lf 8389107741)) (node (lf 6241820749) (lf 78074452492296) (lf 6241820749) (lf 6241820749)) (node (lf 3178789) (lf 1107993268392067110) (lf 3178789) (lf 3178789))) (node (node (lf 12684861581) (lf 927851485340483656) (lf 12684861581) (lf 12684861581)) (node (lf 1459212463588810756) (lf 9371909852132142661672) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 136355079848104) (lf 9002956938666584981512) (lf 136355079848104) (lf 136355079848104)) (node (lf 3391829) (lf 135255500439656) (lf 3391829) (lf 3391829))) (node (node (lf 368651) (lf 900799095143333904) (lf 368651) (lf 368651)) (node (lf 1695823) (lf 9298086854736732602422) (lf 1695823) (lf 1695823)) (node (lf 1684415537923153974) (lf 108861181181966) (lf 1684415537923153974) (lf 1684415537923153974)) (lf 734172510832263184))) (node (node (node (lf 112711552835723) (lf 878304192522305566) (lf 112711552835723) (lf 112711552835723)) (node (lf 135252682408119) (lf 7895918118056491204636) (lf 135252682408119) (lf 135252682408119)) (node (lf 119311441748119) (lf 135247849472033) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162371) (lf 127553684439066) (lf 3162371) (lf 3162371))) (node (node (lf 1252047979033116695) (lf 963865988708352046) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4228309039) (lf 7896044219945569435678) (lf 4228309039) (lf 4228309039)) (node (lf 9298154428528259072156) (lf 9076473698983914684424) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3457327) (lf 134156391448614) (lf 3457327) (lf 3457327))) (node (node (lf 105014032031887) (lf 963882483530252364) (lf 105014032031887) (lf 105014032031887)) (node (lf 117661570228418) (lf 9371783753541599313964) (lf 117661570228418) (lf 117661570228418)) (node (lf 139654017433774) (lf 1107962482066227212) (lf 139654017433774) (lf 139654017433774)) (lf 3539297)) (node (node (lf 3154436111) (lf 7600833256674315042832) (lf 3154436111) (lf 3154436111)) (node (lf 5436465229) (lf 8043735281518988918842) (lf 5436465229) (lf 5436465229)) (node (lf 66528440393833) (lf 693636808537489430) (lf 66528440393833) (lf 66528440393833)) (lf 963877532305375248))) (node (node (node (lf 43433863536651) (lf 1144003926154002462) (lf 43433863536651) (lf 43433863536651)) (node (lf 12416639145) (lf 7822239228152575868956) (lf 12416639145) (lf 12416639145)) (node (lf 8120901719) (lf 14094180434) (lf 8120901719) (lf 8120901719)) (node (lf 3211529) (lf 127550328553508) (lf 3211529) (lf 3211529))) (node (node (lf 50029725442059) (lf 1135006073083625524) (lf 50029725442059) (lf 50029725442059)) (node (lf 9371806279240076607646) (lf 9298140884738121613342) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 761889) (lf 137448080572424) (lf 761889) (lf 761889)) (node (lf 3506497) (lf 2048050) (lf 3506497) (lf 3506497))) (node (node (lf 29139809902597) (lf 1144027565989544014) (lf 29139809902597) (lf 29139809902597)) (node (lf 128107132035271) (lf 7822239238048180518958) (lf 128107132035271) (lf 128107132035271)) (node (lf 9445818464106941382832) (lf 5682272792713718054926) (lf 9445818464106941382832) (lf 9445818464106941382832)) (lf 3342709)) (node (node (lf 7583703085) (lf 927827290380009496) (lf 7583703085) (lf 7583703085)) (node (lf 14027432081) (lf 88519813136392) (lf 14027432081) (lf 14027432081)) (node (lf 9445854497302006923448) (lf 891795194289373206) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 98966985670680))))))
set_option maxRecDepth 524288 in
private def p36210 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7ba861cf650d814306063811ea17f08b40c050bd847a110c85450bb8bbe17023a4c72d0ee61d2285cc6e31ef51e1e3b487868d7f1e6c35f8182a16f3d8438350b587461522859c1910cd3000c33486d0a163112c85650af82b603aa856c3550e27000c389879d0cc542ae0ad809ca1533e7c0c850a787721522390c0f506e61a8e39086a2a14b007c0fe804d2061428e10880c0873b101410c80c287370e6c287839ca1430fcc1ea509f87f6133428a45698caa15a284ec4030181426e0fc8566a13316a426a8634a12f196414285a50bf9425615f8624a12713fc27a80d721120554848c6b30d31423e24883f50a294236298853300590ebe19c83e7075d422e0b683df01024166283905902b1422624080d701e104ce0b9804f098e04ca843c16f0576013409950858ca213042ca8626a107161419a84350839420613d848d20ab141c82a80f0a0ff1a940c7502f82e609ec246902f014941f681b833e8d231a44390c7030e4141ee261904ea0f31dd4347c75d0d1d41de10283f1014541d615f867782de132433b462382de188a839c33306fa0d1a7b1c17104f61234078905f0bc9188e26482bf0c452c063d486b18eba1ac2574c5810a392ac61be802e952b2ba45588a95020e29a2574cb0115d203f45f646bd866616147b146798cf21af2838c52304f23eb2580c10101f62c02837c37d005541b60b7906ca0d71e94339c67320d541b607a86ab025d188e311812ea0d71d042135069857e1324833c16f0265413e0b8904e8df70c4c07986fb0d3b1e4c34e50658df60c4a831c1e907a21562802d005062540c60b89030a0bb1a743c9868a8ddf1ebc3774677a0ba188e35886770f52188a830c27b0bc203d482fc7970d431d74350456b83f215aa82ec2bf0265416e33b81710d4203d282cc6b30ea5415e28390558d3a1e4c3ab468d8842032a33ac6750d19414e3b586b38f5e1aca80ed01d0e814146047855a86970cc41a5504f81ea1aac099504d8b86412e37187838f3a1e0a824c40f1f0a087a823c6d3081d199e33380028e0b1c1419f50458a7206ba81fc331207d410e2d69041818e16aa81fc43f069540f61c883468ea31d440c2503b8cf21a4281cc2431f5d40de3a881828d571aac3d1869a8ee319d43b8503580b2002238ec7950ee61c7236cc6790db140ce32e865b0a7119c63388725075940c6053902f8d1619cc34e80f480bf017c004502d86a640ae19f90299ee61c42813c20507e215aa812c2bf09921794313878f0f431e8c3d050238b1e121426085e5084e1cfc3c75021802a0d0438786c7030d407e7d2818e8ea31b14386c7510e1940763c987a48f0319e435147058e0a1e6c3c0501b83ae152a80cc58b0541405e02281268e6f104c369c0030e6e1da4333467d8f3619f2352c6d30d4a0d4a80ac2491f01404e0228008a023195c28a500f85de046c0b3500d8a661802805c20f035929d680582b3055e29d2805ca6f057a2a4a804c47f0ca609bc16f85b9200f0c4c2f190058f221bea801c33306bd3fce1fd8ff29fbf3f7c0994115822a002208bc11700113f662838fd9085140061798ffc9fd309d43298fe89fff195c32e855a9ffb08240f34ffb85e609727fcc3271fef0c5c0f34ff58b0614727f9c34307313fc602180089fdf0d0c26983bc8df31be41894fed800e0d741ea4feb86620d227f4c2ad1fa53f467e883129fcf0ccc0044fe5808601a27f1c5870ba92936327865314993f8633c875e9687193c3298b429fab0b8c7ea47918ce61e427efc5070d561e8c3aa4425896e1384212423385ae08ca7eec7f10fe600227edc17709b6019c0a1442588f6102c28384251fb31d5439fc7a30e7d1d6e33b875b0a0d1eb628387530cf719ec3d68fb49faf3a4c2258ea28e531d743944fd584d216ec7e9c3131f6a3f4637b8fcf8f5e1eb27e6c495019d1a4e3ce869284670ab4134821d06263f3411946ed8f461bb27e6c6ed0f461be27e5c4990bfd3f2629b86009f8f083c16481d69f8b161c28e4fc3859208ea7e0c28301913efe164820f065d3ef61fd8343074128160ba8a049f770bac14f4f9786620022365cf970d953ece1988d688d9b0afc7d946858d9a1e14342463d8c9e13ac31e4fb98c7e176a1acc33306b13ede32784ef0c793ed6327863c9f671944264831302661be47d8c7a30d553ebe32a8fad8ad20c4c3b887730df91d0e3d787428e731dac395c7af0e5519ae39c859d0cd61df27d5c3310a393ea636786958ed21a527d3c3350a391c5e3a887169f4b3ddc3644fa38dba3e8600186698cd619a2337c66f0da53e7e36983550d4b19bc38c46658cca1c4c1aa46838d4a1e743414f819f0206427cec7170ea21b427cdc4131f331c4c7cbc79d0e693e561a086618e0a198432fc65f00053e4e00a81868d8f19bc3634f919ee61cca7b4c0031ed2061a7c7c2211f0a10427c6c7510e713e2e3b487369f130dec29c4f878826088c7c2c7390ea21ba27c1c19b031d3e0636586650dc6088a7bfcf610dc53df637186650d96063a7bdc24b04453de63708f778f361afa7bac22d04411b9e3b486e69ee71e6c3824f71852e088a7b7c0410152026a7b6c1851ed7000c7b4c6bf0f36197a7b3c04100113d963ce87128db71e1436d4f6388d2107a7b0c79d0d953d7e196831d03cd3d761f682030a4a15a27adc357072d) (ReplayFast.packedGroup 6 0xd84819465b802a40da32ccfa50319195e3378766865b0c9464c8c671876005432d870f0d8e1bac62e86590cae0cb414581bd0c2a061c2c1822d1929196e32e8659216a0cf2196c65b0cb208847ba8225192a160c2d6431d8cba195c196831d20c63d7a80dd01b0acd472687b8354a38f177c2de51c5832607248dd51c383761b140c151c180763e828dfc7a10dfd46f6813907920ed46ee00a8182a3731dac8dbcfcf0c75429e334818e864b197432c90a70649406e3b887b4864b197432c832d064a406a82dc68b1fff1a7407a4c89a0b60c4a63acc8918ea0d9c6334c8d9ffe32328dac3c723671cb43da51b1a0520d428d7c5570c9946b614085fea357050c16580cea353135c1628142a34f132c25851a585f2059a8d1c58b095210728d0c71306a1467e1b0853ca33b082c062519b88920d528ccc2b30c4e465e3d086f8a32b1134207519380f202928c8c24b031d463e177829ea31b094c0c7518b8842106a8c4c4a92269461e1298d84a30b0b0414f5183849a088a8c0c3351fe145fe19a9012a2fb12a430d517b8592081c1975179844a45c238fc71f062545de1e487390ad145d62ef852e8317092c0c55173884616728b8c24b043d45be23780e4a2db1e1c367516b832608f40c75129889a44a28b4c44906a5459e1fb835a9fa33f4431d51658aba458e10c809aa2c31274208515f881e0d84221835ca2bb110c1aa515b8886170a8acc3911fd5455e3738666a2ab0f2c89151538c2a0bdc3265151896e0d028a7c2810bf945361e5837f06b540de81b833ca23f447c362426586fa0d72131c265062e098a8a5c2971ef545262188feaa1b7076486d5147833a063a8a2c37b068d450e217841ca283092c668513f8a7a14e414385fca27b06ac2fe513b894a145289ccf7721ad44de218841aa26b162c20f5133846e16ba898c661067944be31b85c2a25b0b4c30c413d824205dc09e8514a2570934884512984a6037a893c20b03d1449613d8700a2470ddc1ad512186f60d6a86bc19921ad447e0068fa0a23b094c0c8511b8d26037a88cc6bb062542068408788a22f077c0c851158e5a1d52889c37b06b944467f58347091e134c28a510f892617f2886c6f30df1442e00a800d1a054426116821ea20f0d842108feaa20b1704293818ea2070d9c1a951018b8216f432782e32137426c31d50ff815200b287ec36d06a543c687690f0a1f70d1c1a58361084243e61a990f79f32103a87acfa10dd2087a879c15b012d43b614d90eca1e3160c30d86190c8618b419750ef87fe030a876c29d065d43ae301851ca1d31e3c3d08626a1cf166c872c7590dc10ede1db834aa1c7089411050e1844a16ba86fc36906a54376224844d1bdd436e31b855ea1b3068486bc00d030518ae2c1862b0c31435611690d3843e3de67bc8186a1a300440c150cb80863e5a852c423081d422e172908aa1371d6c3db5095847a1702844c13500dd42067c6840ea0f7198c7b28352a0e3010c865506186663fc2812c6370b79408e2b3900d8ee21d527fdc5c3082618dc24e861a8e43122c3904fed840641c27efc16f1fbd3fa616e8fe89f930fbc8524fbf82e242027b1c65120491ebe32990608f4709fc7fd479d890e41ea3cdc65120451e4e0228fec8d9b05bc36647858caa426a3bdc6531ec51de60b89088875f12fc1d747738ca242522b5c6550ad51da632d900c8ec70a0c7df475d84fe0972397c65b1f91179632985e48bc7194c2f1413182de04c2097c16f025d18ee327863a8c73193c31c40a182e602822f0c6530bc118863288620814f05cc05340a382e6028a2b2c6550ac9158e32a856281eb05c407a40ef82e203ba078c17101e103b60b880ec81e705c407946278ca2189a30fc6510c3d189632886248acf19542b3471f8eba1cba37ac75d0e3d1aee3ae86ba80071bd400146eb8dea1baa34bc6f50d2d1cb63b9872c8e4f1dcc39346df8ee61b7a3a3c7930e8d1d063c987408e371e4c38d46f18f261bc23a7c7a30e9d1c963d187248de71e8c379474d8f5e1d323b0c7690ef51a9e3b486a68d031e14340475f8f3a1d8a33fc79d0cfd1d663cd87788eaf1e6c3b045078ebe141a3aac7590a0d1d4e3ab85068dff1d5428346fd8ea6141a189c6ff062519b637e8312800719b400146638cc6000a867c3311ecd054e0b6815282ab05b40aa415782da055a0a8c16d02a102960b980a482b305b40ac50998cb242627e5c65b1f95428e0bc90a2a13b05e484e50858572421283bc17320ed409e32a90269fe712547f9500f82ea403a866c28320153fbe1fd8feea07b0a0c7e140c582f2031205fc179017d02f60bc80bc818705e4061434786620d1a060c1790181050e0bb814282d305d40b4416582ea05922bfc65d0afd106e19a841a88330cd420c4f5d8caa3d721a2c33106890d76199835c86b70ccc1ad441d866a107220fc335083d180632d86008c9b195c32645ff8cb617fa2fec65b0bf917ee32d85fa8bf3196c2fc416382ea058a0b3c17502cd192e32b864a8c93195c32446478cae191a31ac6590c690e760bc839c9fc30cc481e4fdb859e3f6a380c3130a0e3f8438050cb826a049235fc6bf0d911bde37b83128e070c4c3818700a193056c04c50c7808202a4036435f86660d7a862c15b202d0d7e1e8835ea15702a404b41ef808a42aa0f5c1eb0632)) (q (ReplayFast.packedGroup 6 0xca42ff817913ce290c2998531163e00c400e8c0e97d30c6c5748648955b4bb45568be8955f4bb40ba8177155d2b3616e8fb4955b05d40bb8aac94fb4bb40ba817717622b3407e8a7c8cd708b4335840ea5db05d40bb8123185d4bae2b6851d25d2180c2a452e98ada156a973c2050acd4b965808130a04708141f89022a24b123489251d5a3aa029a971c5e70a714b862f3853a864b1124192500784f6123480351d7a3ae0c4a96fcfff0ea54b768fa86fea56b193495a864aa5b705dc0ba881f13e22074240848d14be4aa453252d98f0203d296bc17506ae2b5c2908c84a3c713cc8f150e9a1d217920a7c14f07e208143808313025a1a3c3509077028e03c20a7c205029d4b4e102848d04f60afc969814f829e052c93a52d58d4203c2969c2bf09920fc4102848d04f61c040a48fbea5a313243b952cf925a24bc0ba8ae102ee0ba41708a9525822ec2966c6a109164aea965c4c90c4d4b26288817504ee09cc55c8acb0b4e1cba95ec511065205d43dc87ab1f6a16cc2fe858d0b464af2954c51106520c6c2e592a90bf94b1e9608a94a58b05d407d817913ae0ac42888329212e17fc8a78c5f15fe147c2c686270f4e4b0e3b89026a583144418d85cd2552453a95fc32b063607a295ec62715fd4aee00f80f4a57316942d180cca56f005c1cf52b58b0e1862959c5a71549095637b86ef04a94ac63a9874708ad4abe0bc817513a60814571511982ea05dc57280fd152118ae0ba81770c553e8e0bc817513a60fc41f28ae30aa22b6a57ec17502ee27e407e8a0c955b2ab407d8afc98bf03ec2648afe942305d40bb8a1101f6280a573c65304f612347d185e2952719d4336468381aa09b488c81588c572a4c5734183899a18aa085c1cf0305020e0b7817302da06f40dd810b0d06020a623cc5f045a311a956c4850b1e1782955c11309a2050a954cff50c914a9e0708164a54b11f42748506a54700bc06152a1850a169c300529f8422031294ec03b00054a6e01f8002a5330d741fa9002a52f0b4410381d6a52b161c30d52938b0618a430c529186e2068486c852d0ebe1b02947c3f70afd4a36219834aa4ff0de47f5527b8a1a49ec20484ad24fe49da945c37b0a7949fe019817702ea047c1458c5924fe30e2332c6650e694a260f48096a0c70ca40ba831b01c6418c07252878c7e1562942c361032614fa941c1990cb54a0601e8c1ca4ff05e40bb803300d207247bc822501913de60008f79044149ee019927b24fb05d40bb8323063631fc55f921aa4f700fc61752798bce16b293bc03918291aa609781550d661aa293ac0f10d571a74832430186020c0c3559066a4e713cc1748156a4e30afc313526fa2ae088a936c421044a0332608c0751821477e26591dea4d70e1c1ad5269805e00a42488403065d499e199855107ee0f4a932c2f90aa6193282ec27b091a03cc82e80a4a4c70cd419983d50a1e11ba930c3350666497e248846ea4bb01d41728158a4b70ccc1fa83d4a4b309ec2f05257892a123c1ae4f91881e3e4419f525585ee174c3265099859a4262929c70d0ec9494677891670afd493e778857f080a00b2926c44b081d492e09a811ea4930bf40b352478842033a922c3f90189490e2c88e16a4830d9c19e43498932125c1a451af85f646ba91fc2f70c9148f61ad9203200548ee8df86269de310042bf4eed9de20da4776523988da039a91bc3f307ad48d62eb85db09261802919c283019d48c62ef922fa41e14ba916c48f019d480e248908ea35b480c8d6522b85ea03840b45229813e026a913c20f05860aa2912c35707a9487690e8340a44701240eb52218e76103a90fc03d000548767c88410a4370a8408f51398332063489c86c8a43305dc065521782f200a290ac54b0a9a0b3426c8634a4270fdc2aa820d0afd48461b3852d06a2483e38b8764a41b037c1aa86970e31482e31f85d4a4130bbc08e8164a40f3d847b283530b72063a83ec01520f941468288558a40b453c901c5c90a3948062e7914ea3ff124c2ff51fd891e105423951fb88d6162420d472f850e1cba8fcc2d704d21be28fbc4c923eb1e8431251f384ea16442f051f185ee174c32451ef8432031232bc19d0a5e195c0c751ed8922039a8f5c46d20051aae35580f0a3d30ee41a351e78ada45ec17d8558a2f715b42ae442f885e032a89dc56d0a99383670984231c190c7618e917aa1e30c748785111863a444209ec31d027943b618e913aa13f0c74876508f863a427a3b1c31d211d145618e8762865f0c7428a42a9863a0cba153c2a7062a0aa2557caaf15fd2a4e07e8a92a3cb00d47d0477d9f1a1df23a8c0150ea20cfa8f1c2e90c75478654e8af101f62f6255fc4a902412aee5288abf02022aea8efc4150959477628c8613023a18528edc0a9005547663d491d78d6204ba8eac6750d5d474e13d848d0bc647462b487710f29473e0ce818ca39b07e41f891cb8ad241e4052511f8492087a85ad11f21ad422602290c8a0c711b412f4aaf97d603ec557503788d2107a348c69106e540ce7bb81849f4b005419e4fa38f221d4a7afc423067d3266373821e992b010c8444c8d826a034263ac0151f45319e56f8acd01b2283262ec4350835197600f9030865b16cc7da4325849642a218ec3250cba0cb4646831d18e930ee00a83408d8f066c0c6465d865a) (ReplayFast.packedGroup 6 0x9ec33686750e5a029400b801f152e3fcc1a683c482672abc0bb80f9151a0acc328812b02ea298416d8a03108a211c9768511065205ac312879f0f521eac7e7870304da09ec1398a81155a29ec9608a9509e63ed43ad85b3090e4acc2fe412b82ee03e4546817514c20b6c5018179139a211442392ed0a2205ac28184fd07d60fc48f08aab0a8a15045578a750c4a1eac381827704da09ec5368a81155a14cc8d640f9a5da03e4099814f052a04aa0a7c17902ea4bb407c80fb13ae05dc32a865115562bfc2a0854315e201c40278bf0826705e40ba92ed01f203ec4eb8205155605dc0fe8abb0a8a2bc42a18c5f155e0ac43b987a90d6204ca095c17525da03e407d887310ea0ac4508816b02ee04ac27b84fb0902121c246848b15f22bd45568aed25524b2454a8703257904ae0ba92ed01f203ec4398875142205dc095826d04f609cc5698aad15964b0454a812d155e317c30b87730f521e7c7e7814f09d62be42e789eb258a2aaa0a7c17902ea4bb407c80fb13ae05ac3ad83f11f6a2aac2d989ea825b1444191850d212e169494a8634825705e40ba92ed01f203ec4eb82b1142214440b581770a2619b438186f906261dc43d58fb10d424b34576812b025a1c0462f84c70986478407a8af50a82005c1a18aab0742147c7d6412da5da03e415884f50ace2aac096817902ea4bb407c80fb13ae05dc2a19087157504b63128aae825705e40ba92ed01f203ec4eb82b102ee0fac1f891e1155615048fb8aae81f34bb4194817902ea05ac0bb831b125e24b45708a4313ce03e418085010b422ab4329848d02564a4c5f48a9505d213cc0a78be70cee147c0968bdd24262e0c57481f700ea1a0c12f8a7c825b05ac976817515c205e44f38a430b422ab4329848d0a0203e40bb812b125a24bc9498be9152a0ba40a78be709e60c041f28077025a07f45ae8543155e132491d412d8cda1c0433a812d014504ae52185a1155a1234329850101f205e44f3817515c224b449792ed02d605dc191850d02562f9c969814f17d60ba431a8b1fa1d62a52095c17515c224b449792ed02ee0c6c09582e905ca2a545c185530303192c7e2864c8257290c2d08aad091a194c280830101f205e44f3816b02ee144c19586770a3e15fc0c0870302561eac5ae804d183201c42a092cb155d060652185a1155a1234329830101f205e44f3817515c24bb40b5817703fa07dc5ae8b83030215142a98aaf17b22a54264862707d613cc8df46778ca63d8c2f28beb0f32150c38181fd16b91686280830101f205e44f38a4325da1444194816b259e16845fa86010a3e3eb45f387690a622c7c018801d1815168697692cf0a020c0407c817913ce290c0ba8ae1125a24bc0b5817725262fa454a864f0b422f9c102814f0e0613ec24387ab17be189c2d18bea8b4324b4497929325dd140618080f902f2279c521817515c224b449792ed02d605dc187826d04f609cc53e8aad172a4b0454a84f30a0216942d38aaf17be132424386270cee1ea4026804f0eb62d748f083f10a8a2f9a280ca4304f62ab41368a7d125a24bc28892048603290c496892f0a221634180826d04f629f49028aac860305e44f38c4516ba07f407c8a4325da05ac180850109f612348438aad0d624b3c1894301864614342c6830117d618d40bc89e7188a2d74521892d125e4bb4288817502ee3f245e985a1098e130c8f08bdf06861104366c58b0a3916860bc89e7148631145ae8fc917a601340fe858d01f205d457092ed0a2205ac843904f0d5a1ac400e869d163e03c43978149155a194c189430182f2279c6228b5d009a07f4521817515c24bb426485a1155a123413d86cd02920c022d0c58d02f2279c6228b5d03fa16845f3865101f2290c9768511065205ac30092cf0ed214c458f8bd304ee4b341894c458b1a03e40bc89e7148605d457092ed0a220ca40c08aaf0ca21324095830d0402081458f8be70ed215145568bd9091a0fac02790671fbe1ab40a586af8d3a03c2095c181155e13240bc89e70b422f9c2a28bd907d6013c095817913ce060455785a117ce15145ec80f90d5e04ca2d0c4c90ca203e40bc89e7148605d4570892d125e4bb4288832902d605dc96983f1155a1804967851f204e1dd43bb87710d1e1c0c978826d163e29f439792c117a62a5424584f30ea9060607c817913ce150c2a38be717b2013c26381810d5e419a0c0c17913ce0fc4095c727075903e6976817515c203e40bc89e714860c1c18482bb02560adc15f8b5d172a2fac2a18be70b4200740c08b1f0b1a40f22d0c17913ce0fc45218511014e40c43478487091a1dd45ef8aad0ad2147c9504181972a05e44f38a43125a24bc00e80191f421b140c0851d0b42311297dc62707d646fa7d6c20507e23eb297cc17702f2273454692ed03fa0814539854315554bde25d861ea01b0fc480690268ce30fac02786710dfd2bee97692f5252616340ba8177105a20bc5f48a95257205d40bb8a5505d2139c31584bb15f6187a97ad2930b1a4bb40ba81770202041c40e881f17d22a5427282dd1572299c15992f38c422bee8db879e957305dc95c4aab82ea05dc55580fb15f527ae9768511065217fc50881790a6614c40188ab9181e007401189ea957305d40bb8a6d01f62ae2977cae925dd4bc600e8277014e04ac38152ef8a22))) (q (q (ReplayFast.packedGroup 6 0x18ac875863481d303e49768511065205e40ba816b02ee04ac07e84bd0202274c42e8a0d10be2b94074814d0e5e18043b48ad70a3e04b4571848b0caa409c3ba92cd0eb609b427292c714f9053607c92ed025603f40ba810115ca217c42e84bd02ee16349498be915722a5431584e5057e189c3cf8fcf029a0c1431d414d8b1a04ac97680f9020203f40ba8ae5157218ac15f84bd0c4e1e9c3b8879f1f9e05dc949885d10be2fa454a84e501d205e44e98511065205341818fb50b6617fc28f8533025a15a4571414d8b1a04ac97680f9020203f40ba8ae5157218ac15f84bd0c4e1ea4074817510be283442e817913a6144419492cd15ae14dc0a640e981f24bb409580fd02ea0404506817913a62adc00e80e92526485c60740e9a5da03e4095810102ea03f4572885f10ba144419485fd0a3a17242e3858718ce03a4615412d87e20fbc571853115ad04ae07c92ed0a220ca40bc8177029e2bec0968601025607b457e89c709f60a3c1f883ef151e14c4542428f82f205dc4e38a6b003a080414780a489f705e40bb89c714d6007413b817514aa0ca428886010a3e01cc0a38077151213ec54790270eea1a8407644fb82f2144c298856d00620f645fd837588da0d72147c17902ee271c535801d040209dc19485110c02147c345868f0d3a1dd42b48a8f0a622a1424580f483db0ca428880f915f6180428f812d0b664bb40bc817502ee041c4e2881d103e27c40f68a4f003a0a3c53185310ada00c46044307a0b60292147c17502ee4bb407c810713e205e44e2801d204e1dac3ba8fcf051e4b6c5668a94851f1a8413b80f482574bb407c814f0652144457d86010a3e05d40bb812b0e5e0c1c083881d103e0a3a183c17902ea05ac0bb8afd138e29545478a85020a139c32a820507e2409c245801f0eea1a3c37a875b014e0dd425c84b700263e52147c3290a2203e457d86010a3e4bb40bc817502d605dc0848107138a27c45318a570caa08141f890270916007c3ba87710d1e1bd405383750026000c38781ed0eaa12e48a841ed81f24bb40ba817709ca138454a92a914bd053e0ba81772232041c532412d81f214441948afb0bf904ae07c8511065205dc0958a9115f61da2095c0f925da1444194817502ee041c53292f50ed103e69768511065205e40bb80f9108e211454689cd025608041028a6d155604b455687690a66053657485fe825b03e409592ed02ee2a340bc89cd040a2aac096820114da0c340ba8a6114060c6c246814d01e6034c06a875d1501053607c812b25f22abc0bb8179139a07f453992ed151a08145558545153a131418491f50d3504ce0a3814d20ae03ca096c17702f227341008a6d14060ca41958017003e2a5c29a81b4825705d40bb80f914c2280c0bc89cd151a4bb4099812b00e6051c03a807714ee2a840f6814f060e0ab453d812d155a1234078817701f204ac039817514c205e44e6807514ee01dc55081ed151a4bb454a814d05b646dc34c414f82ea05dc97680f9026604ac0398a6102f2273403a8a7700ee2a840f68a950c9e05340a38a8d05b6280c288832902d60a3c1808aad029e1bdc8328fcf0d3a3ed407985b3090e17f42d18aa48603123413d86fa83db0cac18d855703d90a3e0bb80f902ea29840bc89cd02564bb40a68133151a0b6c5018845108e05ac00e801f14da2a5c1808aad0ca609ec37b8fcf0a0618ec58f412b82ee03e454692ed051e05dc07c8a03026605e44e6812b003a29b400f8a9706022ab413d8653151a05d453082db108a211c0b583130dee1aec7e7850321d605dc07c8a8d02ea298416d8a0325da0ca40b5831b152a4a5427981590d06034c27d450382ee03e4546817514c20b6c422884725da0c8c286863517d22a54279863a860305dc28892b90e5d04ae099812b02ee03e4546817514c20b6c0bc89cd0a220ca40b580a50d1e0c042818aad0bfa053c84b929314f62fdc15683128a0705dc0bc80f9139a04ac0ba8a6114060ca418d905d01a6035427dc26115010c060bb817901f2273409580a50d0e3f3c3478a8d02ea298416d8a0325da16cc1808aad20ba035406b814b15022aa47da85d315290c06099817701f22a340ba8a6105b62114423816b029e0c0418982ad14f604b42e2851c860305dc07c8845108e4bb40ba864f163e2fda0a7c17701f2280c422884704da09cc5408a7b258204b2099c12b02ee03e454692ed02ea298408182db02f22734557813309ea131426091e1154a053c54a86170602140c052868709f63f3c196450382ee280c0bc89cd003e006454b91310a030d0c63744fb82ee03e45468aaf056619440ba8a6105b6280c288832902d61a2434787a10626188413d858d0bfa2ab2180c17502ee03e45308179139a0cac18d807300ea29dc0f680f902ee05d45308179139a01dc550807514ee4bb40a78a9502562a342aa91e320362aaa0a7c17702ea03e45308179139a053c550830100ea29dc2ab92be860303e40bb814f15422abc09984c1154a05d497684c523c213d454682b30ca204ac53082db140605e44e68845108e05ac3418a8125822ab413d866d062619d435d80a502b2005c00f80d7152e2aa41ab8ff2829f05dc07c8aaf02661304552817525da13148f084f5151a0acc328812b14c20b6c5018179139a2114423816b00ee1a0c54092c1155a) (ReplayFast.packedGroup 6 0xb9c24080d90b76062407cc0f304ae1bbc34c40e984f6178a00cc17502ee0c6c97680f90032040408380ff152a03a427a84f909c6296c07e8a67056618943d38771256a05dc0bc8175138a15449738a6281fb05d40bb92ed01fe2a5407c8019020e040440e881f21d60c8c2868be90c6903a69768019052a05d40bb92ed01d203e400c8101020e27c42468179138a194c0958777025a2aec15781fd01fa13f425d84b914ce29642a0856714c503f63d5817502d605dc283862501fa299a096c17702f205d44e2816b025a141c1f583f114b21514531412d82ea05dc099412b81d24bb407c8019020205d40bb810713e209ec0bc89c50ca605ac0968abb025604ce25d84b914ce151c52c412ba5da05dc0ba80f90032041c0b580e90ca604040bc89c513e209ec0968abb091a04ac53385432046298a096c2af03fa1c0a095c0e925da03e400c810102ea05dc08389f104f612340bc89c50ca605ac15986250e061ea410281fd0eb6298c55d83eb0a8a296207fc0e925da03e400c810102ea05dc08389f104f612340bc89c50ca605ac27282dd01fe299c25d82b30c4a1ea43d5875b0e060fac1f881fd14b2298c2a28aba81ff006416e80f909ca03a4976810102ea05dc08389f104f605e44e2865302d603fc25c8a590a82151c5318abb040a0abc7e840ffa5da03e400c8101020e03f416e84e501d205d40bb89f1091a194c0b5909a81fb05dc0bc8175138a0fac1f88a590a82298a00cc0e90ca603e4976817902ea05ac0bb8afd091a09ec0959293025a03f425e89d310ba217c5f48a9509ca07b407c817502ee4bb40959293025a03f442e885f17d22a54272817913a612f40748afd091a194c0b5867101f24bb409680fd02ea05dc095929310ba217c5f48a9509ca05e44e980ff097a16340748afd04f612343298ad9003206040ba817913a605ac57183f125bd00660ba8ad915ae05e44e9848d0ca614442898017003a006455b8fa122620a3c0a683a10f1e0d0c39f842915b904b6095929325da03e457e817902ea05dc4e38a55020a04b400f8019150a04cc25c84b7150e44c42808a8a826703e4976817502ee29540bc89c715fa04b400c81051f42007c00e812b252620b44178be9152a0ba4273858d01d209ec246865302d604cc0a687970f321d6c38183eb07e22a1c54785450a8229d20a6c76504f61234329816b0bca408c296413382ee05e44e392ed01f22bf4096801f150a00745358205151e14d40db412d82ea05dc976812b252620b44178be9152a03e452a84e702f2271c2c680e915fa09ec246865302d605340a78a8f025a0c240fe8a6f0a8a150c54392fb0c5504b60bb816b15fa05e44e3817514aa139c0a78a8f05d204b4099414f840a0fc4099414da5da04ac94980f9093e420c64f412b82ee03e4976812b01fa041457e83230a1a053c25d84b9096e127c3158a8b0c6a0c0c97680f9025603f40bb8179138e053454783f1040a03a457e827b091a09840a380f30d3e140e3b88566860705dc543882f105a05e44e3801f00322a14898851d0686162c634426182f205dc4e383f1040a40ba0a7c17902ee03e4976812b01fa271c0a68a8f09ce03a457e848d0ca6053a0dbc3290656005c0da414d82ee03e4976812b01fa139c0748afd091a194c0b5830304c229ac0a685070f0205e40bb89c715fa09ec2468329065603d400b801f036e14d4542414d81f24bb409580fd02ee09845358179138e03a457e827b0ca605d41f583e507de2a1c5448a850a8a14d4537814d03fa2a54174812c84c34bb407c80e915fa09ec246865301fa05dc0bc89c702d62bf4273830304c20fac54385410c56151453a801d040204b431281490f4a13ee34e80f2860705dc25d84b90c5615045434261803a0804099c1330a0e40ec052412d82f205dc4e3816b09fa0fac54385450a8229d431587030f561892095c0e925da03e457e827b091a05e40ba817713a6295425e812d156e0074095826107d60fc456c8ae30303151455d82bb009a413a095c175025a2adc07480f925da2bf40ba817913a600740bb8a55097a217c42e827b091a0c8c28692d90f5604aa096c17510be21740bc89d325da05dc289832b025a4abc0fe81f715762b042a28ad907d609840c085530afd04b607c817502ee295425e817913a603a49768afd04f61234329816b025a2a5427281ed15ae0a3c13083eb07e20f9456c8ae315b615142a09213157618ac56082bb0c4a0b9c8cb4261a5da03e40ba8177152a139452a84bd01d22bf424686530a220ca40b583230a1a0c6c3ad87a90ee618ac31a92950c36162c7df80d304c211cc633428f82ea05e44e9816b0a3e14d414741ed803e0fbc96f412d81f205d40bb8a55097a217c42e817913a603a49768afd04f61234329816b025a07b428f8181051f40345714181863615b40c041ed82ea05e44e9851102d6144c195814f15c615fc0a68fa30aa62b6c37e850715821cac3c092d900f20f2495d8017069a0e7c56b414f82d6408a096c17525da03e457e80e909f2138c2708adb15be04b40a68ae302ea05e44e9827b091a144428992d725ce1dd43bb92cd25b24adc56b414d8a260cac2a8857e825b05d42708adf09f2217c42e831b0a3e04b42b48ae30ada19342e8851c825b05d40bb8a55097a217c42e83230a1a1db43d0812b8ee6)) (q (ReplayFast.packedGroup 6 0x49e62c09278a5e318a42a752ef8496445a976c56d0a714b9e2248f90a5bf18a42a552db877e47228cfcf651ec20d448cf818ca5b3108c87c52d786320a7a7c8c0151f214a560e4854e942303d45085129a54e3b32815c44b049a1a4c19d92c117b22bb4374871523062fd634a810701bd1a4e225824d252a040c084810517ea460a081c44b0206104a149c36720563e1a06ec665249a1cd43c186930896481c12682930b86170406e84ef225218ea967c629259d4b4e01f9294a59f16c42d582250bba087c825d04b0b814b3614b9206959311245648f7aa23b123c2ec46978d2e19bc88e52cb8ada467a964c1930a794b1e224840ea58b17742eb52c18e2e3e34576833b2499317e0098c5ea57f16042f385aaa57b18a42a452bb842a030a95cc3190c994ade20183a0a56b15b429e52b3838a070c7c0519f8326467a957c27f04bd4aa617e864ca54f00fc952c29721ed4a86017802b042a06ba94ac44d049a199c39b86950dce037c0839182a4e309342269048a4df455c8c1515d8c524574949523b852e48ea92cc6290b6148ee1258ff2a25309ec8945221895a006290dc03b1b8904360a3810ca01b108c80647af8e861162151c31b0a1a0c8c15187aea42f40142f04ed78492093476b520b8076051c90586669fdb3fb42ea512981ea1e043dc4c198026306288ed129223a01ec00150e18bba4382905c69501bd4136211904ca40f11345649182a40b16048f052018a6e3f2a8fcce99070e33d28facfb502b247be33c87b8a3c3179c2d751b18bce17528d6c44306bd45b61e8926aa2bb184c8a8c2f10c9944de2d885ab050a47fa898c24921654496236835ea23f0bec2ab864aa2370a2c1115119849243d287bc24924dd43be0078371226143ae210833e8e3b178c38e837287770ecc1dd50e5802a274a819c19320653e961d18fa4a12f0f34197508183be1b1a833cb0125a1417e211905e9ab300e46ac505fa43e405282dc0a900d53dbe1e88f6ea09b11341269081217540be1c2835ca047079c2ae501b85e6079a80ac73b0e1e40368af833ea00f0a5c6074ff383be3e027f6c5d905ee192a7f4c4ad0c353f5614086009f930bbc0b24fbf8dfa3ee639583c69f631c9c3aa4fad97ea088a7d1c0df020e088a7cdc0e920be03ca7ccc1bd04413e1e1b38aec9f0b1e4407447138e262bb27b1c01500263572735c0110072073c7b44d7f877e457264fc361005d326631f861a98df066c08546bf83361afc3634c678846493262fc037000531165768f99249930ae225842321ee2bb23bbc215051d1b66014909d005d06960d286d90eed306601b8fa096bb08b45ae4a0394063dfc5f44c0f83be4052605c249181306645fdd01f03092fa60cd8be897ef3e142094bf5a2361b8a5f8c63f0ab52fae0c9919097d309240c74be7893a3e1a5efc24b20fd2f7623285c497b3112c7cd8aec97a70d9c67c4b959cfe06747354b8d8056196e01483610326196a081c7351f0e1a4c08180de970709348264b5d8d8a061a58fc42320f92bfe1b4835095fb0d9c8d881ec95f7082c1544665889619949264af98c3a184a57ac2f902c92bc6369924c95db112c1a943bb87760cba573c13501952b862868ae095c7110c5214ae18a22110490c4adf842608640364a5b881e0e8c52d4add80d243bc0374adb84762b6616580ca95af1244065805700552b4e0bb817900d12b36160823a959705040654ac99f0a103a563c3690ea12b061b4913095770bac1544ab9870200aa55bc31702d12abe0b4921a955b18fc3094aab869e361a554cb8d158e035c5154aa5a2ae0882505ca0b1592035451a4aa19b0a0a5c6bf4a9d8ae21562505c0db01b2282a54bc06b059e01b254ac2f902d12a462b7855c951f36dc546c22d1bad2a2e0bb80c89513082c0614a8787e60d6a542c18519321b0a540c2fb0c951e6633c879883ab07540e982a88b3b43942ce4a7d8c7e175a53dc45b06b929de1c1846306b929ce0cd8a7294eb125c2fc4a7384a6063c537d16d217529b6116917094d710b420d4a65802a4a6a531ca5b0819298619f902922d1297e8d8833e94b71ccc7b98c3a86130d9c1844a578bba171252acf770dc23dd2521c38706b9284634980dc940708b488f49eba16e0cfa4f3c7610d85275e1d18c9493a700fc14b91571ee92736221823d0bba17624e3c5ed0ba924be14b8f7490eb0e8c61d482f86d206643a847af895e00623d4c20d03cd1e3e225929b24411dce0b891248ed3193c7ea430182e20c02397c17320451c860b89006810700fc041413d808604f237dc1710e411be63298fec8deb13947f440ff85ae03fa07ec26b01f91bbe0b88ae68d630f849524683855a47e233bc6531f7d19c60b887ae8c57161489b414f840a053a085c0110215188e32886228267169409940e9891a03a230bc3f125cd17462649270836710fc7f541b183660c9c0d845c9891a49622e3c5871f7117162c3920a8b430bd4953450185fa192227ec2fd02d10d26198834889f3124c90044f5880a47ba25ed2070a5d0c262118303a2d2112487b4295801e0dc419f428f87f20302130c56d0a7507b61b38fa4836f0c64193825c830312fc1d6414f87e2028c83c92e6829b122429085e282670b3414286350a121802096c4cf0c6904ae10381e682030b1c305863481ff0ab4134866c81fb) (q (ReplayFast.packedGroup 6 0x9f415489b3015e059c0878afb04224c244de49b381120b2c0b8817326120bd40b5827d0552283c57e89b88123043c0b3405780ae022417a8a09141a02445ef815b04b9024650689b3011205c40b982c5140e1ef43dd89b901220022503c9b3140e0222506c9b301120bd40b88a0d06420b1480d8167021e1ff2506c089141226cc02b82f502e205ac5068bdf0552043c3f987f90416283e1048028941326cc02b8089064e09fc36c8a09141b044492c4a098052281e0458087137b05c43fe49b9937226dc0dc89bc9367015c04482f502d60b3c57e832703ad2016198854b0a9e136c1fe83bc80af05c40b98057015201043de87bb0011045e169854e80af022408b930900ae018405a817120361ff63f987f98ff200243fb81b90ff51fe63fc81b90ff91fce40188050011045e04482f502e205ac0b98c9b005226dc80089b9037226f40888166822b0d3c6384089822a04d40444115811204dc044816d02e21fcc3f88115011205b40b89317261e281c0b989b30fe61fc40b58a0d0372282457d827f193e283c84e8117202d4c5e0b9816d02e226cc108820b140e28240dc8a0d011205b40b887f30fe2045298ac2eb04b92bee1798afaa6270ffc1de53118422075a908c2cf042201840eb50a390da21ac0044fdd90c2218c0044089811205b40b88fdc8113428c0b8816b02e605b40209211136602bc0448a09037228341628abb24b148460b8817302da26cc8518041015e4844987c2cf03ad48460b8816d140d217e42e885f0011428e0b8817302da26cc90882cf00c2428c2858142a42305cc0b681711366281c9088a0d03722824179930d8416079a985c2c5053d428e03090a2a4b346a4067520780c6496264dc02904fe2bf263cc405240d309e63c8c270896326a57ec2cf0552083c57e5309822248461628fba95fb0844014404b833600541b38afd24220d4452f8719097e19bc0c691a100960fa41d687290eea1e12983c2e502ad2aee13e8abaa6074a4c26584aca20b1e0c7b08f650892092c8829168a5ff452c01f915697bf032406784d702852aa62248bde9417282c55452fd871214f297cc4cb065d196600681990cb20612086c03b02193a466fb8eab08a63a4297ac47708e612441ad52d382ca025a138c2ad04e14b3e202857ea58313740a152a58b7237ea92cc4db028509c613886f6a47b02340b15207843203028fcc5850839478624c85f8a38b160c2d885ab09320a142ff51318a9a152416884d50c6944a61b691a0a1ef132c247832ea1173f1c29e507587f20d6a7b8cf711fd5413609a806aa05710042a444df8282137a7d6c53f0a72085c0d64fa58bee039c0728fa385ea097a7c3c4390b5d2a1e24985cb065e2a1c2374f718696480c20e4f6f88463e42771c27f03593a5614182850a7d3a4e47888f5069e23da4f3c2cd047516664f3859897eb42440ab410984924acc0844bd989e2422a3b4c4eb0ed12b5e2478ad68e5f19543974ae38ca241d2532c3e30ad528460ef803d22611c56571821e8e271084646433ba38a431a084d0f7038244c206ec33b089603741b38bd91f0e1c5434a86e71f46092438c8c45084239bc00a8e930e25037619d810901ba3b3236bc3331ecd0cee19d800f002a33d419d80150dae004c6ae8e6f0492401c14b8f811d36366c0ec8f6e8daf0cec00a8e8a86773dc406e833b22524a9c769844d049a413414b92a5240e3b542c186d68677284401d929d0cce1cec37392f9254e0a5c11182211d9e08f42e384430676103a508d2fd25f24a9c6d58c4d0b0e03dc4e992a50c523b3c31f83d10c2a184c2af923d03ca153c3c7c2c3053d1b5e21092ce8dab18a4309469386c23e9219dc42115c50a360288024820b0e1c29f40dd8a3e0cec0848105051a003c00a8e73205603741b28c44851b041428f833b02121a4c01f878f052e3e8421084230dd23b8c1108ee5044a069e2c192588213042408141058676041428f8109002a39ba084c00f002a112c12492c10da21ba40c8818f0446087c0fa828d04e2069c36b86d50d421bb411a8c6718561cd41b28a10820b0cec5328581007e1e3c14b8fa108421ba487191e08207112c1248bf5020604240828fac97eb092422586670e6e2fd487b4e9382121bac1108ae3844a033a532c33b254a108c3c749158846000c80a433b94ca034c1318ae325a6005448a8e93049a0ccc00780150a3e4bd47fa8297240e47e419d89049d27005474f491581a6098c20484771d261134126891512263fd474a52d394ca4b4c97f52fb828e216a966c1d9077e45ea872cf6b21ad3dc69538ec095c72994872842325f64c0c00792cd15c61cec3758f71260b09247694ae38846103c5718d38a60743942118a65259a4bfe9538ed2a5f743942118a6525f600549668e92a5f743942118a65259a4a9c76350e594ca3a7400a92d3254e3b8a532d2fb21ca2994981800f1cde4c14210842325fe3a72982c2970492088c3748f8d081e110c5218cf4a607299497ed2a71cdd299600a8a65202a108421192ff254b00fc9528ed0a1cb3a2c97d80d308124394790862925fa108495f49cd884608b42cd840f139a087a980c5e70b894bfe31492bea5fb179c2c38629257e49e411292fd047a17642478470a5fb005410f90d30dd2072438688750a9d4bee97a92f9a54e3b5297ac0151d41) (ReplayFast.packedGroup 6 0x48c1a18421184a144c63f924d081e31cc221879306b100660a4814b00320a2c62c8c25063627047d086e902ee3e9c5784019829230940a5844b0636006424e89f4829749f41914149836a0c8c0ba8177093a0482091c32b183a3054091832b00e20a8c2888513054a0f540a5832900ee2714612814b0292035c0bc81771395048e18d8323138205d40bb834d036a1274091828b06de05ac7d086dd182a067c0e381cf1871067e152814b13820c6c61280750292035c06a8c3f18b105ae038868518fd05260bc816b033e05221b7cc1d06570c8c022817502ee048418d8c25093a06d44e88c7f089627d2194c17713da2724028804f14e106d60da831ba4f60c8c0ba817706dd06d64e08003081a06d439d807102ee1a143468c76836b0c8c4f082a500e2110c8898045008605e4837832902ee0cac18d81e7036a27544da8323054a010c612817902ea05dc06b850c93c3110c61289e101ae01c40bc906f06460ca40ba817706560a9450281b51fca2754286c9cf149e143455a49e18886278450282a506560c6c0f389f2940b444c03849f380e205e48378323065205dc19581b51fca27544dac9f3136a284c50a8a05009a30424f0cf5b191514360268c14881b278419189c102ea05dc206850d008a49dc55f873718fd10364e8928102ee032c210840d18fd27f6233918893eb270439b49e193a240b2206c9c1081914360208ad28647143400c832306360a7a286c50d00e127564f08c0717fe066c60049d18d0a01c2286c50d0d0a12b24e0c9c100e204f61dc813c938b1a1423849c19872004460a49b1884249321d3c1df13dd0e961d18f9480e301c4631850d0a260ef4194817706462e340218c9f1516032c21a823a86df00cc090419f80a626da0a4c17902ee05ac4fa8051136101c66318149002601c20a4c071054a05240cf8c9702ee30bc9788ae10952316400c80c905160894552419f809249da0a5c14b13a105ae0bb89fd02f2288c02689c0829705e40ba81770296296402689d4829705e40ba817700a601444e24149992e0a949789219054a01c421081490a9a15b4645414998720a946128c190d8a317c387816b18760cfc1d283a717e6324464281cf1cd6042c1b789d1046208bc0cf814b02921c02038c17902ee0a940388c1493a305e40ba8177157a294402789d093db05e40bb89ed16d2013454c4fa7a4da0882569c2a515a530961518c2498a700447b44c43a1220542618c0250cfa197a583c44320f51a96352819093df19a40c649e193c230c462949db960e276c00f8a1493c306640ce8c429397272c4f0805313dd327600a8184881b1b4c2064b8d82f205dc5698b8d00d50a8e1518c58882f056435d87b723c50a8e20b82a302ea05dc7e9441786460c6c00c829f02ea05dc151812101ca327420b80051f4d3276191831b0032406420e468582ee10cc06542a385462a2c1948323047502160428685031931a600681991ed92b1e2118ac698a33dd40069156987f1cdc7d0849d0dd2446c00c468d8d1a1042602c48d17cf09ec2f089dfa5aa1e5a151cc9d069a418c81681750546038c07285cf088608f464e834d02ee2f9c6288c69180a277c1988fc5000a30fc090800d033249ec8534be782ea038c0728443047a16045f3914f800a001c28e42a382ea038c8a782a30b0605d4191831b01ca0a7c2e986290c2945be2aa81e8a29f32741a690638a2205d48b74be782ea05dc08f812105162f9a64ecc9d02ee032c5458421044a05d407180e5047a41262219048993b418c63b4c6982ea038c072823d088611b46288c7702f200a4015819306c241fa4efcc77002e1444289839918d20da483f8193033a14fc64e49c982f205dc4ef805313912bae5758bb501ae2b3a575c0d901aa2baa32bc5df0cad40b6191850d06360a8425580189eb705e40ba83d10131327e191850d0636327a152cf5b06560c8c0eb813d82f205dc0358005000e010c28e82a50a1a162c256813ca01f06b429e4fd381ca105406542a58a1a12c41524f5b971a0c8c19581d70772318a64fc29f24412ab62c38aac986306840ce8c30989b07640e349c38046270a601c1df03190a9600c851102ea0c8c289831b05492e361d18545171904f628881750646144c18d8019027a0a7a152c13d05492e360e48c39180605e45c64c03980630e4194832b035a3134941836106e214f46424c9b886e10ec1974c71892e033a507c36d0a5e483c1a94a0d86ce40b2504c499229d281e2ff91ff1403125c20d49ff89223d6a4fdc215018927e624784d5065d27de17a80e702c527c61668634937b13bc32782051fa526e607381649367176432447ef8c0e1922348c6070a01136624480210a4e1a44052437387e60a3e1de84d90a95046e25c805980b21bfa08ac72d078d043e1a7837281130d3c1e44083841a406a02cc74f0945015e02b808902de05c40b689f1245628043f6817313621fbc004808313ea084402c828f213a27fc1ac811513f5020e0b8816f00ae1fb43f7816d13e2022400481731362043c201808301820c8410589f7037227e408d8fba810705bc0b880570fda1fbc0448ff11836020c616410f82e205bc02b87ed0fde05b44f88089001200bc80089f70372403c4fc408982de05c402b8173136205b44f880870fda1fbc004405781120bd402b82cb02d6))))) (q (q (q (ReplayFast.packedGroup 6 0xffc2a44fa9890e122c4a14eed85423bb4476888711e2008c67f8f951a26066c7cfc24b1a893bb67cf8889111a222c10e8ee71a2a345c1b38d1c9dcf3bb41b683711dcd39e66778e7906da39fa7cfcf9f1166240c491817b004633bc7d3ccfd049633b27cfcf9f1eb6008c10e88b502f62e527cfccff02f622c410e8f959a02066c68e4f71910605ec4574f5b9112008c4824e1b9112036444e4c9f91720d3c45e4c9b993e0d3c44a8c9b1171327e44e88bd1937008c0bd8ccc95d711dc64b8c9115d5325e64b891301aa21ba64cc0e306b60d1c400880710122034407880b0fe20ce41a780db1c35325e06b80d910b5324670d8e2706e23352575c47715d622344a38c731bde066466a4c8b906221041a7883898ff17dc1438c7e990b023c7fc4c7f825200bc0148c7788060522639cdff1c1611247014c638fea06243fd4b37966e12fc5984c5f852213cc14b8c399872055262cc4ed09e6266261fc59304ea17824f0c005054e0bb44f047a98f52156261cd1ef1f69305628c8c1494d714645354c2f82520d742318322984b123c22f91a302c93076489834f120930663028548982b1254248841a9823097c603c27d019d3006094835b07970f2c0a44bff87720d2a5f9c199001a27ba344c017003e007447888870a6e06c2312c53503610fae1f584c5014618943d08688971b102c635842491ff26a44c4859311fd2da61fd83fd0a712c0607389871302203448880d925492bf61cd8af115fa33c4679836715f52bf6578819d1cda0dc457dc9510a462532578c8a3114e14844464ae18056205440387f50a4e33e401087ba95a7146456990cd0b592b4e29f87e71352254c45480210a4e33e2565c979069e25424fbc9f702cd2afe16382a0957b15443254ab989aa137406841298252136c26e85490a9e084c0a0930e956b083c545c2c303ad2a1e13980f4825304a40644a5989c60f1e1ef83c693ff081c0f4484d9152188c41048458ae21572319cb010ba110f64b5886511aa49cc039807501821f52094c43d0252213426d854e887b10f426fc4dd01950d5e026804f116d04a61ab863302510d5e164843d1f860c9c56581d682530b2421e8129093a0d5c26f8a7086af0b2428483570a070ca40eb43578a06151421e812914b21424194820f040e08440b78519093a10742c684b5076a2b8c4c489a50fce23a4454865507e219cc4ca884506ae254c016853d0042149465743578a160d5c4ff484591d21f9c002855d12f6026c03c8d5086af2694284851f25c246f4237807906ae25ea281c54509b604a424e858d05921424194931103ae07c4281412982522a1c26d84cd10892a1e164843d159629c2094c43d0252032a52cc2c90092075c1098327047618cc2a484db109b10f4065467389c2102c23d86730ea5140e422884d0f7e21241f892f70a061e9a21ec4d309aa10f40248a59059229c62a484d78426075a21ec43d09ad24d600b80f289af132c5438a7109ae135426980050a9e15241648fc3207a084c18b8267050a09f40eb806b15162ad449a8ab9102d2aee15087f2956b2ae44d4493582de142c25a8519000a194c2468ab912ce268445489350c26186414f80f702422a9455a897a926b0a8449a8ea11daa0ac40cc904e9573419c8344a8b8a1612d428c8005108a213441a87ed1042212c415865102e2123454587a50c4a0acc416829f054203dc0908613154a20e455ac08d0aa20f5a552c4e315330f7c08d4a8b891a142c28487910d3a03d407880170046034c06c883110820e84239851f0b66178a543c519228529c6285840c94b31354269854e942b0bbc8c248bb8a12495c45d84930922118c23088c3116a1fdc13188b1142a0c74511c02b042a231691981ae9177495c93f8519117a0d7424c8385118606c43fb8881019e22ec8f685d91162288c2dc80d90a46388466f92911bf522ee1ae87f70932230c13d83852006495c45d84790a1e09f452780d301ca0bd412f85b314b21f1c00e80f30d421e5c95685c9118a16344f34a59811a059c528cae7017d293e28c826304ba0bdc2ea4a238fee126446188bd0a3247b42ec88b10b72036471f4a15836222042938023140b342c6a2824b1a3927e613c85230bc5033624b80cc93eb08140524511886614424f9d299029127b60ad80e493c3048416282a093ab00e46b049d18492272e0c88fa901bd27266a18cf9045a34724e2c587193127061f989b587120d1a49ec34707e606d249dc41b234e107a366c3350d991fe6247846e8d1b023491e8167062a0c5c18c82f501ce0fe406180c10d1a0fe41ea47938f261fcc3bd89328f271e4c3fc81b90ef6230a346c68d02820324065843d04751e4e3fd877b11cd1d8e03180ca8d1b118c0a4838120ea2ae2288c51108351a167cf818c8a2b0fd420092868a2724ec49e851c80330064543451180323dc2286c01915f5103600c8c9a877700644fc436f80324be21a1c01921ed0cbe00c8aba8657006457e432980320eea191c019212d075600c81d4863b0064934431b8032480a154c019244d0a9600c831c8547006487841b5803244420cfc01921d905e600c909e82ef0064847417580321d8a0b5c0192021052e00c851482930064197413d80320aa2091d12f0c3501c6032929e803301c409e89c10646006418d80710d0a000c39d81770196) (ReplayFast.packedGroup 6 0xba2f8c255000a0a1c14087050be22aec7fc8cef08060fec20080990ab247fc2f7920303323a7c1258e7aa407480c10e8eaea407480c00e920ea407001490187f2a41f1f3c901c6910a9147fe2018281050e0954382850f046a001418f83170bf20dbc28a821d05421f3c00e87f299df17c4140828704aa1c142878235063e0c5c8f785f906de087467751ef8ae614f2677ccef00461bb44918405250e0a82677c005100e1fcc01082a10f7610149434abb8be20a0414382550e0a143c11a8005063e0c5c878855d0abe17e41b78405080218fc10e86ed157517c6140828704aa1c14193831703d217c46778d48a34f202c011893ea2af1fec00e87c89a933b640d08e7099df0a1c12a8327062e07a414087050be208d40028cef0806026c77c8dab043a00f476f8c511ce133be002853d080a1bb404d880b0ff61eec66ec0791b551c164008f5b003a100c3e645f198c60624011801d11a2100c3e445bd846a352414085bd046a419c14280cf0a1e095428c85f10bf227242ed863f033633fa2f8c50f046a04a4002828705020c5c2f785f10ae643c4324913f25fa3fe42018441013246244dc45bd846a0a1406784210a1e095414383170bba110c66e86370b96455c2fc864d1a4633bc2b9817f227e4bf42de83610e0a34528abc2850a1e08d4140831f062e172c2fc864d0a3e45342b990f108ea44fc7fc80e302b6100c039829f17be012487b821d126246f43e750f7923246f43e650f18ae61572833d0671a01337611a825519ba272464f902d20cf343c1168cec99bb08d46a485f18ae6156212ac23502520a1c1428281110e09542f88cdd0bf2419c8ab90f121ee0c746a4ccfb1a92347a8abccdd1935419e66e85f1050e08d45478c9a99bb09541428287110e08d41408493093200bc66e4a8f8a1e0fd41fb853d0bf117c612a82870fea099c18f83270be22a3c64d83f907ea0fdc1f983dd0f862234451854d091608148334a8f8be20a1c0948a8f22ae31dc01751859c6637c41168e10a2af2a3c2f885ef04aa0a141438887046a04a41408cdd0b9605244e4840507fe100c2ac834706b622345e98f951a9308b46a44a8f850e17c42f78255050a221c11a812905020c9c18b8029139233742e58a8f02920ff4200834706b622345e98f95223708b469b4f9f8f8600a444a87f51112001407188530132035403b8cb099bb1fd40738e1b199b3334668822d19b9095614387f502e20a144438281111208d4133831f064e0c5c84b90ed20ea22547cf85b30bde446c20183fb08021f0c44888a3040a195454785cb113a386c240912f1116087416b82ad04a944be14f82a10c2203dc55288a0951f1f0c44a80050ab207a4441809b00f22a3c6cf511b8fea41d444a8171111214641ad888d0916007c3e1840507fe228c44883470caa3b9c10e888b053e0a8407b8aa51142184408e84a90bb6444607184709f3f0a1c3fa90ed20ea425c14288870502222411a8327062e17e487b81e9222214f444684051f3d44464418895000a100c3e1809b00f23be46d8824b1bb143de878851f0fea05c4444831f062e45342b9855d08ea228c89f8ff901c61954201815b0f860a7c102902711161dc407f50f18a3e22541ee87f511120c5c073889d1c3613a484785bb115a19342b9855d114644fc7fc840300e61f0c8138fb90ed543b684b8c9aa14f092c84fce0f0892384a84bc28518e1387e1b4836d1c3d423e70c8dfb045a391a83ac3f907ea41be3e18b95803e223211ac2350bee0a1464d83f707e62e52834c6ed0f9a241448c82010916149467c817b1162419e91190309f7b09341248d109f4f3e9c66c43a1874228147d3cccd0336333a1d0c36f074237ac758c1a11c090e860cc83a09cf333f46768bd30496241263fc4150b612e5606785a30a9117ae49f84030fad0e860ce824b1d4d0dbe5ca819903423ac211ac285063e0c9c1b782350f76202c1f283a1101217ac3fb81d700ce03222fac021100d17ae11a836f10161eec1f283a110120a1c3fa82850ffe0a044008c7f0bd617d42fb851902f6419c2d88fbd06b6201c0108fa71cf1419e142906287430a1c3fa82850ffe0a04400858d0742418e2d180ce87431eec100817304ce0c7c19388170ca20ae426283a10fee075c02486270f4e1eac33a870301460b7c0398ff90ff50e861d19294846b08d463f85f50bee0a14067843f0b460e84815c3fb2055413e48b88f9043a24b2816c19b19e908d60d982349f3f007c3e14f959a2a0d9c68b4eeda0322f4c6798f9f1a1533ce0cd8d0306ce34125e9ccf317a633c264fcf9519dd08d61b78c7f0bd617d42fb8287050a0a04133831f064e0c5c11a8c9b8252052211ac0cf086a03241ad858d07ba11bc073823503ae04d414f89b92606325c5758ce10dda2254446834f11391bb600e80230fa108d61ad8c9b046a23c47498eec846b0d6c11a8905116a251c3e8817b01b2007466642358916008c07a869b0dda3bb464f817b056a08d2776c02319e634140cd86fa99370d6c64d436f98fe17ac2fa85f7050e0a14140831f064e0c5c06780c9087e168c95b835b205a40441b74c9b910e223470d8c9b19210dbe95b8519018a04d4030829f1dda0dbc30c502d819220043ff87f5000a0d6c40390192022087406287f3026a0a7a80cce791dce3e52808c4051fa7)) (q (ReplayFast.packedGroup 6 0x1ee434e870301e60abc06c8b888b2f193c3be81fb0b2e2e8c5ce8a351726139425c83e702e20b7415787008efb193c58c8b31166e287459e82e307ce05c484d4597856a07ec0bd8597175e2f1451d82dd09ca05c48fa45978c9e0b8c2cb8be317ae290427284b907ce05c43804597843a39dc7408e7d0846103c3be8596944b193c5128bb5173229245e88b2502e207ec0bd8232944b193c2758a2517162e445868a2f05c60abc0fd81711fa128965128b1d162e2c8c5a98b26944b0ad40fd817b149628945d98b05148d292e5db8a4b160b05c43b44a2589d6102c7518c3d0b762ea416e91f4944328845124a27804603d2512cb57169a2df45bd8b7116be2d9c5bb821d08160ce47754a2194422d3c5b08b4716c62d645a98b649443193c5108a2716e62c145b68b79169605c401184bf07ce139482b8a869443193c2758b4907ce28941f3864f067212fc5a88a2116aa05c42124b5189d6193c17185bb18da1eb25a4cb6b16de2d445ad8b4916a7102c2dd821d1e0128965a98a2516ea0b8c2dd817109721eb22d2c2850b4a08ea319c2e91f6904c63198130a6a7124424992eca483143c2385029a48240a4881535187fa0522594c51f0bbe066c2fc81b116514d3e1b3888c8dab160c36a53358b124cd28fcc43123f14d362eb934b85e2192a9a4c1350191421e0fe908698ff16143068c7ea68f0fd42018098a68b16042f385d9268711940a453418b161442132c265127a0d6a99fc12906ba4a648f6814895130fe454453338b02179c97185d7080a0bf40a4813d04724cca041d2870106157a99ec3331a59330622d8148996733046588cb901ba32ca99dc39d01864ce61ff854c9ab300fc6ac53378a1e0f5299ac4670de7107c265c41b2532132c92b81488d070ab410e86830de60a62935c26d01b203c2197c2c1065d41ce1f981488ec312642fe470b94864564839926b091e134c4e081488b37108c00a8f6f045a0cfc80a870b0dd61d8410f85b90b351c563738714a667179c2c0920509aa16b2998c3330a39447624b911ca65f0ee47f05133862a0c840f351218b0617de2fb84392265444e889912106f624f2996d2571fd52a260478a88a65708b400881cf21a53fde1048ff703594ca613e825f062a08ea993c35b264b0de40a45323846a09642ec4ceb868e3fac1f9840c99c7338c1168ceaa6430e4c015531f805e00a42018396a63b107420d80cf01960b2c268823b05060c7256dcadb019d407e0cd824b203e327232bc24b0cad4c6e1908327047540be231902e9a7f066c64e4cf799ee08b469f53198866468a98bd1ab01954c2694c816aa5fb0f5428584aaa2b7157c801863722b54be617e8164a3ff13ac8ff52d58ef20b6c27680d70d321acc0aa49f1842e09fc09e412d825a27c48eac2d301a1421e843804d23a9466632882db2331095e135818904ad4b0e1f08088a0ab05c42619054a56f023427e51f58c9e0ab47e841a59eba008429281a4a2ef13cc04091f48b7b299404082e50b791ce61f1917687930f8c5328739079104c626482bf02614ab617084f102b14a9600f826d091603ca94fc2fb0c914a2e2a492970a99488e91192729f133e249458287221e444a948c49102914a0e813907913e9432600390c8a50314f429c820924fb0a1c09e4c5d8b0a317293dc4ef07c21d6a93bc16f099246fc9684fd989060ce47ec520785a6481a1c6c38d1fd549b62d18600a4d317b40a45259862a18c4325509b89ca426a91ec5f30291489e16d8156a4474b0c35c5067863e419a910c1f7014930fe06a826d01e512162428c3ea433102c27092b0a41f0bbc0b4520387f60522038c3ff00e1431e02090c7059e01aa8ffc5bb1f690fa61f48566811313a404451cb82e212343ad51838b96443a354c4ed01b61aa23f7c2f10fdd27d61f889f4a12f42448425069a0d21a6a842c0d701e519761f782730cb941ae8358626a0d31e848425067864206b2666c2c105da04f25c1c56d0ab127ee1fc89fa951f003c0098ca494172e0c8c14245848a33bc8338a0b199d091640088ed192e333211ac245025208d412ac49907ea052211ac285050208d44768801048a0954094828704ce0c7c193802f18e205241ee83f907ee14f48344235848a095411a8129050e0a14140909702920f741fc83f507ee0fcc54787050a7a0d1c2fa91cb0f9623ec8ff852511e147fe1008d0b1576062446551cb993e04a48338249019e3e9c220846b01cd45063ff8813100e14944e445f58dda17d43dd50ed9f7a327a76fcedf045a3aca829c4990291413e0948c71029133be677914119bd348e8278ef88ffb00143fe4cef9f7a094c6914c63921a062446c468998c62002122c24521d917c62a981e88b7b414c0ac424584aa0a1412285f10ffe1a2401187cb080623c2122c2870e0a095414285bd239623c4122840511f614f42928d32848b0a1414387050b7a1ffc8e588f1091623d414088ed0a1e0f7412a823504ce0c9c18b87cb19de08047fc81e900e647bc05285f9193e1a1c345868f0b663f3c34e877501e63d7412288fb1f6e154c48051cb850a0a1c38285bd0ffe0a04476850f07ba095411a8327062e100c20087cb11f6080467781e91576156428f85f90b96039c47b80d91f4d33be3e588f5000a232c04d818900f232da55dcff900e6472a382c0290806) (q (ReplayFast.packedGroup 6 0x11ec3ef47c5943e227c452889b0f8a11f427487df89821cba3cec955143e22aa127c2850c82093a187c6290b06084c0bc813d0c3218543218641094e04c428785790bfd04c691e857e80d3160c31485ab034e0a142c692f10a960ff4522800706660cc419a8a47100a2a8c553926705fa1f7c30c8183077a0524256804908f212642f480f713da044c073864d00d215c499d813d002e015c15587e9026225544c5897d132e20643ce84c309d20f841878fde8fd320fc4278843106620ec32884c10c3e13a41f091be8fbf20149788a45066a2a9c17e86290a96499c2c185ab07fa0ccc5238331000e069c142858d0582184409e857b0ae2085c106821914924aa404d85e902ce052407b8111096a1f7c3f48847107e209442788330816120c15e906a8fd3188c4aa897d118e22ac3f483e50042421a3efc8bf132e1f7c53c8842954f18a42c186150daa133408e84ac9547201431485831546185490486d49547201452280070c52152c2c185ab034e0a1493392f909fa2a8c0bc820d22c52a8e40285830c524be430c8a9b8226032a523c493148e1b542e5846e900b069c2c186290b560a14978854b148a201419a833307fa18a42c18aa3154e18545598a9b07a615c40bc4ab3800e027404c820b19992a9e1fe8331099a0ef419a800724ce184404c84ad00c6047a551c0070daa4a4c93382c105e2027404c820b0279201697886290a960ff42c185ab100a4afc2b685f3148e4572402c6290b0616ac0d382851546160c31485ab25e2152c1fe8a4506660cc4524802f10092a8e31489e90a95292624c8396900b291419a833125e218a42a583fd073a201426683bd0a5a12b2402ca4525e218a42a583fd0b0616ac0d382850daa4a4c16082f1027a032c2b88805026a292254fc44d04a6244a541cc97142e17d466d4a79809a2b8a214c4c10852407430f4a6795462acc5338a7915060b8c8bb4a45a5e22a7c36a86290b061854522840915852a7e97886290a960ff42c185ab034e0a1455384cd153d2a9e97886290a960ff4142858325260b04178813d0ae245742f48a4a948b4bc4314854b07fa160c2d581a7050a14740948a450daa4a4c17882c1027a15c40a485e922b929162c1851d02522914221841b25e218a4553861515872a6c55cc11901952a9e2c192f10c52152c1fe85ab034e0a1454fc1490be617a454f86430ae208e409e4a9fa57215fa54dc4cd09592a1e1f0927694eb2b445678ad509d20f843289276948b4bc4314854b07fa160c522847914970524094851c948f13340a44a45a5e218a42a583fd0b0616ac2c68a47099a05242498a4494934b5c2bf4a47834e08e4314854b0b0616ac142858d0daa4a4c178813d0ae219342e58a458a3a26044ca88bd057a1304835467b804619ec694819b1a0529066f4863f1bc9277e074848d13bd28fe14b859d845a16747ba4a3d8b9a48fa51cc25506b928de3868f8d201928d61a5834707ea103233ec20905e607a2296c1351fc9093e84585fe848300340ce836d08962bb483f8711049e090433e8f770eae009486c81850a5a07f483b82b5152528ce04c8af5013528c619a85890a390ea625f83a8846716ec1194a2f8a1212aa516c34f192126ee83489ba87530f9c1d44a2b945628b426084c3153d28b65158a9b09922fba515c4bf098a131c55343a986720ea2514c29b0c29289604591a48f7b20cc5718954819b169463880cc89bb008401187bc819b0334198814909ba0cd451085a501a128862d184d50881287e19883330266270a066c0cd0b4b0b342d240cda09e033250ec64f0b2d286e1729176942f41bc7cf49e9842e06ba4f1c3e10c9e13bc28249c38cf62f4c1b883691d1d26fe0fd81f5168926ee2438a86936f07d400e91928cf733c4744819d1cd918f66528caf0336329a304c17302e226ec4db89bf02f631045fe836d06ba30da301c64f1fa117ee241848b1435167e2d18a748b2f0f9c25f8fd88a0b12fc24187550e4e0eba27fc67b0d0d109621289c313d11096010801d148d0a1e0188b85161628a45bf8ac313c6008406a8cd519b20a061b38cd2826704046a48d0c820306640cd8d40819b03347e28100819b0404099851d0b020a0418f82d3019a1802140c133157218d2119c2e30c79040608085fb0b3e1472080c61d0bba0c7c1338285050e0a042a085430a3a167c8f085f90a1211e424984970c6a04041a286030b161824510842509fe08cc5cb8b1317362e7c5d38b8f17422e9415782d703f60f9c25c833909c2102c63587008467165c1198bbb177a2f2c5e185051791165e59a8b4116762cac59f850587ce0ce45c6423383f605ec1198be117aa2fb45f28bdb08160ce47434233843a30d411944ff82e228fc51b8a1f148a05ec10e8c32884b28942cb84ff084a14142dd8c47194514160b88a17147228f40bd840b1879109615a84eb0c9e14140fd87690eb62ec45d58bad07ce0ce4212475b8c9e0b748db82708a0b193c282863b0f6e1ee438181f30eb61df63be84b9097e2ce23becb33096e2cba3adc64f0eb649ec1f38b2d24262c22282c2dd05c62c5227fc4eb0c9e287431d87b709fe1df45888b0f09720f9c3ad44ff82e213fc2828a2b146228cc19c8b508efb07ec2758a1d0c761ee43278703055e28b4011877c943b0b741718b888efb13ac327863b0f66) (ReplayFast.packedGroup 6 0x15a439780310de20bc42a281af06b2147437f81d68e5f069c03482c90b0618a42d582850032084c09e80310de20bc42a285331fea075c1ac86ff9122225444c888d115a01244f146f18c52160c30a86410c861aa42f9857914951aa62bf850f0bfd187e17d82ed0c2915a60348019034e0b242c186290b560a14109813d0ad2190c2af45698326160c31485ab00d200642a2856906b600b42fa80e30c3e124c23a80e3000a01a400c8545068a18a495f8fa71a8219cc7ee890501aa201a339ccf317a5187e0718193005a2a0c64c45698b0600c428e450385de04740b343c9840615a21d9c0772559006631485830b5600640d3806907660f22214c3e30ad10ece2f98629076615221e4c5830c5216ac00c85f30062147431485490252480c29e4399869e0f221acc16d02e6273a12bc2eb04bd074e17e809c830732dc661819b1969019e2748a86803318a400c91c5034e160c2d582850bfe152403481b30a12019c06541778bea3e9a044c1191fb500663148549034e01a416485830b5617a428185830c5216ac2f4854900320ed41d88148803301a41038bf10422083c0e985830c5216ac2f485490062163400c86190c2a060c83985cb0b9a0ef40bb851d06b20f74002809b005a022412b899111be251c4b787dd113a149403c8dd284af001404d80e704ad0c2e4248c8b10621494794425789fa1fc44308869192e28b2044c14502da095c07584ed0616142c044896d145a250a044c47b07310066034820717e2084410781d30632160c31485ab0bd2152401881a70592022400c81450a3a04a414f83bd23460fcc1fd835b04ae173c8884257828a001404b899111be251c3ee889d0a4a093e03a8dd280330224314854900d2074c18c8031034e0b242c186290b56163428e8129053e0ef407b91a307f60064311824f0b9621bc0888840849f03dc314858d0daa2a9c08c8256803304a4314899510f60064553408980d2084410785830c5216ac2f4854900621634221824f011218442e6851d02524c240a4842907ba0fcc016861f0ce626244bd87e71342269423d84e9096e1cba339c0f70c4619cc23d84c10b2e1e943d387410ee2109c205899d12963d74450467390d6044441e461f81ee110c0a2816d09da03ac18586510a16187c17081550d6a1e8497b85971309187e48b8911096e19ca285c1450886325c06d88008617254c4bd891d01b628b2044c0690b0618a42d591a301ee0844107820703e217a401885b30a92163436a8aa7094e04640a4907302ee0f7404481b70a3a034c12b830b0c4625ec4d68a1b11d10c2e4288827143620e212bc87b0c462072044c25708f60c2c354850b0c3e0b8c8ff87b10f6a1e84396859715de2b1457989d900f20222354c47b02da13b406d839917722c6c5df8b81179a27941a780750a4a1ce2185c47b0616187c0b684ed07322efc5c08a1b179d187e53a8a5286170c2c28582e323fe13ac23d87b10f661e843a384590b2e2bbc1a78af28b2f130430f450b9606188c534430b88f605b427682e10732055453386b309861aa418586fc84af142c276859701b60b840aa86b70d761bc43db91ff1676095c5c3459794fe188c5e0450b94ba188c57b43998ca2130437f424f8f7a01a2018c1a700d20b242c186290b560a141998331066a093c01884290a160e6422185970f7b0c643c745098a12143c1de4597850a160c09e832f05e21b542ed85ff0a1212b2285c6190c2a12b4284850b099a17fc2a4863f09bb084c2bf4429a05629221ccc069049e0e64177878e8733160c31481a70b5601a412782c90b1a0a7c7dd82f107323f6c0654399866a0ccc1cc849322210a9632780fb89e6165a018c5830c52069c2d5828500d20cd419982c90b1a4afc2f982a50a8a084c2998531027a075c07d82f105de0cbc176803108de0e62018c429088603ac018442990da21f4433886309060ce421440318062234c4478959120e16ec0c480db1c1500c6276816d0062262c4d78a1d12d100c623e84ed02da012457187bd11ae20dc449890b00c213740c480db0062333a3dec65107ce131437fc6ff0f3b1e8430f439990e2257c4cb89831292266c0b684f3073103ee0d3806905920a9410985830c5216ac14281d7009204f416a85310af215b42a285f3257e0cd4199858d0c3218548a9926708de4aa409884b509a21ef407d887112be265c4c1897102da13c41ccc6510b2d03ee3de847d01f6207c0b687e881f72b8c49b891f10fa0ac407d86a8854b18a42a485830b5617cc95f824f066201a40d38285054a0e643ce853d07261f140ea83bd099a45723e2c5830c5216ac2a481a700d217cc16483190a051e7603486290a92160c2d585f3034e0ece1948fc6873315241cc900b0a790e66198833307f60e62152c6290a920ca431485490592075c7e38319040e14f42ad917b07ea05ac3c78182849f160c31485ab034e0a1403482c9061e152412782a506620ecc0ea83bd09b6032a1d9c00706320bc417e81d700ce047a152c3310c52160c30a86d5053a13340ea83bc849f18a42c185ab034e0a1403482c9061e093c30a8ab90da9093e2a483fb07660ffc1f9850f0a160cd416482850032093c0a582a5027a14f4016855d03e217fc2e6879d0fa61f1448788db112e1f644bb826b031206923e9c949128a25043e9894f09d2)))) (q (q (ReplayFast.packedGroup 6 0x12ec2c6836511ee0b0414f80f702aa1e7435a43658b1a2654328816d0a32089415c85ad0c4e08d43cf87ab0d661c0c0ac81f103b601cc09e913311bd0d8e705863f1c0d089e1258e008397108400c40cd8a3203343d2816d18b2072c3788227133203941318913049609342db8993046a0d8c47b85a50c2a184c1458acd093a169c20d8e0317ee08821b1c99904c6244c2db8993049a092c6f58519044a08b47048c5d1c0618a430989950b6212743ac8421087e104c6ff8dfd0e6a298c7c88783098a0d8c1b291008c7723ac2da88e68a0b24e42da8932844f1bc40e587a518b2033407282630f5e1e9c113850505d216ec31d82250eb616343d8860d0b46245c488847b081612dc8db873d084d1ec613187af0f4e14142dd863b044a1d6c62c891d0b1a0ae417492f28c7716ec17487af0f4e08d462c88ed159a16942d3858d123a24443de87b10c751ef6260879c8a0b098c3d787a7046a1464490824b049a1ef44808acd0b4e106c28247bd9bd608b47048c5d0a0b1d6463942278396033407282630f5e1e9c37885190c2a169411389211272087448042278396033407282630f5e1e9c28c87590c2a169437887a518b205b432782e90b76240c47682270a0a06f4458475b846a31c42fe4505846a4a5c02486290a8e17f43b08909092e24141f385051221089e13188cd037222c42a1855b123207e41138e908de3072c06686f10eb6039422484530a32098c70987af08361e9c24b823518ba17f23adc6f103961e9406680e504c61d6c3d787590f4d1ebe2da85b912411e9e4d585bb12351d6e131850b1c1d1d661ae84990eb51d068c38da48de3039470880cd01ca098c48981cb04a63aba310c28315990a1620285588397072c0668efc83971e9406681cb0c4203941424621819a08f407593051c69072e06687a5039608f407587c51c69072e28c86150c3a072c06686211d3e1bc410f86e10eb218a47a4932b22e635d45ff8f128de3033474f81cb045a00647a446218a32106c79b41cb8f4a072c31086f11242244c481850b18bd18ce11685e08c4303940e587a5019a0a1613189130a160a122cec19f2269089e11382290c050a1662c8263124218cc3db86bb05d2382c142815901ee01cc0ef87af1199072e3d28c5902da033411e82e101d61ef44cc80db1c1630a46fd823f0e82167407b87d31192072c31081cd211e1bdc18989010d661a843d381df02b118866fd81cb1852163431489ad057a465c31047d39c160014161878f062e0c6417681d711d606240ef88ad1b2242ac0d6459d851626642108c591bce05548c486b50d6e38ec3d087910b3a16343ec85a30fa626aa3ecc5190c2626b408c85d110a116766fd85191c8e423c7c7859d093a2be23a0c0051272087414b874112011ef62108c590a3218cc3d987910f8a382c6fd82850f7a08fc62f86151256187451f8e470b4624cc3e9c47f0bc11f1606a80db101d1ef61458c590c661edc35d87b30d3a1ee432782e102da382c6fd828502b208fc07b803f00e6077c3d387af1196423c1148703087e072c7108c75038d1ebe1769133053d1e9e160829f05da237c3bc87fa8f4b0334437887f01ca098c42d82e323fe1ecc34e87f1090249aa3adc12913e51d068608de68e37325c3f846f1819a09c60728262819b3f8c11a85190bb603341798568819b3f8c3788271019a04a4002825506ba165c0a483f9012e0f6a261c4c3097e20d22cbc5a518e103365f883f70ada03322b5c34712d6255c4c68537867200c2138cfe3046a14642ed82710b2e186a1ccc1991b6109c67f186f10b4a14642ed85b3000a18343a082d506320bcc2af809d04e2217c437887f10d2216442b84eb1f6a1ed43b8839910a607d43ad8c2103be31521ccc235035e147c2998a6510ed09c62af823518b209c40d681af002e147c29b8533073218cc3d987b50f6e1c6c3b886bb0f4a236449f897507da15aa3d2c7a511be234423e83e1021d1e963d78a6512610e6662c899912fe23ac4ab89a701020e62138cc5902da157c2d287a5133224e44bf8901115a23ac0fa8081184609c4359815901ae206a3d2c16d0c9e18cc3db8fcf0d761e9c3d280810f5e367c6d88db711de222c1148195044e1bda3d2c8cb11061e9410181fb11ca150c45747af8102489c14b8db68f4f249c47a889511b207d413847a5919e09c444147418a32176c7f182350ad11bc67f182350a32176c30a859785d615a6072825c884b0464985428788fa0d3c1f087af0df90a1662c82e91871069e22080d082630f3c0a440fd8fc614843f240698caa194c4d14031938600c40d081991d7500c63398d288033160c2c68629034e16ac1428069059200c400c8545042604f416a861f0de20bc4177832f0ad20fdc28e81d7069604a40248131029209542b684930bd23e940d780cb005e0d7403080fd120a22344a3880701b20e8207ec7410e5e1ec42cb8899050e2604488880d084a03f23a0c8ad124217d4776472f8c76478c275886e8b2f1e843928597075e259a2b4c019034e01a410985830c5216ac1428031059204f4378832f05de1cbc2b4840505e2187c28e855f025204c2397c1a700d20b242c186290b560a1400c8213027a00c437882f10c3e14c42af8ef08dff2c844ee801f143115a62c18629034e01a416485ab050a0064109813d0c3e) (ReplayFast.packedGroup 6 0x38647058e290bc6090c3c686b313be1fc440384ed069e05643ef803d03be0212260c75b10021ef448d827b044e120442d84ed033e24141d9853f0a72085c0c980cd0c66147c28580eb098224348d78551119a19341ec82e5062e01cc0d68159002e13ec35b44c184f60d3c1f08e0f1bde1dec1168a85001a1bea0cfc7bd019a1d6c1d986330a3e089c28580eb0252067c3e986050c22052423c8495071a0e542c888011236244448e890304f60acc260858f21d1164628c85ab18e61f6467787e9100a261c58089890b7206642c88e29158e3882402c7d91c1a108c1258e208fd3385c1258e468fa7089c3ad850b076618cc075819f18e638d484f824b0fa6245a3ecce3b0496384a3e9c12902921254488840b1c591ec600287b08f7b0ecc3cfc1290f3e05223d8c1e903d6082c04c479f846a1e7624b85f315b518ce094851924d217621d9c2270eb604a428c83b3046a18cc3b2c1490bd2447456d4633846a142c07585191f96281c2ff835d092e31cc7f592a103621c6c319888d1dce3342319c1b10e3622243fa888d19de092c57583691c410ece113875b0a1603ac28c85d90f3a0ecc0d8888910a6229c3fa82e108fe16e41378cdf1c1637ec319869901e118ce27686b302b200f40ef8bf287671d6c113850b01d6380400b879d0a321d6c2ec82270a1603ac3d887bd1c3238fc1d9835d005e00ac7148215035e0c5c13382830f3e120407986a10f2e1f4c3b2891b0c6623b23e9c8790c6621623cfc807069e0d9c4058ceb1c411d9627682430902421434c86b302b201cc0ef87d903ce239a1d9c5190eb6176407582270a161ef471f8e190f3a1ec400b80cd033e1f4c71d8e29088a111c1d9888910a6229c3fa823f0fb242121d9c447088a0d8400b80270f3e08fc1d988790fe203cc35087970bc2163411687e910b10ece11f8447088a201429788150fca1d9484287170d320d4435983b2900b08fc12187d9210a1eec3ef86b70f2217842c6822d0ffe1fa6141931b035d1f7e0ac925d00ee1fec8d7880a8fb308fc12186990d421acc3cb815902aa17840ef8297045a06347bf82208f3f216c400891b0f3e09ec84b47bd802e1e7428c875b0bb2089c28580eb019a1ef40cf87d3213e092c42d880112362224276848104f6421401390910f3d1f4e09483852611067e89a8c15033d1ef63ad879d0f62089c28580eb019a0d74017802b042a06bc14187bd1c1e112470987c5a26a29ac0cf47bd800a092c42d880112362414476822d0ef6148448c92cf0aa61544466809d121a020455547b1802e14642ec82270a1603ac0668dfb1bda37d4125885b1002246c44484ed090209ec84285df0d3237e4359879f042a009c0d7835d050643742d68df30c0a44d23cfc85b000a1f3492e88cd05f646bc104809903cd1e7628c875b0bb2089c28580eb019a00140c9871b005200bc3ce879f1bf637b46fa824b1236148c48c8219249e15442a988cd013a077c6c0479f832603ac285871b005e14642ec819b1c7e1ec41c28c150f3e389a3d8c71b032604a428c9309263e389c288879f889238e23cec75b01d6089c0948149070a3054639471b9f4e1ec43cf450b8a161c6a3adc227019a04a43ad832704ce08d413f827d01ca098c2d9863f02921e747e6853e8f3b15fc3ce87a51f9a00ba3d2c1330f491ec60cc8eb08f57215c06b87fa8f4b1e7c3d580d710f21e9443b47ab902a204c3d2c5231d491e7e7d38deb033a37d23cec8530fea035c3fa88a713be3f34578475b819a0bdc2b4422781ca089a3acc53f080214ea39ec6f103be3522378c6f1033a06846cc472183be3b62378cd9d033236ba313cdb703be3aca1b2c0050e410d8e37881e8844f21bc066836306ca190412e89130c4e089a390c0b1012d1bc605d800503d608249a3802c844f03341b2863f1c2a089c4958297044e24ac28c836506c60334320825d0bb2244c10e88f70b4a265431f886f000a381c11f86f1023e2902378c16d059608ec09e80c70b1a07c44c084c123310d961b182271256001413189130de21c8410e88f7052e0d9408f82cb0476031c00c47219c221bc643782631226189e06a880e8be31464165904104750d966ef824b1bcd0d8e437822712560b6c0b680cd0a320c5c193831f04ce08d44c9880f06c623dc13e82831226325c2ec889d0b620d9415882af0566210445e899503ae01842a180290a760e822d8c1f50406237c2f8899086cb1234329927486c7203c11a89930ca60c9c18b886f044e24ac16d80cd055a0d8c131827f0b6618fc44e81e911be07d4390851f0a46149c4c88ef1128d0d8e112880f046a264c113892b019a14644898c970bb208741b18605132a16b49214363925621bc002898f024e041c72a8de104a6393a113c0cd0c0e2654113836506c616c21b2c227019a0bc41b28993046a09742d84365844e21bc06683650b63325c40743658c0e265432882f102da098c0db825d04fe16cc31f832f03d2099c44e88f711be203c15c82e503ea40142e4436384c606dc2e6832f1326164447b4227819a21bc1b18913044e38421b1c607132a146413181b70b9a18fc197899311ee16b42c88e40844f0b8411e8611131e181c178822706c608fc1b285b111ee423c31f8e41045a37da2d8c519159a08d414185d91326203c44e8dfb0336277a1b2c4e7132a)) (q (ReplayFast.packedGroup 6 0x97c19082ab053606bc14889131256264c44e826f05ae194c2d8836504a6093414c8c4922190d9676982db84923a0c0cd8f028523034c26082271fae08e4124891b12062224329847f04f20a440cd81950bc6309c80242399de6112c780422781a62a7c22984fb1d1a3c9c0cd888882a70f3c03980bb01a605948c4825f2532143c28f857321e2022c0f1813d033e17f42c682a30c5a044c10584c102a613ec229845112321f3448682050e71082e4c887dd132a409c420876d0f4217420cfc5730a7614e41c981ac82a74a640bc857301ee143c05d85fd054618b408980cd07f61522066c58d0556147c29e81ad002e08e4066810f134a4a0c3f3410f8ba213248ec40cd905a20a44158c8b043a3bca05dc22705b6039405d82630a1638d205dc153046a03940cf9299044e0334320863f0b9a1f4c10580bb021e0d94351c20903d10d9633c83da86c7131432a92dc821f1ec433c810f10d223644ba865503f20d8c3eb80751b1d0d8e48688d905be05b404f82150bd606b409e847d002e0aac4058c3f04da1aaa087c7b10cf20f746c78281080608540d681af027a005c28f82ab06c6020446688d10ff611f408786a3187d0d8e42d885710ee1fc416f81f902e209b47d74281906e215c03c87c08177067c94c80e502a60334320863f0b9a1f4c105822705020d8c1b280bb005a0fd41c988190f4a20cc70088371b02066c6c64837810201dc3e448338fae236463180751b0502ee0728153033e089c94c80cd0c7e17343e9864104160a0411a850f08060ffc05d853d027a1804412c62d0a91207e6ff8def0336389a140c28108060ffc1fc853d068e1c6c4468a2d11290a060028281268e0fd440c8e071bee066466d481990a61f0c44a80771b1d0a0629e81770fea1f0c4468805003e0fcc66c8cd5068e0a02105c3f7080a10041058533100a17d466b4805942e1fd2299c2350a65082e2028235041642344f447d3819a054c2e6850b044d14ce29989e88f7b36ac0cd8d9e8f4b216c42b81890f4a100c1fa87c119ba21a23d2c87710c214f429287211b5d082e20284010059054e072819f2532089c066851902a6082c3de86410c7e17640f5825d04fe1d643d587050fa6035c42987a507ee101420088690bea1f0443087df869e01e465e47d38e0a1d643fa87a507ee0ff4202840110160d1c2fa8ae1100e0d3c6798d2e8f7b054c072822704c6142a3a9cdd503be233237dc34f0e391bbe42d885721da06242dece7303423b6a105c0e5033e0334002867905f61bbc1e7855301320ffc3f4415381ca0b6c0cf80cd000a054c9a3867905f61bbc2e283cf0aa6026429c80b11c7e1c6c0d88af082a7039416d819f019a054c17d81eb03ce17142ab8209041637ec7058d910eb238fc0cd8853112a01dc3e1415382a6039416d82270b7a098c70c8dfb1c1636443a9803d119a233c42b88e705c209bc14b84ed08fe2fcc0aa86b70d3a03cc3fd45bd82a603940cf8227019a1464320863f0bb2097413f82670eb21c1438d88530fea222c4418627052e4b520a9c0e505b6067c066851905e21bec0a985bd11ce1d4c2ec825d04fe1d6445387050e351d4e70581df1b2116f637d80e505b616f237dc19f019a0bc407282db0cf21ef4377c5190c9a07a40db85d88cf3001404b83f90139054e07282db02a616f63de81ea82a7089c0a984e1033e033428c82f10c0e039416d929907ba16f433c83f307f60ff45b4855d0df6193425d85d904ba09fc38287a50fea2bc4377467988fe194c270896710ca38d446a84bb02da18fc17283db20b202044ad45bd844e11fc3298153033e033428c82f101ca0b6c94c84b91c6a18fc2ec83db04ba09fc3ac87050e36214c44a8bd91105054e066861105e2181c16d819f07ba089c0028873133e26840b684ed0ca611fc2de8961098a141c3a986790f2247cc47c82c1053e03dc090815502a617c417282e100e609f47fc88cc8b7b089c066861110e613b44cf819f05e2039416d83f307f60ff42de87b10f7b171471a475b93fe15323a3c47f08fa25422dec87312e6252c4ce85bd11c50c2e18588208df721ec4d4895312f6269447485bd8a4216f216dc0e50b66067c11380cd04c61bec2049189226a184428585b305b638041258e1088ab0fcc1fb854885b7098c002885b12060b6c48691af07f223343e6809700ea2a8216dc85b05b6115455080810fa5115642d84ed000a01cc9a38159120a1adc23e834f0e8e115237dc5b304c6067c94c8227019a001426084fb10b61d6c37d84490f7a24343ef8099013a0ffc20287e9815a4a2a3efcd8703be1f4e03b88cd0f9a0bec98647bd84c600148d783f9119a025c0ef8d868df7130413180051c4a1bec482834f121a46bc1fc88cd012e077c6c546fb90b600149a3840307ea1bec6c5475b833e4a641138a9f08a63c6a37dc7cd00ee2432319c3691119164600a8108898331cc260844d08a63b0a260c4c11e6d13ee1258253213d13062258ec6876731cc8538e34833f033409483b3033e0d741c19308833f1ef4066875b076618cc28f82270a1603ac0cf853f0982164423f84fa8b2313043de83b3033e14e4066875b0c66089c28580eb0fa6164437d8dfe8fa71ef41d9819f0a7203343ad82270a1603ac70786fb959615441e94591849638a456585511c8513ee0c985b904de) (q (ReplayFast.packedGroup 6 0x3247e1854a86171744287812906161104068827d15b50c2e06485eb0616032c2d4854a86171efc2e880bb05fa00ac0d8858d019a17342f5863f253200144ff862908aa026c185924901ee2134311813315a51efe3df86050bd63f4a3dfc5eb07fe152428c841f019a100c1ff834701760bf42878129000a181c09292f924921c9c059813d0c5a1e862208ada8ba3033428785190bb21e8430285a5083e17443df840307fe0d1c51080d08f7f1e8430285d10a32107c06685d90b4a17ac1c4c38901a10d5e3df804d06ad1efe3df8051106920963e6821d0f9d20660b98aa48ba302ec40c85d08d571f5c0b986aa903f246449888fb043a3be207fc8a31112222c443865501fd20662f58519019a17643d08605083e0b4c11a80bb05fa04f405983890fcf16940674389846a143c9368a2113820e241d884068a6f0d2c3ea87d10a6e1f6a3d2c51902261e921abc7d500a70d5c02987c68f4311543d047d38f8e007c3fb47a18bd63f4c05d800505fa033431f85eb0f42026c2e847a193fe152a2f5c005017610141fb82fd019a18fc188809b0afa13f439382fd0bd51c9e28c93228bd70ff409e86310a9e0b2416780c8862308340f4422785fa0014193825903d2026c27e40cd81764aa42b780bb05fa4aa411380cd064e143c094831100e6492427e81e7231215741f987d28623033411a85eb13460c4418f83270e4e230c0eb87858092053a393c0cd046a17ac4d1831101760bf495487a10d2225943c283fb16d2409c4a887551eba2bc2348c051029d17ae06683110bd61dd434786910fce01cc40f80bb25520d941e783a302e608d403483dd10322094024907712ea1c9c27483c6904b0e8c945481f863e0c9c4c89077009201440eb88bc903311fc246880e8fcf1a441d180bb05fa4aa411380cd064e143c094924909fa079c8c4855d0fa70fd41a384410ed7301c07346918bd60c4406680bb05fa4aa43d0831f064e1e143b588b712c6075c2a480490d2218140a7807320e249223b5c7750d1e1dac395823507ba0fcc1fd8b690aba3fe403987d30eaa1f0444e47d3863e0c9c10080a3014a012401081d711691e163ba868f0ed61cac18880bb2552033411a831f25320f740948519039207f43c283f307f62da42ae8ff900e6028c0528049009a005c0d8854b0c0a107c3f387d302b6050c410802110611f9e4a3802111391f4e13181b102a61f0644a92c311191e9608886188bd70c442f58617132117ae18880bb05fa4aa43d080cd063e0c9c287847f0bd61e943e081d70652185c4b147c1918222dc81383fb0a4222d23d2c1fd0c2e08d41ee896307e60fec5b4855d12ea25347fc834f00e613644518755805606c22f5c311019a08d4034831f064e17ac1d186170e4f30644ce45eb874605cc1ee84e109721d5439385eb0f0b07242a645eb89720f7430b88c103ae01241d64311819a08d403480bb05fa4aa43d0831f064e143c1ee87dd0fc61f9423f87a50f8e075c19485490faa18143f084e109721f043ba83e90f0a158c18887c90a423fe48d785eb00e60f1a3e0c2350fca01a41ee91cb0f751e963f183dd039207fc2a6856707e60fec3b5855d0fae1f443958ff900e64b0a3d0c4050f41089e31482268edb03641d942a3a3a21792113c0cd046a146411b85ac8417039c0a988a711121fd42dc80d91c69054e260871b044e0b6c48d876d1231043e07387dd0f9a1f0c3dd80d90e35033605d82fd04be26e405d92a902a6067c2c682fd0ae61e8428f825f253203dc8c487a507e60fec2ae853d041204f40bc82a303ce0aac316811300e6056c10584c1019a13ec08747a581764aa40a9819f05fa15cc3d287c1104a04f23e0c207041e43c41fa91ee8d0724244b189250d0623ca3d2c0bb25521e940a9419f8ae6143c2fe913f0a76067c1fa82090ab91e962b9854c8f430fe41b1808b0ab91ce600286910c0a0492087c82b021e2472355c90d12ea249c47a86838caa0b5c341415381760bf412f81530ba3039c27e45b18a4e3b6a1b1c3f9261a1572123c12b0a99054e28785ff02a602ec17e825f25524a641ee8073079e0a640d7813d05560d94932808b0ba20d8c4898993113a26443ee826f0b62148c3b68173048d0d8e03486ab06c6246c4bc89a30fca13a43d08738848f3ebc941824706dd1e860b9820304d625e41ee81150cda091c1288eae8e731ce47698173040609ac0cd819d1d0627d43a1c24315250d8e1ee874306c624343d089748e8709e43e687e30b72148c1018ca11db640e4781436387ba0d8c1fd8743120a1e844a6474384020d3c26c436386c624243d0896286c705cc274847f07ba04a41e387a50c0a12b420487430b7224641b1891c8e8711fc9588457098a1d0c4d2878d13f11e9648b899d0f4316e43b6c5230e733b6c753819925051aae03483dd1112229c44a88a30f8611fc2dc84e902e61aac1fd889106c622a41e3860511410f1e1e384b922291aae4468af1069e3cb22e8c0730a1e17fc94c80bb2312056c2e886ab07662222355c71b103e00b41fd8e35076604dc863890908921f34415804f1aa917464c9889d13221f7438d852308a3005c9414365879e001404d84050ab90a661e780050531054e05d92a905fa4a64287800501a6059427e83cf02a617fc148813d0533078c059809a852302ec8c480f705fa) (ReplayFast.packedGroup 6 0x1cc1418267063e4bb40d8875523b6023404593110e62203c40a88070fee1ffc40588010ff6194c2dc834f25860ad416f81f318f61c7a398c31f046a02ec18b851904fe176432692ed0eaa039c27e81b123b64c44045808d019a04a40a4847906be01cc141918904ce05c443184c110ca246c48288b1119a23b4486865325860ad40f9873103ba1c0a432c0bb062e193427e835f09820334094814909f603648908e29211e3a4a431c171002e0a0c13f823504ce264c48988f7117a237c32982b505be07cc64448519236245c4848653154a24321d9c3b3101e1a2426043b3a00605c44288993131e25bc1d9895c90a305c42608c630eda246c48b89090767194c552420b81ce1fd4444889d1c360eca0a9c0e709fa01cc1af85190bb214ec10592b70052054c087420b80e60d7c28c85d90a76157404580290416043a426c9930a462642421d0031326254440a8acb004634ba2fec53b15fa33cc57d4357811a4a8a0d3c27d0191047627d84c081fb0c7c18b85190c2a184c08e829e819b02ec06680fd07ee10142b783570c6218a42be8005034e08ec18b827d03d2039c04d816886af146430a82ef1085069e07e8405080215bc2be83fd068e0fdc066850f017604a4002862906ae0c5c0f4809b13ee462441e81a686af03f41fe8005080a150c03686310afa033405d8519027a0bbc30d92ab019103f606680bb01fa08d41ab8403109a16942fe853d042a06b405889f7109f20f406445fd819a02ec07e82350a1e17f2426cfd306ad212609981011ce2067475245fd8bfa1802421c519000a1854309811d0a06463c04d832103d117f695e878f25bd0d5e05d80cd01fa0d5c2fe878f107e152a3c7c5190a8e185430982ef023a1e3a2fec3fb07e6033405d8005107a17f404d89f68bfb02ec066883d01fa1e9c11a850f0252146417c81e902360c8429e918f0c0231747f44357819a03f411a850f0a32210c2ed92bd0bf9014e1ab8053116d211e0948519107a050c31682c50c29210e07e82350a1e153442183f50056402c29e92bd0c01210e05d80cd01fa1e9c17a854d13fe001404d8167107a152441fc5a5019120f628c81130222186a41ac2d301911e9e2ad8559079e0be41f982468e8f25e429189748d4702540f545d18ba21e9c4c940fd8a3203342ea9299017603f420183ff07f214e41a385590d461c1437688ad114e2274578874690670be489346ed82661bb23d7c0e70a7214642ea88a70fea2bc42e88e1b1c7d1bb657e8ea48d470c2c10a81b101ce06bc0588ab681fb146406685d5017603f418580e70d4600ac1c983f50ab2046c3768169062e0c640d746a3836214e41fa855902361bb40b48317063206b22e8c7af133216dc489430b85ea4aba08dc2f90d4503f628c80cd0baa1c1407e83f50ab20c2c08d88ad113a16d47a2411b819a1c1407e83f5061614ec28c85d50ba2269c4c887e3102616d4100801d023633f40cd8d108ba3033438280fd07ea0c2c2ac853b0a32175410185231066046c2e88f508237007408d48338fd61f743a3c5b51ea10c2e2ac853b0fca2054453801d020103f638280cd01fa0c2c31dc5eb134614944a845eb8a46149c4a6430b819a1c1407e85f50a7614642ea8d4506161746407881b0b6a2052185ccf91a16065494c8d2f0a3203342ea8d45140a0f7405d811b1346264c3f2891b08a60bd412f87471576077c31d411b9a8a033408d87eb0b6a1f7208dcd0b1a8a28141ee80bb0236264448982f504c6097c0698abb20ba077c46f411ba53234bc06683dd01761ebc229844905ea417469e80732312059a07ec53b0a32175445688a70f8622743fa8af1111a16d400f8d44819b02ec094800505fa03342d9863f0bd617442e6830b02364be492480d30e4e20cc29d870501fa0efc41a809b03d227fc190814300da0fec41c88a70fea2bc441dc27b13bd20e62fa8100906f34cc8168d06820333ec0808d0c906719f43768403042a4112376c00501360fd4113c5390ea903f6113807307ba001441a86ed013603f445387c3114641d4102905c8ddb025441940fd80e60f74002809b07ea1bb43a387e50fc61f4407e820323a520d605680b3261e4ce23a3c2770402029482e868b13261a743a380f2844f202c1fa83f90a7200ac0d887f502662b8208dc30b019a17442f5863f01760bf408d815b04ba06dc1138135261d089e99c822710330fcc2a647a18a46474a08dc30b01761e94169811301ee17ac06685d10b9a01a431f85b305fa4a641ee81eb09fa0f6c0698727027a1e841088547041e20cc416811b101e20543dd8811101211fc40c411b80d205c441a899312ca267c24084e9023520d613b848d13be03c4291869f0fc6239433a89b6906725e44058975112a09e429189de905b229c3e187f51122228424688188f430c2c05d80cd09fa1c9c0888113231217ac28781290a9a4a4c1d887a08f2700143c9430b819a17442e685eb06162da43ac8539072609fc414d00b0a991efe002882886171efc2f580cd0c7e02ec17e8005061620b44ff83b10a920d1c302860707ea049404d9248905b0c2c2f583b10a9920a630286070249208e00e905c86171efc06685d10bd618fc05d929906160fd41fd839b044e1c14311c1af041e1532029c35700a6208a185c0cd0bd602ec1859189226a4be4302872718ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dce46f88e311ba1d3e27084b708b2128c3a787448edb033409481490416125424c80bb107a0bf400d8865027a07c4088811300ce462428c815b011a025412e85d90c9a0d7c2a8873900d21ff43b9876d117a24ac0dc88de8ee7244c4588903119a246448b87cd12220abc16c84e1096e0fc43b9486782e6219a105c0bb107a0bf400d8865027a1e94088811300ce0334094814906ba218c0ad808d04ba00ac10587e70935082e17e8519092e447432685510a7206c4105486782e21eea431c01b019a02ec1ec84fd138a086e7d180e68417023404a821a80cf03340948149003602ec033815f0416125c4318867027a16a4326886b8bd22b6a433c0cd0252052410584970176032c432c2d30f49218e06681290292082c24b80bb107a032a148c0050422081c04d420b81760a44105862923b9210628c862d14511f7e28c8543042605e430a429180ce02ec105883d0036057c1488609a6360322148c51902f204f431886148417146405d806702be006c0ad825d0bb2193410585a9027a1824164854b0c1202ec033815f003614640ad825d0bb219342d4813d05920aac0bc820b0f4a03dc93287390ca60a444898841132a24ac46f88bd04de05bc26482d703e6475a148d0030176019c0ad815f0036097428c85d90c9a16a40bc8609027a0b2493287df0ada0a42422c24904711f7e3ef8903119a06e445847df8a32176439c85b91c691ce647389330372230a304c0670176057c28c801b02b609742ec864d04161ce22d4c00503c64592105c7bf05a604f40f1884480cf033400d85a9017613f406982fd01ce097c2d9863f0b9a18243ef80670252052410585098872126a105c0bb0b5213f4073801b05fa097c2e680d3019a16cc31f86090fbe019c094820a80cf04a40a48479000a4c6c11d8fc30afe0aac92c82cb15b6103428f854f092a142456e80171086203c40a880b0fda201c0338816908703bc41d869b135247dc42547df8c12006c3c0823b1f861f06166854a8f03033400c812908720522304c5a9003602ec17e84fd01ce097c2e680cd0252052428c8f87019a04a40a48fcd0c111cc625b92188c1302ec2d484fd01ce006c17e825f0b9a18fc07b80cd0252052423c849b2692032420683bd02261e9409b813d0e6231e42a189f10af600a430488a7112a194c41647318a7215349508211041e20e43d745a9819a04a40a480bb107a16a47f186b1892e032a2d4c0bb107a006c28c8fa301ce05a490783150c2a032c35885a904751ac642780ba803708d4066812902921f7c24d840d003503f62fa87c3172a1fd200dc0cd025205245358235019a04a405d831f01fa463c0a487df062e26e413f853f005e0d7413e873102ca1c9c069816700e611e428c80c917be12b430d86190c9a218c00d83571392327c7ca888c86af3b9c1b7888c80370d7411a853f063e463c13383270d62006c3c087f5113a2234078801f0d321f0c39583570f811e0611a853f005e0d7419385f506ae018490391a71086194c3c08023138605ec3fb47818a32251c4038513129613a40b883df078d006e017801b034206744e18e4b052e248a00dc7f5111a006c1b683711d6e3c2497f8e568d6308d429f802f04ce27246718cf7106e1fd4453889d111a2bc4450817101e2194c2a8849f0f021ac444a4863846a14fc01787ff110e23c401188368fbf03f405d8317137209f43ef420b8e3e006207ec0fd019a04a4105871f892a0522105c86304fa039c28c82350bb203f438f918901ee0c9c18b80cd017604a4065883d02261e9409a864d09fa0524130807306be082c1d9834b071e15040628153021e203c4268991003a4a0a1d9c5190bb2082c094814908f2039c27e839b077a00a404592b70765218e07e87df819a04a47e681488fb7203444c801d0fb514b60ef888281fb0c7c19380fd01ce09f429685fda692075a296c23501fa039c13e8731019a04a405d814908f20c9c38f815b25460c5c0f3853f005e0d74296857f0bfa157c30487f5113a223444a88830f86007c3ef46098e6203dc05d86090bea218c39c835d0a32150430283470ce6251c4a88513129624fc27486531531218e1ae8d2f13923a4a2fec0cd07a914b619392a3062e079c11a853f005e1ebc2fa810107aa157207ec2350e3e14fc017835d064e033409480fd0292126c296823d04fa098c31f857f0e624d2420680c50f5e17d42fe8c9f195e33e49958d428f5f14fc01787f5110e223457887c3003e272239cc7a501911cc628c86290b5914b605d80fd09fa0c5c28c82350bb2193438f8289019a04a40a4849b084211e4039853f005e462418f8327081a031c39c852d256e1544087854b03ae01240a7899102a6228a296c5190bb214fc017835d0a5a0a4c3fa889d111a225470d8a2c85271c6c876836f049a3b5c1248edb1d7e39cc763910b052514b648d8905122620ac486891d00cf194c03340fd8e3e0c5c06680bb01fa20f43148169046a14642ea82630196174429f802f06ba1034398808d0a5a1ebc2fa85fd1a891cc611a85190baa098c2e8853f064e0c5c398808b03d21564296c5430a8214b40298d571af2357c6b38d7b1406358a398c2350a7e00bc1ae8327000a157c04d92cf0dda1eba38fc0bb0506213c14180cd025205247e680bb062e146411a827f0bb2193407384fd06be) (ReplayFast.packedGroup 6 0x1dbc40a88010f22092c0a644739a1602ec48288b5140a06243c7863f08e623421c4c48b1eba0e243ba87cd0d42092407944a39a1602ec48c88c1140a06243c7863f11ca11ce17e89fe8713122c7ae87750d1e1a844fa80f303be2742148c02b0a7206c4444888d0fea1f0c57888a3003e409c6858d1d0eea092435092a4834f152495e854d0c6218240eb40ed834e03b406441a788e60e2407681290a32033c0d38143235244b20d3c01b034e0e24239812909220524200829102ea0fec07b815d02b62194034854d2516075c2ae8327041e0cac3ac8287106e1cf48ab4473871203b400d81290192044c8ef91aa871303b400d8005025212440a483fb0a3201ac03682cf071220f48c780cf078b477c30d4389800a006c094849102920fec03684010a920124148806901da069c43383dd02ea02ec17e86070c0a0e240b38073078a11cc0a789a3102625d4214896288e7219c3f287bb0fae1f54214c48d09c60f1a1e2c7e1029e26721c4c2fd10ce03dc0ad812b0aba348c40f8389075b07e410287c887131a0c35584b909c60eb4251874d0e450a460d380050252006c248814907f61004148806d052708d400d81290a324af40ea910f23060bbc0ae846b1fd10a4611a80ed003600140948175092205241fd84010a924af42a6928b0c62460c0eb809b0632213c0b340ed803604a4248814907f603b420085a50a9109d62d282350036477413a918281db006c0d380d3025212440a483fb08020f740ba80bb000a0a442a492bd0a9a0b3498d8fc3207a075c18b8267063a1d64024806b02ce031c039809b019a4a1c1c4829301da1a7c33a80a10fca1f343e187e30a462812149c2930fb50e2640a87f510261eec29191bc8527121c078869f0ee20a4c3e1861711450a4e00e87e50fc61f5c101852308510a4600d8129092205241fd8401000a0a4498d85490a9a0b3482681d68523006c094849102920fec20092bc834f006c094849102920fec2008175034e0c640b482910a9909d62d385a50f4a032a10dc5cb0c99069e00d8129092205241fd840102ea00140d3847508e60e041bf821b013628cc17c80cd0ab209d43f78548850f20b444a4275803611cc8d184a9036202ec28c80050c3204942cf8865027a031c144421b8a32058c27e920f22f9069e00d8129092205242008175017614640028515019a026c0b184fd241e20f48ee85d70c3616942548388819b0be40f440bb8036168407082630ba620f417a8067834e0972018c3cd06b5006e09480bb019a006c0a48031092e019c17a886b04bd00c6018801b017617147d180678436019c05d81290a32039c97c8fc91fd1086e06687c482a729ac0a440318036033409481490062495c3c08ada806302ec00d80cd025205240a9821b0b66034c033847905260bf492483b3006209d424a8439078a13241438950899320ec28f92a1036213242f58af089930014188857f04320f4c04d43c580ce02ec14982fd00360334094814902a6086c1d98427006209d421c8495249216cc0698479078a09ec41d80f10a3e1a8495081b10f2e13244a9888d23e617ac478931b0afd132628f85210a4e228c454857f23e64c6c44343c580e6264c4a8893313520acc26480f10d321a7c3958675078a1a8c04688e70fca0fbc00f9220878b25444bc8acb07c213a41e244c984e609dc47e88a7018e4c6c2cb81af002e147c4214427853e0b1416080c8850f0a1c4f380c8850f04a416980c7027a050c47e81f10156012432e87e484eb02ec033851900360334094814902a6086c1d985b301a611e456d858d0b5618145f3816f933e261c25b899309c2102c0b740318176019c28c801b019a04a40a4815304360ecc2ec85b301a611e44078031092a2b6c406858d0b56181440884e1081612dc0b7c457084e1cfc3a2403185fa2054329880f249204a40a484790936201c20684390062165c01592a100ae06a437c868d027a09d440592590ffe13a42f88817050e13243f64031900e2054017853f0fea149c80c803113861bec3ff823b159a031c98d82ab03d215fc0b746fb939208b41b48f2a8df3201c00b802b2542023428f880b07c21bea2cbc1ad0362085c29c416f902a1fec40387ed0fea204c401816f07da0b6437c43b385fa17344dc42938176006c06681290292054c10d8fe30417125c43541538176019c97c85191f92186c0668129029229ac2564067819a04a40a480bb00ce1db441e82fd0ee6056c0a983d30c9a0d7424c874e82a702ec3b687a5019a04a40a4859701761db441e82fd00361dcc0ad825d0b8e0d7c10587a50226019c8c480f7019a18a42a182fd059e04f4107853b04ba08442a38fc303aa28d41d9802d0a76033c3d7842102a60a4c489477381761db441e82fd00ce03340948149003613f499b83d7267e18fc12f476d819a04a40a480cb0036082c21c8fc301911ac63ef855a8417082c05d876d02b60334033877307b2057409481490036039c12f86b10b891dce10580cd0252052492b80ca8edb082c03380cd0252052400d85190192032c24b84390e9e08ec5668315059a185432685510a951d3e00d85191fc6190412e85d8841702ec41e82fd00360444089806701ee0334094814908f2082c24a876d09fa218c06980e7069a29dc45d825f0b6618fc3518773037224ac494874f1259)) (q (ReplayFast.packedGroup 6 0x2ec026808d011600c405782750922476c05581450c0e181402482fd0922124c24784790196033c09f907100c60184148813d25f206c413380d308ca0f143fe80f1075e1a6c4a88987020225921d7c65302e203c434d86a10e4a11ac0118527075e2814484446b920a248c45a89bf05ae0abc18943af875e008c2938a0512210f16453888d112a1fd444888a10efa0f9c2718676828b006c01880af05fa309424781290a32032c3d28145095a186213ac01b0062123c28c849304ea16ac1e2831f15b50f1600d8031091e09d406581290f4a050a1abc2d1262109d613a801b006202bc3028607091e4a4c56d4275809a006c018850f0252123c19380c524660c72057c01b00621244249848f025209d418e80af0a72288a057c04d04ea02bc00d803102520c74046808b0abe143c247857f0356006456d4275809a0234045855f003600c4248850f036a124c24780bb016608642bf81a78522033a059c5190bae157c1ad853906ad00c6026808b0176006c09485190292100c1ff8405016602b4058803106ca0d1c13a83c5046a069c423846b027a0bbc41f861488d7006c09485190c5a210430a8613058231fc25643c58a3214e42eb835783621bb44568889114e2bc42db8f5084eb013400d812902920ffc201808b06ca00c405680b3080a146417e821b255209d4235815b095a0d5c0648a150c320b34988854c86af0134094814908060ffc1a3851902860b2c06782d30b5a110213ac04d003604a40a482fd08e24be42548275063e4c44143c405267109d6002813d02f2219409241018e4a0eba027d1dd009d03b62e58474809f146497c8fc90c29013600d81290a32013402782cb018e03b411a849304ea16940a48a150c2a0bf410d9249053204f2076c04f009a0b2c0768317003208ea076c0ed0056013c148804d059602ec0948519020220f42eb8a150286059c30a804900e60e2415b410181da00ac0278291009a0b2c05d801b0252040461291a30292050c0b28167009247ec039864d06ca154c15b410181da00ac0278291036203f400d8101050e0d5c0948149180200c4954846d02d10d5e237863f10710a1e7f5812902920d5c0d880bb111a22642fd828707fa224419c8d2686af06c464f8d1d111a2bc48b38f9485233a547d6428783621fd444488a715e209ec0fe8d0a820303b47f5804d009e0b2c112802b0176006c221812900324c6c11d82831d2a04040a192ab01ee1e9430e8287052217d431d8c9f1a8633e46948d3d084619aa143c4790a1e00ac433801b088600142a0857f0c7e15442a9835b10a2026c1e28357050e17d44ed86ff00f21f0a143c35b005639e450282871a0634246888d0f06123412143c24b03363034143435786ae345468b8d1b1952348468e8013084628321e2c02b078a11cc1ab8cb888e7092c6d38dad1b5232dc6cc8db306d23dba1e2c02b1bba33246e88dbd1b8636842fa8ac682030014024813502ca059c23280730c9a0adc2a88100871300142a1854100d90ade01582910bea18ec50290f6809f033c02683c5107a0bf402782d301da02ec00d83bb08e60adc11a9182856f00ac15b8539052217d431d89c9071223f215bc57d0af20adc09e4389805614e414885f5193e45044e48d0b071223b2251c819080d0f1600d8519028a033c25182fd0789128e00d804f009a0b4c96080cf0776123c0a280ed025214640b2816708e6477c19484a323d2186c2038441079e11ac95444738c52013a213c7f5180a229a027c04d009e033a0a2c2ef084d013e00d87a50a32477c309861905fa109a026c005009a01ac00d80cb091e0ca2026c01b0252146402780c9142a4c5c02691df0c31013600d8129009e03242399317091e0524076802b028a013405d85a5059a14fc11d831702ce128c14885f50c7618f40e78cf8894700141fb856f0622026a239c04d0392069215bc1b10511069e11a8493201e1802080c55301350136080804d009e03b405d88b10056069c44081450191069e3e388b507de122c13687d3003604a41009317206203d424780530d3e05243b883fd1eba23020d2c01b025218a400c92f10a96123c9a84101809e0404064404d809e03b401588670176200440387bb0fda01343fb81010ffe09a415b81a503ae2a2c18f8631100606b440b82d70fea19449688201232d06960f8820f040e084c3fa8689034a204a080c129000a0b240eb83192636081c109816700324af404d843920e5013640387bb07de1fb40158867009a03240a287f50bea09ac080414582520a0c2cb81ad2636169c98b404f809e09d4064410197f2069a027c0f701da00ac05d81450202013c7e0859687130924125883a857f33b40e78ca683fb09241258f9a809f00ac43388a7111222343fa87c31042194c13d801f07de069c0278880834f0aec0fe804d014e329c3a18ca8809f150c2a288a91122131415f92d1009e4b92080c14501da00ac28c81930bea14fc31e8101034e149c41887d1009e013428985451169069e3f2884b009e01344b285451185065e48d852712090406076802b032614fc2fa863d028a02ec67c81cf02021f3441588b1009e1514484410181da00ac0c9853f0bea02ec28c8a050bae18fc080414581da00ac05d801b028a110c29c81a7052217d431d8c9f0c7a342c67c8197039e128c2398f5d0712) (q (ReplayFast.packedGroup 6 0x25c6858cb704ea02bc140c01b00e2124c247804d0a3200142a185510b561514309861500d6109418b8ada8147006c03884910056143c0da8493091e11e402680490062028c14081b12016433429c83170a860c4447487c911a223743fd88cb003e26ea140c02b0392146429f80fd059233e469480150502081c4ff81eb0afe0bcc17d80730bae0ada164c53f0262081c2bf80af8c762bc2051c01b00e2124401584930062001403a80af0592028c098863b0aaa026415c42c9803601c4248802b00ea03f4249853f1a650a0629f80fd005633e400280970f9223443fd88831986080401e865d1ed102be00d80710922124c01580750a7e00c400283bf01320ae44418281026202ba15cc5190256187c32185430ab104c646888e70a4e220a051c895110615545784075a6a606c2038c1c90062006c2218129000a01c430e854300ea028c07f82b903b204ac8f38629077e05d4600853d0a72064c2ee82c9061e1a1479081311ddd0c3e76881311d5d0b2674586851cdd0ae600d81290aba156c5f8817502d644fc1f992bc8147006c038854300ea04a40518175056714e429e82350056402a098c22d0b3242fa051c031000a02640f582751b9101d60388543009a0124018801b025214640028075041e06bc13f8317046a1d54141862902ea038c04c812b0aba09d405185d70c0e207c0a78106814715742218dd31b3e36c46eb8d8f14e6376203ac0a300ea00a442441078f96209477c40a380ea01c42a18031003604a400280a301fe04ac2ae8175005a03f441b40ff82620262051c07500e2150c02680490062006c094851905aa0c5c321855b0ab218a42a382ed05e605d4300861b0bae00b4600863b029211bc1ee84150a6e15ac10080890f6a19d43b880a7079200844a64089a3c618e443c85b710b501d60388543009a012401883590f86228c1028075040e18a42a3889107d2053c3b8807302563fe480d82ed1f8603fa03ac8a307e208140188853110601d405186871f9e1acc04486070c0a222c45084e7020e4c1a044d1e3115901c60268049006204a4002814900e20ff456f83f7080201ac04c82cf0ade15e40f582b901120c5c3aa8213249e21241ac88a91122229c446889505661944244912e8567214c3e188831152224444581f700ea0acc1f5408980e20134002812902920ff403582cf057200c41fb809915be15bc0f58579009217c40d7924f1092214c3e188831152224444381f701110ae60948149009a00141fe8adf0af215bc00d8519046a1aa430085cb00320c3c8ef861280e301c402642138a32184c2128614811301d415c83ea80e30ca42a4404d806204a428c8005009a15142a380710112084c0a484550132157430f812a8427006c24780190176032c98d930e817748b400d408984224c44109930f059202ea038c04d01a202241ab802f00e10d5e044804d01a2006c094835707e6086a044c04d0a8e146455a8fc7011218621abc005006202640f5804d0a8e03442a2801b0a3214f40278235092618042ff80190b96169c044861281a3006c24880d0852711840a4421b836a0ef2044c01b009a0324044930f0632086c01882cf2622081c10785450636013a044c04d0a8e146430980890c29084e026812907fe0522068c129240502ee00d848f01a101360268543042629c4545930f0592146430c8031000a047c05d801a84eb0a0443487d700ea2362026c54905a2075c19392bd00360134127c3bb15b5013695e854905a2075c98d8129009a050c064413390ba1f3c03a88ce8177477c068404d8a1e0f7495e854905a2075c98d820f064e00c49458357003604a402686b1017605d4099831d025205d4002809710921d6474d84f9049e0a0447a8c631dbd093e1cc8cc48267214c44a8883115a13cc8f18081236902ee29e8601009d02be3788cc2809f14f4016804f0c7604cc752404f8a7a001404b88530f86220c578824e809b00c400286070c0a049a018c01b02520134018804f18f205141ff80af01730d5c2a440af809a04a400d8031009e0a1c0a2404f809e00c40578503009a02ec00d81290a32001413a814908060ffc20280b7068e02e40378113144a49248ef86150fce02ca05cc04f009a04a413a814907fe100c1a380b7080a00c405d80b902c628949248293016502e6026804f003604a413a814908060d6c05c80af01761464254847108de05741d7860505a2175c11a813c875f09d40268129075d09d6057801b091e2a6c00d8031015e04a40b1845f095904fe2a08538809f013434681290036013401883f9028a0524057800502260f5c99b8463256e013c54a855b0a86150403740af809a006c094813f07f2052424780cb0252006c0268031027e0fe40a480af107a4adc2319336827f0134094813f04ea0ebe808814884eb02bc09f801b0f4a040209fc0af009a006c094813f0f7e09d41ff806302920eec98984911fd509d6018813f009a181c057827520e231e213ac04d04ea006c09f82fd009a00c4986855d025213f49548465029202bc3df80b9016e018499d413f815e00c402680bb0252146430d82ef261a04fc0a4840307fe10141a383af017202dc0bc823501650ebe026840507fe09d61ab854c828b030405f8215063904fe057883d0036040624780ca815f00c428c816724920bbc30d40318036) (ReplayFast.packedGroup 6 0x3fe41ff809880df013400d84f90176014c037853f006204a4002840501fa03fc6938ff904ea330c65a8cb7198e32f46648367165107a6026854c81770fe41f983f7094501d6029804d003604a42e98aad138a0524169829f0ade04d42ac83730a9901c600d8347076206d2037cc0108c2118c1314053825201bc029806d01760522037c075064e0c5c0f4805304fe01b400d84f9009a00c438287590cf201c414383570a9a10041fb80fd04ea212465a888700de220a1abc54107f6013a038c075062e006c029925500e101d600d805324aa13e40268031025201d418c81b704be11940a483190afa0a1c2a683fb16d200ac1f981b10f62013a03ac053009a006c28c8075027a0bac30a861b049e0d641ab83af06b60ad61f982b4875f0c6c1ccc4010a990d6600d841515b50d5e287924104b611ba055c4f302b101d6029806d106a014c18a807180da084c064406d8036146498d827d26520cbc11d85d3059a1852029c04d003604a4002805302ea01c403a806d07f2052424780ab019e2b6c98d8283254502ae03a81290036014c0ba804d000a01c403683f90292476c055849306ae0a44947854c86af014c026800500e201d4036801b02520fe4187d22d0291022604781ea80eb01c4094801b00a605d40268031000a01d404489fb03620ae404b830f0b2e14cc2a6430f803604a40ba82350a720fdc1eb42b9841206b418b81e8811301d40388053009a006c0948089056b0fdc2a640d183be39c2044c1750292123c01582150572231203ac01b02520c7400d8053025205d40448075092618040a483f70a7901d6094801b00a6022406881750a7e0ad400d8053025205d40188074856b01c4029804d24261532134c14908c20f4a068c3f9029202f62478ada8113006c029812902ea00c418b8327046a07a49228075800a025c1eb83f7009d01c600d8053025205d41f981b5077a01c400d805302520fcc0a4848f00c62b6c0188005062e0c9c944923680e3006c029812907e601d2029c04d0062006c28c800500a607ac3d88099062e0bb417d861b050e0d0c56d4053800a00c404e80531b9101be546862680a73be4018828104ea014c002809d00e20a2c10e811f00de4c6c165823b026a0a0c36c80bc80e300c4140827500a6001404e804d00e2215c46c88cf05c20c3c068808904ce09a4566806e81a322bc15a80d10c4201ba187c04d115e07c40fd81ff02f2220c472839d03564b3a068c8af04ea001404e82bb056a209c037931b267604d436c40898062215c278816d003604a430188eb22a2181c30885cb059223a447188e711a2194425d83e109121c02038c0310502014c02682df00e2034442a81f30112214c0c48ece81130134018885504ea08540bc8267046a0a0c43c87f100de194c0b8848d056a1bdc8328fcf0f22022443f91510c0e16cc8f9887a81a300c4140827500a6001404e804d010222e40688975061e05e411a835706b2030c0d884030a710d6611a8979004e06ac49f80e31016148406a8e3c86af225429d81890e8e3b62187c275042a4c6c44a806f031205ec73840d1806210141ce82190afe05e40d588950312038c40580d51c0d01c6068885c80a70014018809d003604a4038805304ea10141ce8219059205242bf848f092614fc15cc1ab15b50346040892680a73be402980050062027402682b880e3014c0028031013a013403880d10573365414b88b30376233a068c005006202746db407180a600c400d812904ea0b240688071046a124c8c1860105fe14f410a813c80e304a400d8053006209d4164804d0a7201c410a81af05060ae42a6920701910ae6018801b009a014c09482750592034403882150a7206bc14181b10a32186415c80b717bd0ae61a180ce80e314e41408275000a0274057807100de4c6c017933a81a301343e0831f0252006c029803104ea0b24140804d0a3201bc06891830c2a186c8ef91d481a30c7c1908539035e02bc038c721119e3dc410e8e7e80a7014c03880050062027400d81291b9209d41ff81490436123c3b1406f919623d4040885880a70014018809d009a006c06882b90a9a0c3c0378c7900a50c3e094854d053e0c5c5668005028601b420283bb019d0ae6068829f062e2b34178801b0a32184c8ef80ce81a30134163854e80e3013401882b906420b14068807085730a7c18c82f101a20014018809d009a04a428c8071028601b407184030a9a15fc29885d71df23d1415c8dc880e3001404e806f213a014e13a80531aa1013600d812900e20134164c49118ed0ae614082b784960934703428190b6243404088cc80cb124c0a4404d809a01c403280b7056d0196032807115120a040268071015a0ade030801b025201d2140c2b903d501960268071042200c400d844305020e740618065014614f41fc855d056e212444142b79092225404088528503013403880610062006c094867900eb04040a4406580ca0d1c10881c9073a030c1fc835b0aba01d2051c1b1201608d429c4075998a367c6d88dbb1b8206648dd90c321bd01c6018801b00e2143c2478493092200ac0518075034e07640d884dd009d01d601880050146076404b801b00e21244015849300ea14fc07e82b7059202bc1408275197d0b260ef8cc2856f006c0388491005601d407e84930a7e00c400280a303b2)))) (q (q (ReplayFast.packedGroup 6 0x14321864d90be19346e781471c6d193600d863d0bd637a46078d968c8717ac00d82971ccd18f600d8ed48c731744724463180363912316c01b1dc1187e64b82490a1628ea30dc01b1bb5185e60e890c8c2728040a446118b6e3ad2304c5390a7e155415c80890055181646a88dd06722342301c01b025212c2300c1291fd60d2c24892028bf73dac63745eb80363bfa295d2c50a55174e2ea8fd50bb516c616992c08b4f101404d4595997e077c683441988320fec99244cda4763c4a20cc4cd09a61062267c08d00550dde2c29137099e47e21a2c3770b2a0d122cfc38b029116661bd914889a3094c268459587e6448a2c9c01b1fe9163e00d86cc894b162c25291428afb47c428080e28aef0ec41c58346896f12dc02c457588c605222b5d17b0ada4a2a1c1d29907060d722a2c37d036514a63c1875f0bbe471c29486370ac215622a1c5430022002c67845439ab6003465545379972077c680451399a633948038cba89f3066464e443d801a10f21c1c3830291122601780c48547148424482a289ef09ec07944e38926039a26ec209035d1366107927c834712343c8869d01d2068c07a412f891a04bc83686ad03463e12268c14703be272a264ce7b1c9a3a5c06e8df0898b1e0c36044bb9fce00cc25d86d3201912ee0198660895b1c347c6915f0349128e211844d208d06160c290c321f911ee21192e687bf068450741ed83220efc25141818dd6452a048c70f0e320d9c1a8835303da069427483df030212fc23d8fb0810f00ac0178215010e06bc18b828301220322251c1d903dd121e1b0837488e73d94881447186d24b62235c443215d118600d8fc4887b073c87243a7910a220c004415789e2055a1aac7f5206a284a06fc48b09022c9203fc0450139010e021924a80fb00f41d3407b80f6272c06f920d0d2a01fc333407b80f61c641aa808100fa42ca03dc66f000601ec0c844258a02047c09384d109550fae2c985c086f30de453d43e9836e406a1ebc5df089a0934825912a87a707140df8f788793092c1e4410d852e04321e4cf7d22110dbe125836e878b412452143af9b76077c75e43a180360ccc7fa439988da0e264fb80e486df003460443598aea14ea0c2c1a1001a0612096c4cf02590d5e2439054862711ec39842dba606006207cc26d01f10b360b989bc857f10e406742bd84a60b6a15dc00f15810a7e1bc932c850b0fbc26c4075884201d2132c37d04c9093e240908481570ba405540fb945e03ea109c58123610836106916e83ff005454741a5802a0cfa0cfc3d106b503ee2669072804f100c01392ba817b00fc72f40bb85f20bcc071407180564a8404485550a7101be01887f1100e2034526881b01f62022036c26d04f6246a029c2630fe2084c400404d8426218200dc04d034a006a018c16d02e21fc200dc0310176006c248803100da014c9a981b100de1564950802b190a156a037c06d0036014c9a9848f042e2312018c06d00a600c400d81290c8618fc0378327050601c2037c01b00a618fc03680bd00dd01d612788ff0b1e23f2037c1290292067c03785770362082403a855c80e301c418741fb879e0a1407f40f185da3ff205dc12901760522063c41d25e901d60ba92a080e3143c9578129000a038c0fd8c0108e901be0cf81ae80db014c018801b0a3201bc036807104762b3416686190c2a18fc07191fd15b501c6037806d2636014c0268031003604a4002831704ce08d403a80e3063a01c40fd8e95018e03c44588889032e20047ad871b1a3a342c67c817d021103c60b6804d05c2084c4468881114e1fd4244865301aa03c435081ff06260af415788a90c0e222a0ffc1ff03e6228c2a9888284271c6c87680d506de2054403824d049216c2063c0e310a6031c42d41fb82ea124416481490132100481140c78fe23a54430871b004643b2038c06f0252006c18e803100da038c029823500ea099c03884f7018e214c43c887f10b61fc42db84ef05c618e443487b302ea1a745138860818f04a427884f312fe22b4490881b02ea035474a83a080e301bc094801b063a00c403680e300a608d403a8267062e4c6c026807106ae031c03981e70ab6157c1ce817507ee06d407e8e950292123c0808213071215048d580f7087a0f5445d82bf0d1233bc444890512220ce433d40c780a601bc0368267046a01c41ab812900360c7401880e3063e0c5c026835901ee0a7c05d814904c211e424880c7115a248440d80d50e35031e0b682e923c605643d9869d018e03547ad80f4818f1fd43fb880303f60abc301407180de04a400d831d006201b40718053046a01d4133804d0a322154429887910fe216c3f881fb0b6e0b8c0b8848d0c063ed415e82af05761ecc43d885d103a1e4434e860d018e27e40788261083a21dc03886ee86b30d5c0ab927305c224821abc6b70d761a743db91e31356248440d80d5091a03c2037c01b00de1244094804d02920fec1cc424f8b2a23fa0f4c0b106c502ee029804d0ade20642ac40758a3229f2037c06f0062006c071807515b6123c029801b02521464600814908ea47bc31f923480eb08d414440718aaa4bd2037c0530036146403783170c860bcc17586150ab6157c1fb824e80df00bc067801b091e014c02680310252001406480710882105403a825f029202ec037855d03d2) (ReplayFast.packedGroup 6 0x11e4173855b0c9e17ac31e824b047e06247da888b0f661ee429982170f221c0c49985e30bc2147c11581af050623ba07cc1cd05f203e4069816481f3006c15381cd01760254493808b0f9e0f94039800501f23e8c18587f3046a222c4998201104503e600d82a7039a02ec04a89270116140449c8073025200144818a3303c205248f6892301f224ac11991b3258503e600d82a7039a140449c82e3000a03e43f941e180360a9c0e68501127202ec04a892701161f3c1f2817309de02242ac864f00e610041fe8923124a180c49683c70916200a0e6c01b054e073449c929f00360a9c0e68939000a217c04480bb0252233c04e86790aa205ac301923f0c9224c423c892d12060c5c18c81f909ce074c06a880283a7006c1538903119e0b9405d80730bd600140ac86b70d721a7436f81e1047e062444581ad126a1fca0e6c00500360a9c42f80bb00e613cc17481cd03a6240c13180d3082d074e002801b054e217c17484f3017601cc2f5824d082d0736002801b054e217c17484f3017601cc2f58fb50f6e1aec05580d304c6240c1248ee4811302ec00d82a7011224ac0e681fd03a6191c49c82690236240c07585bb1c8509a600d82a703a6191c49c8089125609a428285bb046a3e8c481426983a6006c7ab41d38b66006c15381fd011202ec0398519000a074c2ed85d502360bd43f9832d144a19f418887cf111600a4134432d80360a9c05d81fd03a624e4044892b124e13a40398129000a233c04d82e71f6a1ed439692c31246100c82941d3803600143258a8103a507f604480bb003604a428c81fd065a176c88f864b05fa19e40b38148865b006c1538089125607f44818647127216ec7a242298ca608b4114921683fb073400d82a7011224ac05d85eb000a07f404a808d05ea233c3e7864b03ee24e43f9864f05ce0cb412f92af046a09f4445802912661414477801d060208a467e432d80360a9c044892b000a07f43f980bb012a233c17a864b12720b9c275808d0f9e07dc03981290a3216cc7f6825512460fbc00f84ff014907f60e6801b054e022449580bb00e6001442f84ed03fa192c49c82e901561aec3db832d04e107f600d82a7011224ac002885f09da073405d807305aa0bdc0ac89390d761edc39741cd80360a9c04485eb01a618f4124890301ae0586131851925f20bd42ea823504b9046e002809d05e61ec2044c01b054e073446780bb025202240a4811b080a100c05882b9111614f4424411b80360a9c0fe81cd119e02ec0398129000a28cc04c87cf02c2046c188831d11161fcc134c931003a4a0c28f884883fb04a4044814907ba006c15381cd119e2a0449c864f017601cc002817507f20fdc1f986a30962248c3e78931124a217c49684b909e6200c0b9848b003e141c81d89f48113006c15381cd119e2a0449c85eb000a11e424984910fe624cc491827b04d2240c17180f90a26022435186090f9e00ac42f9213003e06c406a80af03fa333a289c01b054e00143f981cd119e2a0449c826912060b8c07c85190926175c247812925ea12c420e426980360a9c0e688cf05e6144a0e6c0bb00e6006c153800503b207348f885a11272217c0ed847909261fcc499827b04d2098c06980ab0c3f1abc35b4269839a02ec0ec80050b42027433c82688a27123c2898c0704b9144e2478465182109a6094826883b704a433c8148839b006c153880300360a9c48182df017617ac094851902e209b428980e302c2192c49c864f0c5a12c41258189125a222c2728f450bae3a840ed8fb50f721c0c15581cd09b222ca07cc0d30bd6006c153847908c6119424784930922180449989230b6e03e47978f1904da0da41b381fc81f303e475f83691d8d144e00d82a7120617ac31882490c59035e00280d70fe50fb61f6852123a50e2611a820a82cf146488e85d9046a21aa099cc970a16203a05dc6770266059c32880bb02560ad20b3c13303d619dc2aa801b223e3fe42f581290c9a18f40b391a502ea06d42ba81490cd60fa424980710a72165c54480fd015e1b4c677851319664bec67441678c7a006c33b8133223e17ac09483d50cd627dc1ae80e504c6095430f85d11c6904ce33b8129026618f40b383890aeb15d41ea464d8cee006c0948519127633041ea416780360a9c33b813302ce19342f582490c86240c335826281af24ac06b885e8cd704a428c83d5052628e42ea464d80360a9c33588cf03be36220b3c01b054e0014924868302ce19ac32641678cee04a4099816b266e495c31e85eb00360a9c124816723e2190c48141678d0619dc92485eb02520d7430f8255180e293a099c6770bd6006c094850f07f20fd40b386950d0604cc1e586ad147a1b4c076861f0c791b4e015801b054e00143358ce10d631fcc491801f0f9d1ab633b83f907ea00ac1fb801b056a14e405186ab81fa1aa60578d468d2b19dc1fb855b0267059c33b83f90d2a17ac00d82a7052e04ca0b3c67707f20fd401583f70a1e49240b181670ab60c5c18c82f507b606b491c853d01fa17fc34dc0af1a651a5600d8e66826707ac0998dc88cef006c15386510d061a342af8677119e3b840ef8dc88d1b07ac05d87a88cef1944341855f0ced1a0e00d92490cf703948f880e28cef17ac00d82971cd119ae2f58297003637a232ec7ab11bd19460b1801b054e)) (q (ReplayFast.packedGroup 6 0x6c0ac40d7811e00aa055c06301560f3c1fb83f3079a0fe41a380d70572058407e80da81af234446687c901b6007c3fd40ab80c6006c0948149015603e422d80d70956053446887fb119a33bc011801f11061f2410a81ad02b30c5c18f82a0829b006c04a89e081f304a40a4848f0926018c0b2814d119e240c04780f8829b14640948149091e02ac23b841d0112046408040ab825205242478493036a018c0b2801b0a320a4c2eb911f119e2344466934d029a154429c8c9080c7006c09482630b9e02ac149806305d60a8418f825c81570fdc1e683f9056a14e405180fd02b1018e0b681b704c6173c00d91f10252052423c848f00c605cc05582f30c1203f4106815882e7098c2d98089000a234447387fb012e1f2413d815f07de007c12e871d04fe04c2031c073011203dc002808f011a031446888eb10ae237408f804900c649cc46a86050d6a0f9c25f8725075505b60db82630b9e16cc00d91f100e6022407b84cf005e00ac80b87a304fe06bc1fc834311ce1fec47588570a3e3ea413d92730f32178a0b2c28b01ae006c79241618056233448288010f9a0ae400f88890a7a19cc6974159815e34ba0a6c0f9011e02343fd80d510ad045600d8e2a81f300ac06d80fd01d3069c0d840db9a2e092466a40d78112006c0948323079a116c14984ab04c6405c04a808d099e23443fd88cd0f92007c67740bb80363d32055c5190baa175c23287a28113190c044408b800a0fdc2d340898176006c15381290a32001404480f90156035c322808b06ca052406d89310aa2027497c8465076626ca06dc01b054e03e428c80ab0252022405d808b06ca052488e892908f2240c46782df0b6601cc2f580050ac207e42ae8603125a18f412481891116036c3e7808d042a217c273815903a61adc11a82830f2224cc24288ee81b7006c15380ab120617ac04480bb0116146407c812901ae0d940a4911d0c0618f4124892d0caa24a432285b3000a027c0b983f125a60c4c232892a811703e404480d70c8a006c15380ab120602ec03985eb0a32154c0f189310caa03a44d98235027a0aac06d816d01161f3c0b98115029a222c135866d048618f20a6c1af035a147c228411580360a9c05d808901ae03a42ab8927125613a42a9893107c601cc08a40db80360a9c04480d70aae249c074892b09d203e428c80ab0c8a26cc48180bb00e604a4002885f05c2036c0ac86b90e5a4b0c4918499268e0522074c01b054e022406b8557124e154c49883e301f202ac48185b3017601cc09480050b9624cc13780e910be026427882c9124605347dc878c81d3006c15380ab120603e406b85cb126609bc0448557124e154c49883e303b216cc05d80730bd6001497c816d0116034c3e788670fe6417431e848d1d42090c114865881af006c15380ab120603e42d980890176146400289390bae193c07482e3046a233c0f181e5027a0aac06b808b012a1f3c3f989270ab23edc299888b10ce09b43dc82010e05035e00d82a7127203a446780ab0a3203e42eb85db0926240c17185b3011202ec03985eb0252001442f80ff09e6023c7da89270f6e1aec31e8249255902ae07c85b3017601cc00d82a7000a035c182830d02ca24cc0b091f10b4224e442f80e909e6233c7da87b30f6e1aec05580d30f46222c0d187f282cb03e400d82a70b9a059449c416181ae03e4044801b054e14642ee85d502c2447c2a888cf03f224c20b0c0f9011214642ee85d50c8a035c05d801b054e00140e6816104ba027413f85531116080c49841cd80360a9c49380f9011214642ee85d5125611fc06b85b3017601cc069825903c2248c0e6816d01c907360f888cf0aba07d44458535035d05b604480bb00360a9c2a9808b126208143e740d781f216cc044801b054e00140b6893923e21734495893301ae4be43f98259039a155c2a9892712620f8c8e9851f0a46137444541cd84f605c497c80d30ca611fc07c80890c8a16cc05d807300360a9c09488cf06ca05240e689270b5213a409e82ab03c2248c60a8495095e24a4496863d0816115c0ee87030e950786274834f25861d2422c41cd82e24be4069865301f216cc04480bb00360a9c2a8808d0c0624c43e7892d07e20fb41898923092a24a206bc01b054e03e40b6893923e202243228569000a006c153885f01f205b449c85cd126647c449585b3011202ec039826704fe1fcc06b888b039a0b9446785570aa6249c49883e30f41073627681590d6e1a743bc416d81f216cc04480bb00e617ac00d82a70a32001431b864f01d2233c0f28165126617542d0885f02da13cc1748fb50f661edc7e787910d7602ac069825d04ce09f437b87f311de08ac2e4416581f2173c05d808906be006c153892b0c6e04a40028f2502ca05241e781fb0f4e249c200834f1245059611a820b01f103a631b80f90b66022405d801b054e04a40ec82e706ca157c3018149125a13947da87b30f220e2400d82a7011202ec09483d101f216cc28c8005126617540ba81b512461fcc78a8f2506ce03a207cc089017617ac00d82a702520734280893901f2233c1b2855f05ce052404684790f9e05cc0fb8165120616847d1892b04ce08d413e8ea11266141411488ee82cb006c15381cd0a0224e404480f90abe02ec301892d09ca233c04687cf03ee05cc09483650292) (q (ReplayFast.packedGroup 6 0x32c20e6c0a307ee00b41ae81290a32098c0a483d90aa20e242ea40a3805e015c07e802d06ba006c29e817300ea08d4051850f07e617fc1a381db03c2097417a81cd0cb9078628c85db09fa04ca0edc0fd005e05dc66a934f19a5028e017805701fa14f403a8173005a0d7400d812902920f642ad8a3d02ce05940d34057805a0d7400d812907f22a24061839d063206dc0a483d90ab6059c324404d803614641ec89b30ab500b60448129009a00b40a4848f00ae01340518129005a052401784930a7e24f407e8173242601d4098801b039b344c29b81df196232d42c88cba82e703f4017853f0d3500b60268089003600141f983f9005a01ac15a845505a2075c18c8aae805b022409a80a307f201341fb80fd005a14f4044801b0252001415a930f059e115418c81690542049c2558415019e169434d40db8b4a1152051c12901b605241fb83f307f200ac051854c81b7013404481290a1e124c2478ae7019e0514141802b0b2d035e0448005023e0bfc0e6406391a21fec00f87c880af2b9c0a2404d8112006c03181d9009a098c0db91f10b9e05b42d980d704fe06b400b8057099e076c80b8479091e117407d8adb0b1a01bc33889ab10f225444c382a512c9035e02682630b9e06dc03181d9011204a400280530292123c916827d04ba057c04b8ae70911014e29f802f07ee0fe40578172809b04a4029831d00a6005c02685b301ae018c0ec80730112006c094851901b6022c29989e90292175c28f8479091e11742a884cf269a405c07d8adb0b1a07844038801102a203413785e30f2e202439483a883c3022407b867110f203cc48d412d8ffa19c439c40db80a6035c09480db0292124c29c92a081b7014c02680d700c60764044801b079e0fcc1e692410cf2057c32586230a32175c1f980890352179c09e813701b60aa42a640db8112006c0028125082a04b422a405381ae018c49e812900a6124c0a48323079e0fdc1f983f9105214f407e8075034e341c29e80750312036c44683671a55069e48288890a4a2462029c04d01ae018c0ec801b0a32175c2cb853f00a61aa40a8c01b011615442bf8319157901d600d8d4680a7035c2cb853f009a018c0ec893d025203f40f283f9011a0a4c0298075111a214c06a8e1f192101d6011871b01aa2182029c53f100e205434487f50a4e3aec1b48ec4809b035c03180730252069c0a48479092601d42cb853f03c2078c0f282df009a014c3fa404d8b2e079429f808901ee01b4026885301aa187c0a8404d804601320f2cf5b1001078e29f801b02ca22240cb8d4683c3035c09481a70292124c03a859700c601cc04680fd03c20d340b2888903ea078a0b2ccef02ca34020f1c9051236222414287cc83c3123c044851908ee10740898100839b04ec09e40758252069c0a4849301ae018c0ec801b2542133c29c8075039a0bfc0e9c5510c8d0736094814909264a8429c802f0a3e005c247847900e6022407b851905e20734310858d0b561504037806d01ea1a6435086b30f2e17944d5927310f10736094830e80eb04a40d38149005e035c95081a90a3e476c2678017091e124c23c80730112006c0028649027a0aac0e982c1058e0b1409081a30812086c51581cd101a01d403741cd811203dc03681cd20da03cc41541d381ae04a40d38149005e4a840d4813d0a3e133c00b848f092611e403181d900e6022407b8005202e047c19582d3034610243fe806d039a03cc48d89110f3624720e6c00510f2428c3cd887a8347006c09484aa81af018c0ec8129062e08d407c80d70346069c0a4848f246600ba0d1c089003604a428c85d70c960d940a4845d099e12ac80b40d7846a0c7c193806303b2022400d81290a32001406b82890a7e068c0d38149091e040457382370912075c04b8113083a11dc1e892512429069e28783cd08e9068e11a853f01f20c5c03181d90112006c09485190bae192c55e8365015e052422e84ab202e02340b9c0fd1a6505966778fbd199d035e11a806303b204a40d882830a72022c18740638036146406b88d100c605943fd81a3119a05cc0d881a7062e08d414180f911ce14e446588cf157a087447585d70c2105ce4688129000a0e9c0b98023092605241fb88e50a7a149468541a7803606b410a87c9003e344a0d1c263036e173c771817391a200141d3853f0262008c685416d81f24c520b2c0d711a201cc04480f7002e133c01787fb10ae122c07988cd02da0bac3ae40f385c203546218c3e80c7018c22183bf02521a140c9831d08860efc0318685032642a406b88d102521fec07983f9011a052442b849301aa14fc38d40f38046122c135807300361f241f78201014a1a2c34e80f30492349206bc06308860efc00d81290a32447c04780d721521a1411e8193005a17d467785d7092605241fb853d193e092438d40d7811e035c0b080fd1a0d05860d882090c1202ae11a81ac80c702ac031814d003604a42558ec902b3116c191414d812a02240a6901680c702ac044812911a2058403188cd0ff6059419183cd053e495c573815882cb37fc68280d5003e215c04687c882c302ac26791db0cf2076c0da8159891e04a410d86051d7102ae055801702ca01cc04480f70036035c46788d10ff6133c24581db10ae124c473827b01f24a849a9934b11d649cc7ff86b681f3) (ReplayFast.packedGroup 6 0x43c3dd411d80d2264c4c389a3133e1f94087c3f10625023600f8089025205d4072815d23da125423c80d3003614647e6827d04be16cc2ea8abd15b204f411d81f101961634089842702de09e42f08be70f2a204c3b885230ac9015e00d8519223e3fe42ea825e80a7006c7ac401f8252014c1318519003e05d412a85d505ee09741fa8149092a301a029c129003e05d428c805304aa1762029c01f025205d4044801b000a014c0878c150932174432482f10849014e00f812904aa014c02b8129003e05d4046810f182a045c0788383070a0af42de8164822f382c6fd807103360e5471f410f803e0fd464d408d803e0fd4094810f0292014c0c9801f182a0e541c280291c6a015c26080530252007c0ba850b1fae02340cd8a950ea5043e029891b04f2194c02b801f07ea04a40ba808901ee006c40081710292125460a891100e2142c28089210146240c16e810f122e03ec08984c310560ac409791d6821f102c7a740a38112044406540719c1637ec0cc8cde80a7007c1fa8129029204a400f817500e2222402980a30ba2035c4908057123611fc60a80631002142c0b8806d02d201cc04680950f9a23340fb82e7021e005c1ca838509823f5c11c822911da087c14186e313d23d8448c8f832399043e0fb81b10c4a147c48c83f123a5028e1fa801b025205ac031864880e3015c00f83f5025205d400d80710a02052405180d7182a04a406c87f501e20e0c1c281b081e3211426040d780363922051c5d10b76014c456407180ae007c1fa812902ea006c12a81490a1638d42e885b90c92229c031c317063201c202bc01f07ea04a40ba801b0a32244c02b8999223e05ac12a88df0bb226cc40781d30a020c5c18c8c9700c62274038c1ad072a06ba031c1930312213429d8e0480af04a400f81750c6e015c12a85d080af04a400f81750099014e11a9200809b146431b85db1226006c7828ee5005b0924724401f805a014c00f804d07f208540d7805700e20bc4031407180ae00b400f8053009a08540d783f906ba04a40a4807107b203c4974407180ae05b428c802d0bb6007c029804d042a06bc0d6801b099e04cc3ce863880af007c029804d042a06bc0d683f900ae00b4044801b025200140a480a3021e098c038813d01ae133c093811f01f60cac08b40d7842a05a43bb81e701ad043e28c89c680e30c540518129009a0fe40a4801f00a608540d781ad005a0224131810f00e214e424d82ff02be31e421c808904764d22087c129009a0fe40a4801f00a608543ce81ae814704a402683f90292007c0298215035e00b400d806305ee059c0e9879d0a71018e00d851904ba26cc0bb8648809b007c02b8053005a0d74044801b0a32001401581b102c206b42cb8319064206dc150804d0bb605dc325836502d24bf4093404d803e014c01581ad0632006c19082a1036e085c0f881b10a3e165c8058161005a192402680df0b4a152a026c02b000a01340b280630d6200ac0b28867055a028c0dc87d28147255c3b48946809b219c46689051002240c3e6891907de09cc16c82ad1f5d007e029802d0036146418b823504fe03e414185d90c921744026820d014600ac3aa851f01be3534031810f120a200400f87cc821f219c087880f0f76205440181f70239043e28c85d9021e007c0fb894712a2248c08ec2ad2011043e3ee882501b2386206fc02b11da23c43ff87cb003e0592051c0530506022405181ab269227ea051c04d01f2014c18b8057011206c40518169008631e2051c089003604a400284cf0956049a026c02d046a014c047827f00360c5c28c85d90c9217441ae853903621d54642855b009a133c0998e42811f08d4051405780a6015c04780a387ee0fe4113408f805a04a40a94067826618e202bc053005a08d429981a707e60fe4015882880a7028c0478057005a019c0298235034e0974179867880a700b4051812900a6054a033c02d0a32028c20f808f00ae02240af811300cd028e047816d036e098c02b802f005a0d741df80890252146405181a3202e05340af825d046a14fc02985d50292054424d80af084234bc66c86651a79028e017808901fa0fe404680430189023e02b8073005e00b404480f70252146405183f9011a04cc047871b0fea222442980df01e6043c2ed816702d5043e016889d111a0d7408785b9114e069c08e410f9c7e0db4714408f805a015c051808d026600c404783f900e600bc1ae808901ee14fc0bb810f03ca069c0e684c10d121f6427d826d090230a47148e191bf6111c1218199111a214c1b5909320b1073644e880f0046251a0d3c1290a32184a087c13319aa333c087868882ef04a428c85db0bda05aa087cccf011203dc0b28cdf11122334489885b089e09dc0ee8bf5049d028e051853f0a7a0fdc3cf40a381fa015c039802f005a022400d81290a32001408780a3012e057c0bb85d90bb608d432583650ec905de07e802f02ca22244668905100207d413b848b07de0c1a051c057005e00b400d8519223e025490985db026605940d38cd880af00bc016801b0a32015c07e80a303d6447c1f485550bb614f40b281a700e9028e05183f702ee1e7c29f41978f3a05220bbc1cd01460fdc017805701fa00b41ae812900ea05dc0f081651112065c4828149092e3fac339417781fa00bc0bb8ccf0a5a))))) (q (q (q (ReplayFast.packedGroup 6 0x18d421c80270252013c011814900361924169863508f2192c28c85af00c612449a9806d005a04f2036c01b009e008c3258027003e022419385a90ae24a8457381b1017e05ca031c5b3003e022428c85d904fa097409e80d313da03942b8855d261a043a016c5190bed008e28c8027005a175c00f80bb0252008c0a4808900ee1244061815b0d1a157c300801b01a63d5c00f855f0036018c31383af00da092c770406d803e006c094890d1002246c4908911120a0f84036865309de0d5c19c882b12120b4c2a385410c6a22c448c858d03e60a8a061c01f0a32175c04492f51536107205dc519004e00b42eb85d101750136026899880ef00b401383bb0ba214642eb80ba805b008c0278027003e02240948519006209fc13e802d0776175413180d302b61a340a48479092a00bc0a6806781fa04ba018c51904be097407085d4805b006c0948519063e09f42d786348047013c03880270112006c0948519000a047c16986350292019c1dd85af004609f412f846504b9008e094801b000a0224038811f05a618d428c85af00ce124423c858d003e038c0168031018601dc01189790b6e25fa011c01f004601cc040806303ce2a740f5407790f216dc43f402385ae01dc04480f702ae1e6401140c3926616dc49c407792a216dc4ab4023803e0d6c04480f700ee2054079801700460a440d888a680ef022407b85b704de179440d80d501e60db408a4031806204a400d8005011201c408f82d30c6a163400f80f7121a200448d89031242216c488890509de01b432983e100ee489c35b86b30f221bf42f284bf0a42031203bc85b003e2434039807705024c343e6402d81c614642eb8129003600140448071023e0b4c31a801f0b1a030c016890d1002246c48189210b920b743c68fcf1f6d031648485411231030e00d8ee4805b006c782801b0059019e00d85190baa09c4075806680e3006c55f404f8252013c0a4406f818209d46cf806f1b9a1d041268d8e80df22c40e78d5080c723ac47385b71199013e094801b062a18d421c8479018604a400d83150c6a163418c8317004e007c04485190b5e2b9c031849b00de030401581ad052203f402782fb23e209d40c18804809f0c5c18c802b035a03f400f807105e6157c2bf804e80e3146407185d703c501be0448315062e009c094801b0c6a2b9c061858d06320b5400f80f7000a01cc04c807f018a0bcc17d80172542147c09f806f00da03d434c86a10d661e5c2f2897902ae21e2031c01f01121464248806301ca01c403f82f305f6176c09985d1022e109a038c0e5003e0c6400d80c10db201c417d82f704ea04cc6c9407181ca14642ea8263026617440388426818704a418c808902be052406180ef092a018c57386d881df009c077812900360c540a485090c6903be0618129011205240af831909220eec0158ae70181030e094801b062a007c17e82f90abe02240a482f50a32009c2eb815d05de057c31a8319062e06b406180ef0922036a077c1ad08f214642eb858d003e022480185d101b6125460a80cb15ce4c3c3fe8e351c3604b400e8eab0fba066426040db81fa078a02bc01f06b6059430b8cd4804f1694827401f8252007c01384930292015c094801f004e124c0a480db019d007e013823501de007c04480e501ce3e8c2e689ed06ba0f541ed83f70f4d03be013812904a903a62ad837106d23ca2053c55b0a7a2124446408fa0f2029a02bc3f307ee009c00d84550b4644c2013c08f004e007c04480e9005e40bc02b827f01c6056c99b4057811e007c0748027005e047402b82190112006c077815d02b62af409e8777027603ec08080e681f7146491585d5061503be08e80570432007c01380e9005e06bc28f808f002e11e406980890036001407280e3091e119422f91f1255e095c16a812701f6033c04480f72652163403780ef0ef61a644d588790d6613cc0aa40e980ae0474047801f01120e7427a89ed091e2b9a03ac27f0b2d015e047802700ae123c01580e9003e023c02b8465003604740e980270056118c247893d08f2034c29f80fd2426033c56c813100ea33fc00d8150826303f429f802b111a229c3fa87c3110622b45a18bd309ee0fbc0fb82e70d3e0c0433a80a70092074426b888080af047404784790a1e009c00f80d3011214641ae802b13da039407383d902ba015c2a885d506163e8c07e827d025f14fc00d8d47026214dc0978cb503be33b2097c01b025e05460cd8d12825f227445387f5110e22b411685b517cd04760978027023904be047801f003604bc0a884650af90546013835d011e4cdc00f89ed011104be047801f0a3204bc23285d4825f009c09780af0a72007c044815120a230bc01789ed127a054e4248d411e2e18cc7944151803e009c047812f029a14e428792a125462a2418c855b04be0f6423180e6829b143c19392a2825f009c29c808f0a1e007c044801b036240bc01592a1190a09fc07180e702b611941ec85010ab5047629c801b005606c4355408f804e04a408e814907ee0fe40478172823b009c094814907ee0fe429c8173004e4a842cb408d86320c84150402782520fd40a4812902ea007c06980890036146423c849523da27b4072815d011a09fc95780270b66175455e810f80d2219c04480cb15b6044c2c6811d17ce203c4098811101a) (ReplayFast.packedGroup 6 0x1a4415787f5112209b41fd82cd01fa0adc68f4031804606c400e8403009a00c200ec023003e00140ec801d0116026c026c0ad00f100760ec8023003e006c02690f10102015c02980d100c600740cc8ee080c7013c00f8063011a09d40368168811b008c2028215015614e2031c02300c614f200ec04f0046007c201827502d201b400e4081804601341c9808d009a020402693210045014e00f81d900460134878861a809b076400f804d011e1574029408f80461004046c4050055014e026802300a601fe1fd83ff0055014e00f8627009a013c011806f080e0e2c1d7807f1b3e014c6c7407f83be3b3a037c07f0045014e2c88db0809b008c02683fb080607642ca808d00a601bc2a6404d8b2a06c4011804d07fe03f2026c01f06b607642ca808d00a606c40278347009a0ebc27e80e9014d02360d880230802018e20280fc80a7008c00f8a90809f008c0278405080200ac00f80892112014c2b981b101fa02342ca8062811b014c00f80890046013c20290890aa61a32031c023009e1014200802b00a615cc0d880fd106e220a029c023009e1014200802b00a615e40d840538046013c2028401005603f469a401d803a1f0a027c0230a1e0f7400f80890a36014c027806308060ffc1ad8347010202340f7808f0392484403a80b7036221240a980a700620d5441088911146225445680af091605c4263865509de0b9c11a85ff0b661eb2047c063050e008a046c06300a6007c0f588330236038a040c023080614f429c8215046a06b403fc0b700f30a1c03ac02307fe02e2031c053009e008c00f8089211207ac031806f0a3e0acc1c980751b9200743eb87c90fd61f8c53284ef05ce46e200ec01d00ef220c8ab8d34803b007c03c880b112a00740ef8d0c80eb014c00f80892112008c031806f05660e4c805806d0296083c18f85fc80df07ac00f801b000a01bc0d888490f8622541d380791bb501be01183dd002e1c14036814b041e06bc18f80f904fe075c40f810700920814033c08f0acd018e029802300c6019c03781b1005a00aa037c01b00de00ac6a5406f80460e4c69a406d80460c5c18c81ad264206ba027c01b0c960bf4027406780c6005c0d880230a9a2da411a81ad0642006c094854b0b4a418c31a40638046018c032c02d01f9018e011870500a6015e00d8d4a80a7007c04485590aba0bec027805302b6091a029c01f0036008c2ac855d01120fec1ff908900563fdc29e80fd00a6039c51e86a880a7008c1ff83fb003e0224844855d00563fdc07e853d0ab2006c94f85cb0d51013e00d867a809b14f400f8031075e01344ba893f112a14943908dd2809b00c429e801f06b63cec026888d10a60d9c0408dc0809b007c1ad804d10c202043de404d86ce14946e0808110ed00c60f5853d11ca234444185251e7500b61fd854c804f00c400f82ed019a1ec2011c129004e08d4011802d0062065c0d7403180360232016c023004e08d400f8129000a052424b80a300620274435802c8063028c044801b15722782016c027025205242498023046a095c0738497005a00bc044920f0266015c52880fc805b009c0949052804704a40a48089000a00b40928027004604a424c84971fd62b9c09b804c805b04a4013801b0292125c25581290a32019420d40278046022400d81290a32009c01681130062013c2d580cf15b609f418b80e3252204cc2ec80d70c921742027c03102521c7a018c089004e00b408981350046007c28c8005006200bc027809901fa014c13a8ff90be2033c2d6834301ca0fa42ec824480a7006c665404f803e022405f919d00fd00c60448027005a044c09a8023003e14640188215018201fc02783430b56033c1418ada809f006c28c80e50f4604cc2ec80d7253e1742018c089004e00b4089804f026a04dc00f8519000a026401580751fee165c0d880e304ea0c9c141851f03ae033c1a181330bb236146c08793045a037a016c089009e0014093801b005a140417e803102d204a40a484650a32008c01390430e4e2b6c09a8137081a01361de8a710a9d00c600d802d0112013c002812705fa192c09481490a02007c0138135026e008c28c85a903ae00c42ec84910436153a018c089004e04d409b801f003600b40278005024e0bf432585a903ae04f4094802304fa033c20683bd0a9d00b6044804f000a049c094851900c6013401685d50bae00c40a4827d24590136044804f000a049c0318027026a007c09480d3218a05243468479009a00c407d922b064e1dac13e86d901821254033404d803e1a342af81290292022401381350046146407391ed091e05140da85ab019e00ac56d8e95263615fc059402d8112013c002812700c6009c09a81370046007c0948263029201b48018a6b0ba2013401680d703e20c9c07885f11002246c4818921122e23b40b886f4805b006c09e802d01ae08e47eb80f100a64cac6be406d803e146424780c680c702240138135004604a428c83170632057c17a815d0be2052406085d7019e1254015859701b5013e0448027026a04dc00f801b0a32001408881190542278418c82f105d602742af81d70bae038c03740278252052406580890192006c0948005087210b402780f9004d013e044801b02520014566802789560492011c01b0046032484c80ca804704a40a4801b05a6)) (q (ReplayFast.packedGroup 6 0x394c116807080db08f400f8e63002a01bc729822d0492378c073844325b242941b08733206600ba00fce53002a026c038822500da397c0cd9247003d01b60378e53002a026c03882250bce481421080a11bc6112c03640a1a4f20264064825b04b20b4c2d8813d016a06a4014409b80de394c00a823d0492378c07384430132397c506910308421c440678f77044a34fa04cc0e70886038c04c836107263e449a2842109be4afa04cc0e708ca4b8c017802b042e06ac999406d80da1cd4926408b9cb2394c002806f0116398c00a8fe7006600c46f191190cc6000c1128f61202a2fa421092051cbd022e0028015097601ba034ce651ca2394c125805d1cb201bc72680990116398c211822d078a01a204cce59002a39947288e53049601bc02e8e5b00e20894049d247011d01c603890d2811f112496390f90e6a0d847b08beb005d02260158089005d022e047804e80d300140378e591c9a005472f8e51033601a41b0805d1fce00cc2518de3010f00ac01780870113085413f81ae810f00147f3807f810e038a034cf5f24a645d202ec06f1ca6022c6738e591ca239340cc805d1cc6108c1168ac7009a1d4472d84871bc5017672c8e4d1ca2339c729808b001e01a472f81b100ba02248a3405d99ce39640348e5f06e216040cc806f0b661024616823d0492090c11f8de32472396c1cd805d084201fc221840b164e12cc2e38e6080bb0dc40cc882f052a01747c8907d0e0e11140f9875f045214ba034cce70332003c0348a85044a481421080931cb6063c85b80808127160402740698bce1604037823d049217646f1844308da396c1b480691f2208942109204811739647328e510116339a047c5831ccd022e0458e4c811b1124238408b801e0664729824b2322022636892b31f4102061b481a480ff0f7c870818480f310cc98e40778b0a0cd403ac0050a3901c60df90f480df001472e86cd1ccd01b67b28f6106a64a140c74069a1be430c27c406788ce116c218837700cb0d140a440638b0a132c35e405d852a42dc8e7405782b20d6a029c469099640da027c005266101360068c0a806311b48f5839901260392016c0050d9a161c31485e725c60b6c93c853f0af60cbc16082830bae190409e4027a5da2e0c2ee902480434b6422180210b8a174c24c894480470e3c2cf40218c7e171424b85d2803f063c1b389ea803b136c02e8142803717b41ca8538800b008c010807f000a007c016801d0aba156417d802103d2008a002c01f005a00742ae855905f60014010804f0046022400d8519080e0d841c9838b0702014c0e4812b01324a2c0ea806b046a044c026805713664904031841d0842019410e80270fc61f947748ef71cf6148c83e40278112007c002802d003a15742ac82fb00a604ac04c928b00d6044c01380730062008400b802307ba02840a7868712ea26743958a5880cb006c0168053003e00742ae85490a320224002855905f604ac04c928b00d6044c0118021080e0e0402781d5046a015c4d99241083a4264039802711f6053c3e54063803e00b400e855d00a6156417d8057025601cc0138919029e1f3202bc021009e008c3d18704809b007c016801d0aba156417d80530a9201c40958073004e24c40a787ce803b00b40108023003e001400e81eb0162026417c875a803b0134013801d0f92008c1ee8021002e00b447283ad00cd014e016854c809b00b40378020805b023c01040278042008c047807f004e012400e928b11a9009e024801d009e007c00283a3004e01d42a4928b05a2026c2ae8ef903ae0c640db8169119a09d431882491b61009e1d1854c8043008c013856f0041009e010802307ba007c044801b000a15742ac929f0b66009c0d88ff70412147c03981ad046a2da429c8403268e219c016804900d6044c018804d0ac6053c3b787bb1f0a1f92026c06900460f7400f881312ea268c214899c8063258c0a787d4805b008c5b4928a804f007c01085590aba0bec011802707fe1fa41b14027803e00842ac855d05f6013c0118027152a0fa4095804d00621fd40168a16809b007c2ae80230ab20bec09580648063007c01085590aba0bec013812b004600b40184027804e007c002802300420a642ae855905f6014c07e83fb009a006c02b8edd034239d202bc01b033206747544053804e008c01883fb106e008c0108299003e15742ac82fb000a013629d8235027a2a5c2b54031803e00842ac804f003614f438d8d47003e0d6c02780230a1e006c31d803101da28f4409891901b22642018c01f06b6013c011850f003618ec29280ed147a201c48280d9128d009e011802100e6007c2ae83dd11461f0c1028027014a1a3c3ba8566804f1f0c451802301fa0fec3c2928a8043008c00f8089000a008401380310a7a100c1fd804d03d602640af875a809b008c0108027006214f4201801d00ed00c601380210a3e008c15c803108060232018c01d11ca013c00f808901ee006c002806d0f92026c0b4864b10ae09d491188ea804f00842bc802280430074011801f0362009c200840507fa0d6c1a380310f92220c46880210ce63cea018c023080a007c044800503d60c440af8098804f06c400e804f0046007c044801b000a00c442483a70f86225445181eb004e2a04039809902be222c45680cd13fe0b740db88811112) (q (ReplayFast.packedGroup 6 0x475a059cf691eda1c3c059406d9f3a01b20acc58b06d20034001907b0e1e110c8c5808081db114c53940a38b16453a043c44301c9011e1b08b06805b163c0238dc5008e00b40068cbf008e00b404380a100220cc46a7809b08c211246e640a1802a36e2043c047005a005407b8dbf02b236e202dc5e7042642f42eb404780b600b40068d310142016c01680151e1603dc0438297069a3fcc11e8249008e38b2050c05b1de9021e0ac8f1a80ff0054785405b805a028c050834d001a03dc02d923b052e3fcc11e824900fe011c043407f826238d2023c3310012039c0238ad7026211ba02dc02d0146028402d807e810f04c469c407f82623bf202dc02d0146028400680f70892134468c833100223594708801d00123bec03f8fe10722016a03fcef700fe066c1b080868143057400a834d01ee03b414b8ff3047a092470e80e301423c3c9248bf10abe0fdc1ea415d802a3ba20abc73b0dd61cd47b0919102fe45c20a6cd651ade35cc5018d52814700b400a814d02ae04c4051415781ee3ba40768399200e38720a6c0151e0e04c40ab40a3805a053400a80f703be03b40ab800d0022005405186c70d9e1b9c0ac80a502590566198837d001247a402341579e4648ec777414d801a004400a80ed027f04fc8a2870b077232b209fcd6b265e34b2076c4cd1dd1028e6b78f1d1e1a34cc1be91e8805b028c6e2802d014604fc90d8ef525fe3cdc3318f3302a215b496480de8167064c05940a3805a028c0768dc7007e066c0a1cfa1238627ba076cdb501da373401f8587016a36e407b80031f421cec3bf86e9139a372c16d8629028503b62248c1f183600fc07690ad20f6411c250849f07c2120c7df41458892000c82387190e76108400c8dcb084601b46dc40a3805a028c0a2814c82ab01bc0aa85c50bd24c7a0aac465263d054e77b8ef90336037a0a2d1c10dd21b74368803b0cc6054c0aa814501bd05560798f3a82a7420477b414da3821ba4368814d03be04ec3638ef6829b03dc16d801905160532051c0a3005905461b091a120f60efc22192870a6217120a7cefd00da044677e8efb02223ba20a6d29d0e76108496391c10dd23bf40818223081e38d411e844301cd051607e829702f60882051d29d0e32470437486dd0da200ec07b81df00fa445c0c9823d028a028c0a5856d256a171c94385152449052e77c89d31e85028e09d8ef901463bf20a2c2db0516071c0e4817b25be08842b68ef882870a2c8719278826718a47a140a38892028c1a9402d805a04ca09fc0f31e6104ce78d83330253164c77a89d31e6900b60168dbf066600fc2c984611b6a04cc6e58dcd1b72108c53684ad0dd100b6016812900763e8436881df0d8e3bdc4e9812f87423cf2094c0f31e3900b601d8fa10dd200b4097833308c2164c01d86671f16197c7b98fa10dd204a409dd14b026f274c7a441299dd2403477d402d80763e840168331025100b601d865f1ee63e843748f071dde04dc1b080f72296274c791802d1e4104de7af81a503963c82092cd65195a06642308124826704c46e68db5014a372c11683c918d2064c5588cbe8263161c05a412f8662164c2308f890ada3be47a28a6d1e8504b668c8d3714da34e2094c6e901ee11847918eef14da3dec790828b05b5049e95a84d925d904968c88d74823b004408dc039039e47940ef86d10dba06440e3821d1ed1009689491cf004a0efc0ec922882330e548ed411794ae14ba07ec29701f9045600886630cfe06641b490b5051a0aea089c73b0e3201b603692c68223108c963410f8886108450641078006198c3b384bc82030a5c08581cf01fb088c0c481c6815f092c05740fb94aa061a07cc22d18a503d61168f6881e7066c03e40f184964caa077c435003103b6224873681d315b42a540678b32019a029c58b00a503861df8361004d015e0a4837f00ad037e7b08f650c7e063c0c6823d03b2171c6bf855e800b00147cb40db800a28c202fc00500bd036600286d681af001497540d5800a3d9a069c00523010346002917e819b001486540c9800a404a063c00520c103160028ff0818700147f340c1800a433a05fc0190daa477c10940bb867643fa05cd34301cd022636291ba8097012c35f407f811201fa05bd2b5227a4bb2033c0670c5502d60028faa81670724058d2b50d2644ea004c005001102be0c8818f03b2064c97482610c6e17742df406388d2018a02bc05706b902b600c86290842296c2a440ab8812006416d842105162b22053c1d922b5029621f801881470d8495a40a1a34a038a04dc3b921f5023e22490de80d34ad45048260803f0014034801f06623f14733401d800a0cc4004843f0696032c06782cb00390136116804c81170dec1ba406f800a0cc4574406980d2399400f8e5100de3934729808b1bc6023c72f83d717d2398c368854503661c5c72d836122d1023e037839122b21084938822d0366398a045ce651ca2394c0378069003e022c72f80711cb6441404986e322f1022e7328e511ca601bc034801f22b21c2c210808f1cb5021e918916880e30df4043405b80b600aa036d10722d101a66738e4d1ca20664732801f1ca6464436786e722e208941168e63087e033a02ec44d04a646345fd86d10d9e3e343c383eb2329007e728805d00d23964726808b1cb6007c731801500da) (ReplayFast.packedGroup 6 0xcc40268129003d02ce2c780b281e302a432d91da8167007c0268f0b007e3bd44e980ab9e6a3ccc050c56d00e1026e00180b280e300643148421074a1522026c0a1001a004400a804d003e00ac03880ab06620a5c0788cad08c2026c2248d3881e30cc48ac80d508422b2405fc4611ae902ae00a801100e2000414b8f0f01563c447ba86e30dca15b47b087830db602bc78980df17e205f462640ab815602fa050c0a10662013400f80a508c24bfc09b40a1809a007c0508103007e0a5c97f89d31f42198c36e86e90442089407980f10276037c0bd80fc81e303c405fc0bf1e25040685a81bb17e502fe31f80be81f700fc08040f18c5249e40788e3481e7052c09992791e8902666ba80991aa50286026801f00564a9c05080f301f60ccc2c989d31c66449497f8f4881f700fc69690b50ada274c0e492df1e4103ce78f83330b26052a050c01f009a4a9c01580f31e0e45b405040f3803e01349538297005602848b68e230ada03c479084231eea28fc374861d0e1a21d42a440f18ada102416d80ad25be0b0c2218fbb01cd035e11680fa81433c7c1c380d91ae20ccc718859306ea3d0c0788f44809b00ac026809f802a004402a404d803e00ac04f804d066200fc001873b0e320294230814e809b00fc00187190cc63ba477c804d1a320664047805d81be3bf2026cef91dd200fc7d086c500061c3c33180491aca02a402e804d1dfa037c0c9802880bb3ba4001870f0e76198c77d81111ebe4b2c06f40498092073c8688193256a15b41b0805d1ebe3bea04fc02b013e00b60158ee91dde0ccc77c859306be067c0168efa813f3bbc1bd819f1df101c60388f07018235aa038d11300d303646b440559dd203046b2404d8892072c823402d88860d847b7402b805a007c026802b00aa03340504055805601340088d4e80570134016801f005601540668011263235b202ac02b0662013402a802d003e077c03480cd08c20452034c02b00d20134016801f019a01c2042c131025901c6006801100db35ac656854500e20532015c04d002a00b400f810f00d2013400680150002015401680d703be31846328d271e1a3c3c082819b0d8e3c4c36886c90e2e1d5c03683bf010a0d4404f8361005501b631f8587250e020c2b0852a80d30134006801100aa00b4079806900da046c9a0932f1a61046e9a08d6c80db0cc400681df08c20454036932f1a7101b60ab806d25dd04560088c17182604146ba4069809a0054016801f00d2043e08780d31e15043e00880151ad101a602a840901e601340088015005a007c0ef8c6118ca35a4787856d020a3c4c31f8bf1250e017c89983bf1e22467c3718f7505164d2498d8068820b055c1258449064a4b1c20986a507820f0c24184b681e701340068011027e035e0268011002a00b400f8f07018e35a2045c24b220a4acc331404d809a03cc06b8055020a0cc404584611b99022e12592b30289013602680d701e604c46e6404d81ae03cc02680551b8e066c1e480a51b95013606b80f300aa043c6df870b1b9a32fc045806f1b1201346e5410f81e6035c02a810f0e160dec65f8199079206cc6e5410f9b7e03ce06b8055005a03cc00f40f5849629bc97740f3807a0cc408d8fa10da24bbc09880c51ae903ae33492ee81af00b400f805501ae36e40798dbf01ea371c0cd8367021e03ac6e2410f955237346e480df0d82198c0df91ba81eb03d4082c58f1b8903d660f8c1b01ea353c065c13501964d24210822500b21b14374807a81eb00e47358115044a08b465f80931b963734314927881e703cc0638d4e81e70ccc01c81cf0b2603d46e540eba312043c8d140d780aa035c0ef803d1f421b4497786c71e263c342c3804f1e0e27bc787819302a24ad206bc03d1f421ba436e86d10d8a077c601819100f605ec10e81c680f73e647c94069a0e2010c25382f9152a04f49a48ae704fa08dc220848f01cd01663868f8d18760694207841109c212e423e83e700b10156016801f00aa057400880cd1ac9015602a8db501e63bda02fc62904261b54971831b0a91017600c86291fde152202ac58f1b6a0154016801f1dea00f477c856d00ba017c708405d80ba42c412983bf250e3bf202fc1df069a15b403d823d222e1b44386806906623ba402f8bf104b6400409580b080bf08f488b86cf0f0e1b4438b81df1dfa112402f82f302bd01a6230859301ae4004034407b8ada01ec093851701d618fc4e285db250e129c2218175077e4ad40c9868481d73bf4224815f020a0be48f3926301d504162b6812b03ce4b7c082415fa2f6498c4704127869a11842c980d7020a079c17c80e2820b082419383590ec24ad206bd17b2142035a03dc56d053a0a6c03d8075016a3ba4093913b0a960414303862f1dfa2e0c2ed83f30ae9049e095812724b645ea082c56d25be152c77d860708f64ba41b0928080f715b4307860b25d204ac2a5405f847a11248cd91690b8617041df83610c6e17742ac855f0a7e44cc4f8405d889601ea02acdb51dea00b47778ef9066611842c98efd1df60154708869704a6113402e878b0b82064c0cc85dd020a346202aceef0666164c77d84611dfa316c62b8a77229a00f40ef856d1f12052477484b50c5e108c2a4854b0746017c0e48341204235943838709045e08c47b086810322063402a8251032a)))) (q (q (ReplayFast.packedGroup 6 0xce01d808500663a84742858b0952468c4fe84211d3e00f4044921f24de1c3c145833f0c320d8426a80648113034c0414033811200ca046c0c7010502260448a10806700ec99a80891daa00cc0698d751cd608b41d08f488067462422184a9049a162c199800900663e8493787890516048a01dc03b0117163c750403b803e022499a808b00763e84374920b2212110c379858f0b0a3d2a045c03b0cce1a9c126810d13a612748418f488113005402e8f14810b163c7a340839ec635a40088e8480ff36ac0028d9a80f737c40028e0080f339bc00a8eb880db36e400a8d9a80d315b47c4406586ba0d6c22d83ca805710cc015927f00c9017605180c280af18fc041404b800201ea021c1ff0a8500be22d8056805b11a41ae846908324a32015c139085d00761dc91e906960d842108302800b00b40088015000a00ac03680d100560014016801500220034036858b066a00bc06a8d69003a01e2017c05d1a4d00b60178005008600ac79880d1000a010c0178f31005a007c4e980ef1e7900be017833500560324015802f066a03540cd8d59028500be00280691e3600bc716819b005601fc78583670096056c4f680e3088608f483f404b800a00ac0348f1b00fe3c2c63e8c81003e4a6c025809080ff0cdc025806c80d300ac002802f005a03646b6819b18de1b047998f610f0601a41e8824b014e062a039c297003d01a67168f371e66037c8928f1a805f0424016c02b013e00b40348335005e00aa016c04b005901b60798f0a80d3001477a402f81aa3592016c0431ded0016002802b008600bc198801100fe00b403480d50192007c2308d75220a1b8c8a54005800a066c03d8142800b00bc0168331008600ac002807f006601147d0801f0d8a1b7437480fa80d300bc021802b00d20044006833101aa01b2034c02f00560304017806901120cc403d807318de024c3618d2d07421b9c04240898662010c01580d5002e012c0364069805e010c0158f1d018202846b7402f805e00b4021802b0156003400880151e1a35a4693819b1e1e01a470e824917d21b443678f8d011901a61a691db06c22aa47898515072e29245ee4055a2c22ab2017c02d021200bc016802b00aa066c03d808900d2022c3318f1301be3c3a044c07b033627bc7d081bb011101ee0df81c30d7d01ce7d086d102490156017802d008600ac7868d6f190e320c717809900aa02f401f80ca80ab010c78e806b1a6600ac7d086630d8a1ba47b2807b1e7602b41168f3f1e7a037c0c98154809b0114061402f809600b40218f0d005e1644717402f808600b40e78039216a34cc79d802b009a3c747d086c50dba1ba401780fb003d01360158043033e44941b08f3f0b3604ba016c055002201cc016802b015e013419880a501aa35cc07680be809b00ac19880d5001a00446b58cad06fa067c02640af80220cc4021802b00ff03546b7405580e6010c01583371dee012c02a4073805a010c01580731dd2315c62d8ef7002a012c6b2807f0482112c1b390291a3202cc1d18048813303646b7402d805a010c0158ef70182359404bc011009700e42fd402d805a0d34021802b1c223bdc774819b002a0d9c0578d65008202cc02581b10131012e0ad8041002a035405490c9012e0efc0ec804a8167010c77b819b003e00fc331810702a63bf2057cee9039e2c7c83e81cb1df502b68b4836123b502ae00a801100d301a4783402d805a04c4016804300563bf47778ef70182066c6b2810b0d823be41af83d1033e0e8422183610a523bea050c0931a663cec1be819e81330e6c4478008806300c4061408f86661182026cf1f01b235c2021c04d00560344021408d93621c5202ec0c11959010e015804d0086011e02280048087010c00a800d1a4e00ac0268043002200546b4811906520122021c02b009a011c02e804300d701ac08040439a4e0114698808d0b22335c0ad808f00720f4c6568225045a04d40218c8d1a6e048414584210c1a2b2493c8d38811f3e8436286e91a6a028488d807a811b34b499e8d3506be067c2c9844306c23dbc69b405d9dd2011c77a8d19033202641b4808f1df63d7c0468ef900ba1c1a047c3690c520064210882f034a089438392791eca023c77e40999a3200ac77780d91aca024e01c843c80d7070c0df91388093011409a905a805f3e84368815b005e45ac0714047809a00ac0228009015a011c77480491f6604d408c80a9065201aa024c03900063e84331878b0da23c3c057856d1e264a1c5f883bf03b2467a023c0ad005601340228049008e024c0598d6c812700e4735822d0155011e026804701260f4c11680e507a608942c892b3047a092c04c40e581ee039204cd3490131024e07b8fa10d8a1ba403d8225045a024c072cd73191e324c06540478b22013401580391cd63e8411286c50216064c0178093230900be0ad802f008e0392049c0a10c5249e40498f448093011477a804901663592024c03900063e8438786c500923be2056c02b009a01140618f071e3602b46b580b3826a02a40358fe50746072407840ad808a030c77781cf1e3e011406185911c4615b40ad80e501c6110c11e80ad21aa3c8203fcd6501b23bba026c0b3009a00ac03f858b0a2200ac05980150022013403f833501aa35a203fc01100fe03ce19880d51ad902ce05993410166) (ReplayFast.packedGroup 6 0x2d475c84430b8e08f431f8eaf0b8a17740138ecd04263b447378015045a43540de8088804f161c75785c7005e17142ee823d016a39bc75c8ec106ce147c0d287070e1e1d7c375852f043e44240c9822501363b42011cecb1da6008c22480ae80473b4c7658023014a0e8400c86291d723b04210830306c20d9c766856d01d24ad497692bd0392064c2f984d320e639bc01384c52375008e7698ecb1da2023403f8ecd01663ae41328087081e108401140879da61cd43c190bb047a021c07340b39da20c24057c02f1d8101fe0468ed11da63b2c01780af1d823ae485284230e6a1e0c03f92ed016e177484a84e2811b3b447698ecb1c0202cc01780af1d823ae46338c2b08460232059cecb1c023b447698ecd0bbe00bc75782631d8211dc1268309178e3ae41a485f880bb162c02e841a815f45641c892ed092e02da051d1052171027e0028e98808f011c792409b857e4c7a04cc0191da102460088e84811f11249638303011b472439a8361077e1e0c013408b80061c642b692e325c20d840c98351259a27ba037c0670072012c6b740258cc63d84012406d9eca01bc03690de804b198c33f836d033a0092043d25f0ff23faa03fc361060501e6875801880e7011414d82cf012501be7b28f6103da2bfa031c0111e2900a60e086a4803b0d9c31f801d047a171c2eb84430bba48bc881401d831e41fc36484430eae045a009c0390026000a008c01d0b1e004400e80051cf5004600e800500420cc401480c9003e00bc002802101b2004497f8098805300a400e8047800a3a2a014c01d000a39ec0148047003a001400f80631d2e3a7c0c0811280c704c400e4029803a0014010401d9d4200a400e84330a22162406782251dfe3d341b78d3a8053007421980239fd600a4011401d9e7201bc00e80c100fd0076750801d011a018a00ecf471d42018c03791e917fe0ee40668361084210dc898856f003e01e41a68c45003a0e7c77f8dcf1e9a38dc14b80731fe501e603c8f2480c73bfc0318dce80df01bc01480ae80ff3a847a080971aed01e6034843b076d01ce11e80290aee02e2037c3b1136901a68aa829f013d0046008807280b7010482d4057802a026a01ad1e7025645ea010c035004201fa01acda3004339bc0108e8b006a0e84750403580423a2c75080351d0a00f473d802f19ea003c075808f1d3d00d674d8ea100ae357401a81311cf600bc74f807301d5015e7508e9d1cf600bc09891e919ea3a7c03483610cae3a62014c3b508760d2a010c08b1d2e39bc73d8ea10042160c0148e9f04964bbc7f986d10d9e0a2c7c68787012100a6750802103be160c74d863f00523a642f3805b0bae0efc02b40299d363a84010806f1d0a18fc2c183670c5201e436a8615188a43e4281808700f500860458e971cde39ec75080a303be00f474e8e850846008474f92c70d964bba010ce9b0c7e3a742118461004215b49748b8322660efc8e4919f0886198c2e285c7001e17bc800850d005233d2010ce9b0c7e161c74e84231d320d9c01040a381163a5c7378e7b1d423a6c74e81311d3e112497780f50cde028c74c40af881a0e340a440a38e321e2c05140ad80f20cfa055c629155902a60018112814f1984040405f8ada017a051c449233603848b440a18cc23d7a04fc3cb264d02660988e9e80e701cc67a409382b6047a004c33500110046008800d195902462248ffa811b0ee481f4085815200a203cc4210846006474e407380163572036c23d08d5019e01c8d5c80bb10ac2ce40318ada0a3c89d402f84ca00bc77f802f0062007c1998009008a36d40628d651dd2004c0158ef50b26417c77d402f84ca00ba029c0f91da100be0338e850062007c029802f011a0174199921f0e761c3c7508593201a3a72033c031003e014c19980c500ce001419980c91b9d019e0028063823a35da017c02b005e3a5a02ec04d1b35014e0298031003e3ae403c8e6f066603146b081cf00e628dc5ae405380563b2a018c2650062013e75780631cf500c603380910062013c0298ea11d36017404786e91d3e3e3451b923b214a46b4036404f810a013a018c05300ce024406e80f7000a38dc04980311e99024e0028f472476452c6e786e122da03647bb8f4118de35da048c0331e29019e75c80671cdd02268738220810b3a842c18e9c80cf014c0338075866601ce03a8ed50b063b42033c015146e1ba4497405d81ee00ac264914b00623a7a029c02b1d2e00ac765802f800a3ce2015c05d005600bc234835f1e8d00be99a802e80670014742402f806600ac02983d100ce00ac017835e80cf45ec94f8b8280a700cc7a3858b005600bc379403380a6017471b802b01a201747a680730056019c019407380ba3b52033c35f08860f4403982491416436c7c0403380663be2032c03f003d00ce71880331d9e00ec7aa8f5314063ab201dc0051d3500ce0778f46805f1294017402d8b1e3b52015c03b0056019499a8f4c805700b40158032805b007c2d9803300ca3bfc1538297005a019c0b18e371e960de488981470bf23d042ef8ae480cb4d040194063800a3bfa019c03300a7163c77f4033806600ee2c78dce806700cc01d8df100a63a8201dc03300ca00ec76a8e3700c611a411693351e9a407c1b78f41148634ea032c05300f5018e71b80631e9500ee70e80531e29)) (q (ReplayFast.packedGroup 5 0xe40108045018600e401080271d4201cc01a800701a23a2c74b8015040e075c0668e85001e01b41b487070159005601c8ea10042001c00b80271d1601140ad809d21e600541df821100c203340498e8502f2003c1b48a5f00361c4a01cc035000e066401381c921ae1b047b0818d001a1b140e18fa0802b011400a821121e500d6737804f004e072407b8029005a00be7678c4f18963b540038019014a108475c80590d8a4364766802f07423b02017c0a51d7200642108007001a0da47c88a6108864c04769402d800e00347688009045a07147b44029805a3b52013c0271daa00a4016c58f1d9500a602780271cde3b5407b802913aa35840e7802d014a014a016cd61039e001c6278ecf18963ae403f80590d8a042c86c81931d9a4ad489d83fb006100a600380271cde00347678ed5192a0e8c1dc80c71d723b041b4807f0576298490e81c5037e3b4c24e80ab0011009e0038027000a00840268e8b00223a14007836900da1c1c331833d13ae019a013c00700d63a82011c07d1b9d00760358006803709f4071401583de491487940138022020a004ceaf01ae3b42003c023002a00140048cf50b1e3a5c003842100323a748ac84231d09001e0028e9b0b1e3a5c0178e8b004215b40478e9f0c7e1184943801b17e2414400383bf03b2025407f919f0c5e1cd402a40098046005400280091d1600bc67a4009804600540028e7b004600540028cf50122001404f8021003a3a7c004810925fe01ec00f802701a2004c74b402781aa476c93089ec8013092c1b380211ec601040048e9701461124014401d800a3a6c04f80210b0e00740c98027010a3d8a013c005013e161c74d80db1d2e00740c98021010a004e04f8367000a3574037801301421c3c03c8e9c802b009c0118063002a01dc7a540159d4200540158f250072000c01680351e8100e601e806501a2373a01ac76703360d9c8ba80db1e9900b67a38057045a3bfa013c0231e8e34ec7508f3900223c5400a80271aee00e40e7802f1e4a004c04b8fa10e321c3c7a086c521a2064c95a836122d23d7c7a6808b1e95009e013802f1e49009e75080111e2a00547a3802700063e84331870f0d8a1b440168f4103361b1c0dd91ba805b00542b6802d1b9e077c03e919f03260efc01a80b0805b0464194805b017605041c98148804f3a8401e80650096373c0248f4102320ca2011cecf1daa341c01680270045017e31f805e804f341c7658ed50b0e02d475c807f004e021c76a8587016a3ae403f8027081e00bc39a84731d81021e7658587016a3ae403f863f1a0e3b340178b8325b63b0203fc42108460262013ced50b0e) (q (ReplayFast.packedGroup 4 0x6c01080051aee3d040038199002a005c005804300ca00941b890ef00a230c2013c0130392006c0058007002e15b489d803106e60fec8bd91e7256a4bb4104906724f90086009801b1ac2073c73740138026007c0108ed50016001c75c8ecd06e2068486c907d0d82108403f875f00323b2c76891fb22ea3b4a010c0150026007c00380652169007e00d801500ca002c00380171d4239bc00f809f008600840ce804f25fe3a7c331912501be3a2a009c56d004e3a842c78e6f1d42005400d8065000e004c0128e9700e23a74050891506d23a2a013c025002a007c003800d00ca013c85a8ed50b1e0a5c7658009004e0e84011401b800e0094007801a804b002c78a80331d71006e00a801f000e00fc00d8023004a39bc76a802702b23b2a013c00700fe029a012c0070036008c1b48015003e00fc00e8ea100423a6c06a8041066a3a5c050907b004a3a74224809f00be3a7a011c0471d81006e01580d90042006c7658dab20be01d200dc007000a0664011400b80360ed41d88027007200447658015003e0044013803500360ee419880071ac23b0400580370152118476940398292117c02e40358022006c1da80691d9d006e1a5801b004f004476a401b802a007c1988593002210840038e6f1da23abc0068a3f052e187494a80d6802b) (ReplayFast.packedGroup 2 0x200140038eaf1daa39bc006800900060e8400c870f0046108421f80811d7100260028007005a3b440de8c50800300140008e6f007e07140df8029005e0022002c01d000a001c6f880111d0a003c0848e7a800b00147a3803b1d9d00160098027003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36210 : (runProg 6 (evenMask 217) (s36210,get4 s36210 0) p36210).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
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
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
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
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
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
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 58] [63] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6419 := (m.poolC false [18, 36] [63] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6503 := (m.poolC false [24, 36] [63] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h53 h57 h66 h67 h73 h74 h76 h82 h83 h85 h89 h101 h111 h114 h115 h118
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u33 := (R u53 (R u49 Z2500 49) 53)
  have u17 := (R u53 (R u49 Z2501 49) 53)
  have u117 := (R u53 Z2681 53)
  have u54 := (R u53 (R u49 (R u21 Z2688 21) 49) 53)
  have u55 := (R u53 (R u49 (R u21 Z2694 21) 49) 53)
  have u61 := (R u53 (R u49 (R u21 Z2699 21) 49) 53)
  have u37 := (R u53 (R u49 (R u21 Z2700 21) 49) 53)
  have good : Claims4 f s36210 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4074 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u32 Z1218 32),(R Z4915 u76 76),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2073 112),(R Z5978 u83 83),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3104,(R (R (R Z7324 u37 37) u83 83) u101 101),Z3104,Z3104⟩⟩,⟨⟨Z320,Z4254,Z320,Z320⟩,⟨(R u96 Z1446 96),Z5133,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2249 48),(R (R Z6603 u37 37) u101 101),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3375,(R (R Z7519 u82 82) u89 89),Z3375,Z3375⟩⟩,⟨⟨Z628,Z4466,Z628,Z628⟩,⟨(R u32 Z1627 32),Z5306,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2466 48),(R (R Z6807 u83 83) u89 89),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3619,(R Z7716 u89 89),Z3619,Z3619⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4650,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1851,Z5530,Z1851,Z1851⟩,⟨(R u113 Z2921 113),(R Z7054 u82 82),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3850⟩⟩,⟨⟨⟨Z160,Z4126,Z160,Z160⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z4954 u76 76),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2136,(R Z6153 u55 55),Z2136,Z2136⟩,⟨(R (R Z3180 u54 54) u61 61),Z7360,(R (R Z3180 u54 54) u61 61),(R (R Z3180 u54 54) u61 61)⟩⟩,⟨⟨Z375,Z4294,Z375,Z375⟩,⟨(R (R Z1514 u85 85) u89 89),Z5167,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2308,Z6665,Z2308,Z2308⟩,⟨Z3437,(R (R (R (R Z7545 u37 37) u61 61) u82 82) u101 101),Z3437,Z3437⟩⟩,⟨⟨(R Z666 u73 73),Z4510,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1649 96),Z5374,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2645,(R Z6836 u89 89),Z2645,Z2645⟩,⟨Z3660,(R (R Z7773 u37 37) u101 101),Z3660,Z3660⟩⟩,⟨⟨Z1005,Z4702,Z1005,Z1005⟩,⟨Z1870,Z5637,Z1870,Z1870⟩,⟨Z2979,(R Z7093 u82 82),Z2979,Z2979⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4166,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1368,(R Z5006 u76 76),Z1368,Z1368⟩,⟨Z2183,(R Z6377 u82 82),Z2183,Z2183⟩,⟨Z3250,(R Z7392 u55 55),Z3250,Z3250⟩⟩,⟨⟨Z403,Z4354,Z403,Z403⟩,⟨(R u96 Z1546 96),Z5224,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2360 48),Z6741,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3489,(R (R (R Z7597 u37 37) u83 83) u101 101),Z3489,Z3489⟩⟩,⟨⟨(R u74 Z715 74),Z4560,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5411,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u118 Z2774 118),(R Z6870 u55 55),(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3710,(R (R (R Z7807 u37 37) u61 61) u101 101),Z3710,Z3710⟩⟩,⟨⟨(R u53 (R u21 Z1057 21) 53),(R Z4742 u76 76),(R u53 (R u21 Z1057 21) 53),(R u53 (R u21 Z1057 21) 53)⟩,⟨Z1984,Z5691,Z1984,Z1984⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7141 u55 55),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z3982⟩⟩,⟨⟨⟨Z287,Z4214,Z287,Z287⟩,⟨(R Z1409 u89 89),Z5068,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2223,(R (R Z6537 u37 37) u101 101),Z2223,Z2223⟩,⟨Z3318,(R (R (R Z7464 u37 37) u55 55) u101 101),Z3318,Z3318⟩⟩,⟨⟨Z557,Z4400,Z557,Z557⟩,⟨(R u32 Z1578 32),Z5263,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2402 48),(R Z6778 u61 61),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3553,(R (R (R Z7629 u55 55) u61 61) u83 83),Z3553,Z3553⟩⟩,⟨⟨Z767,Z4602,Z767,Z767⟩,⟨Z1818,Z5466,Z1818,Z1818⟩,⟨Z2840,(R (R (R Z6963 u37 37) u83 83) u101 101),Z2840,Z2840⟩,Z3793⟩,⟨⟨(R Z1173 u55 55),Z4807,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u48 Z2035 48),Z5737,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3075,(R Z7296 u89 89),Z3075,Z3075⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R Z4086 u76 76),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,⟨(R u96 Z1232 96),(R Z4923 u76 76),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2083,(R Z6014 u55 55),Z2083,Z2083⟩,⟨Z3137,(R Z7329 u83 83),Z3137,Z3137⟩⟩,⟨⟨Z329,Z4266,Z329,Z329⟩,⟨(R Z1463 u76 76),Z5140,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u48 Z2259 48),(R (R Z6608 u37 37) u101 101),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3393,(R Z7525 u82 82),Z3393,Z3393⟩⟩,⟨⟨Z638,Z4478,Z638,Z638⟩,⟨(R u32 Z1633 32),Z5331,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2477 112),(R Z6811 u83 83),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3635,Z7739,Z3635,Z3635⟩⟩,⟨⟨Z941,Z4666,Z941,Z941⟩,⟨Z1856,Z5587,Z1856,Z1856⟩,⟨(R u113 Z2933 113),(R (R Z7060 u37 37) u101 101),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3856⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u76 76),Z4138,(R (R (R Z188 u66 66) u67 67) u76 76),(R (R (R Z188 u66 66) u67 67) u76 76)⟩,⟨Z1312,(R Z4972 u76 76),Z1312,Z1312⟩,⟨(R Z2162 u10 10),Z6287,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u118 Z3189 118),Z7368,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨Z380,Z4306,Z380,Z380⟩,⟨(R (R Z1518 u85 85) u89 89),Z5178,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2340,(R Z6720 u89 89),Z2340,Z2340⟩,⟨Z3451,(R (R Z7556 u61 61) u82 82),Z3451,Z3451⟩⟩,⟨⟨Z671,Z4526,Z671,Z671⟩,⟨(R u96 Z1653 96),Z5379,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R Z2649 u50 50) u51 51),Z6842,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3677,(R Z7783 u55 55),Z3677,Z3677⟩⟩,⟨⟨Z1034,Z4722,Z1034,Z1034⟩,⟨(R (R Z1945 u37 37) u54 54),Z5653,(R (R Z1945 u37 37) u54 54),(R (R Z1945 u37 37) u54 54)⟩,⟨Z2991,(R Z7098 u83 83),Z2991,Z2991⟩,Z3878⟩⟩,⟨⟨⟨Z247,Z4174,Z247,Z247⟩,⟨Z1374,(R Z5015 u76 76),Z1374,Z1374⟩,⟨Z2203,(R (R Z6405 u83 83) u89 89),Z2203,Z2203⟩,⟨(R Z3260 u111 111),(R Z7397 u61 61),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R (R u74 (R (R Z506 u66 66) u73 73) 74) u76 76),Z4366,(R (R u74 (R (R Z506 u66 66) u73 73) 74) u76 76),(R (R u74 (R (R Z506 u66 66) u73 73) 74) u76 76)⟩,⟨(R u96 Z1556 96),Z5241,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2364 48),Z6746,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3498,(R (R Z7604 u61 61) u83 83),Z3498,Z3498⟩⟩,⟨⟨Z736,Z4568,Z736,Z736⟩,⟨(R (R Z1762 u66 66) u114 114),Z5434,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),(R Z6878 u55 55),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩,⟨Z3721,(R (R Z7815 u37 37) u101 101),Z3721,Z3721⟩⟩,⟨⟨Z1095,Z4760,Z1095,Z1095⟩,⟨(R Z2002 u55 55),Z5697,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z3029,(R (R (R Z7148 u37 37) u55 55) u101 101),Z3029,Z3029⟩,Z3994⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4222,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u32 Z1414 32),Z5072,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2230,Z6542,Z2230,Z2230⟩,⟨Z3325,(R (R Z7485 u55 55) u61 61),Z3325,Z3325⟩⟩,⟨⟨(R (R Z563 u67 67) u76 76),Z4414,(R (R Z563 u67 67) u76 76),(R (R Z563 u67 67) u76 76)⟩,⟨(R u32 Z1582 32),Z5267,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2406 48),Z6787,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3560,(R (R (R Z7689 u37 37) u89 89) u101 101),Z3560,Z3560⟩⟩,⟨⟨(R Z775 u111 111),Z4616,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1822,Z5473,Z1822,Z1822⟩,⟨(R Z2865 u55 55),(R (R Z6993 u37 37) u101 101),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3823⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z4861,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R u48 Z2044 48),Z5744,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3081,(R Z7306 u61 61),Z3081,Z3081⟩,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4102 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z1241 96),(R Z4932 u76 76),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6030,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3147,(R (R (R Z7345 u37 37) u89 89) u101 101),Z3147,Z3147⟩⟩,⟨⟨Z340,Z4278,Z340,Z340⟩,⟨(R u21 Z1477 21),Z5145,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u112 Z2273 112),(R (R Z6618 u37 37) u101 101),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3399,(R (R Z7535 u55 55) u82 82),Z3399,Z3399⟩⟩,⟨⟨Z647,Z4486,Z647,Z647⟩,⟨(R u32 Z1639 32),Z5347,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2483 112),(R Z6816 u83 83),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3642,(R (R Z7745 u37 37) u101 101),Z3642,Z3642⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4678,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1860,Z5598,Z1860,Z1860⟩,⟨Z2959,Z7066,Z2959,Z2959⟩,Z3860⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u76 76),Z4150,(R (R Z192 u67 67) u76 76),(R (R Z192 u67 67) u76 76)⟩,⟨Z1325,(R Z4982 u76 76),Z1325,Z1325⟩,⟨Z2170,(R (R Z6350 u82 82) u83 83),Z2170,Z2170⟩,⟨(R u118 Z3193 118),(R (R (R Z7373 u37 37) u55 55) u101 101),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z386,Z4322,Z386,Z386⟩,⟨(R u32 Z1522 32),Z5186,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R (R Z2345 u101 101) u111 111),Z6732,(R (R Z2345 u101 101) u111 111),(R (R Z2345 u101 101) u111 111)⟩,⟨Z3456,(R (R Z7582 u83 83) u89 89),Z3456,Z3456⟩⟩,⟨⟨Z695,Z4538,Z695,Z695⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5384,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2671,(R (R Z6856 u37 37) u101 101),Z2671,Z2671⟩,⟨Z3688,(R (R Z7797 u37 37) u101 101),Z3688,Z3688⟩⟩,⟨⟨(R (R Z1038 u82 82) u83 83),(R Z4733 u76 76),(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨(R u118 Z1962 118),Z5658,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R Z2997 u114 114),(R (R Z7103 u55 55) u83 83),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z3882⟩⟩,⟨⟨⟨Z263,Z4186,Z263,Z263⟩,⟨Z1378,Z5058,Z1378,Z1378⟩,⟨Z2208,(R Z6422 u83 83),Z2208,Z2208⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7415 u37 37) u83 83) u101 101),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4382,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u96 Z1560 96),Z5250,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2378 112),(R Z6768 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3505,(R (R (R Z7609 u37 37) u83 83) u101 101),Z3505,Z3505⟩⟩,⟨⟨Z745,Z4578,Z745,Z745⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5445,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨Z2821,(R Z6897 u55 55),Z2821,Z2821⟩,⟨Z3756,(R Z7838 u55 55),Z3756,Z3756⟩⟩,⟨⟨Z1112,Z4769,Z1112,Z1112⟩,⟨Z2022,Z5711,Z2022,Z2022⟩,⟨Z3037,Z7156,Z3037,Z3037⟩,Z4010⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4232,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1424 32),Z5094,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2237 u111 111),(R (R Z6569 u37 37) u101 101),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3331,(R (R (R Z7497 u55 55) u82 82) u83 83),Z3331,Z3331⟩⟩,⟨⟨(R Z588 u10 10),Z4430,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1602 96),Z5280,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2410 48),(R Z6796 u82 82),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3575,(R Z7699 u89 89),Z3575,Z3575⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4628,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1834,Z5480,Z1834,Z1834⟩,⟨(R u118 Z2870 118),(R (R (R Z7012 u37 37) u55 55) u101 101),(R u118 Z2870 118),(R u118 Z2870 118)⟩,Z3829⟩,⟨⟨Z1201,(R Z4904 u76 76),Z1201,Z1201⟩,⟨(R u48 Z2050 48),Z5879,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3088,(R (R (R Z7312 u37 37) u82 82) u101 101),Z3088,Z3088⟩,(R Z4054 u76 76)⟩⟩⟩,⟨⟨⟨⟨Z152,(R Z4116 u76 76),Z152,Z152⟩,⟨(R u96 Z1247 96),(R Z4944 u76 76),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2131 u73 73),Z6090,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R Z3156 u117 117),(R Z7351 u89 89),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z348 u67 67),Z4286,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R Z1489 u61 61),Z5157,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨(R u112 Z2285 112),(R (R (R Z6628 u37 37) u61 61) u101 101),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3432,(R (R (R Z7540 u37 37) u82 82) u101 101),Z3432,Z3432⟩⟩,⟨⟨Z654,Z4498,Z654,Z654⟩,⟨(R u96 Z1645 96),Z5357,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2519 113),(R (R (R Z6831 u37 37) u89 89) u101 101),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3651,(R Z7768 u61 61),Z3651,Z3651⟩⟩,⟨⟨Z992,Z4690,Z992,Z992⟩,⟨Z1866,Z5611,Z1866,Z1866⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7082 u82 82) u83 83),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3864⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4158,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u74 Z1352 74),(R Z4995 u76 76),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u74 Z2178 74),(R (R (R Z6370 u37 37) u82 82) u101 101),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R (R Z3233 u55 55) u61 61),Z7377,(R (R Z3233 u55 55) u61 61),(R (R Z3233 u55 55) u61 61)⟩⟩,⟨⟨Z395,Z4338,Z395,Z395⟩,⟨(R u32 Z1532 32),Z5203,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2350 48),(R Z6737 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3464,(R (R (R Z7589 u37 37) u83 83) u101 101),Z3464,Z3464⟩⟩,⟨⟨(R u74 Z704 74),Z4550,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1723,Z5398,Z1723,Z1723⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R Z6861 u37 37) u101 101),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,⟨Z3704,(R (R (R Z7802 u37 37) u61 61) u101 101),Z3704,Z3704⟩⟩,⟨⟨(R u21 Z1044 21),(R Z4737 u76 76),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u118 Z1969 118),Z5670,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z3009,(R (R Z7129 u37 37) u101 101),Z3009,Z3009⟩,Z3886⟩⟩,⟨⟨⟨Z276,Z4202,Z276,Z276⟩,⟨Z1396,Z5064,Z1396,Z1396⟩,⟨Z2214,(R (R (R Z6502 u37 37) u89 89) u101 101),Z2214,Z2214⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7445 u37 37) u101 101),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z522,Z4390,Z522,Z522⟩,⟨(R u32 Z1574 32),Z5259,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2388 112),Z6773,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3515,(R (R Z7619 u55 55) u83 83),Z3515,Z3515⟩⟩,⟨⟨Z749,Z4588,Z749,Z749⟩,⟨(R Z1812 u115 115),Z5454,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R (R Z2834 u115 115) u117 117),(R (R Z6938 u37 37) u101 101),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,⟨Z3761,(R Z7852 u61 61),Z3761,Z3761⟩⟩,⟨⟨Z1148,Z4782,Z1148,Z1148⟩,⟨(R Z2028 u111 111),Z5720,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R Z3049 u115 115),(R Z7168 u55 55),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4020⟩⟩,⟨⟨⟨Z310,Z4242,Z310,Z310⟩,⟨(R u32 Z1431 32),Z5113,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2242,Z6577,Z2242,Z2242⟩,⟨Z3339,(R (R Z7513 u82 82) u89 89),Z3339,Z3339⟩⟩,⟨⟨Z620,Z4450,Z620,Z620⟩,⟨(R u96 Z1606 96),Z5298,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2458 48),(R Z6800 u82 82),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3615,(R (R (R (R Z7708 u37 37) u55 55) u89 89) u101 101),Z3615,Z3615⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4638,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1846,Z5494,Z1846,Z1846⟩,⟨(R u118 Z2878 118),Z7025,(R u118 Z2878 118),(R u118 Z2878 118)⟩,Z3842⟩,⟨⟨(R u32 Z1210 32),(R Z4910 u76 76),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2065 112),Z5955,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3099,(R Z7317 u82 82),Z3099,Z3099⟩,(R Z4064 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),(R Z4078 u76 76),(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33)⟩,⟨(R u32 Z1219 32),(R Z4916 u76 76),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2074 112),(R (R Z5998 u37 37) u101 101),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3132,(R Z7325 u83 83),Z3132,Z3132⟩⟩,⟨⟨(R Z321 u3 3),Z4258,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u96 Z1450 96),Z5136,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2253 48),(R (R Z6605 u37 37) u101 101),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3384,(R (R Z7520 u82 82) u89 89),Z3384,Z3384⟩⟩,⟨⟨Z632,Z4470,Z632,Z632⟩,⟨(R u32 Z1628 32),Z5312,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2468 48),(R Z6808 u83 83),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3620,(R Z7721 u89 89),Z3620,Z3620⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4652,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1852,Z5537,Z1852,Z1852⟩,⟨(R u113 Z2924 113),(R Z7055 u83 83),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3852⟩⟩,⟨⟨⟨Z161,Z4130,Z161,Z161⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z4957 u76 76),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2144,(R Z6155 u55 55),Z2144,Z2144⟩,⟨(R Z3181 u61 61),(R (R Z7362 u37 37) u101 101),(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨Z377,Z4298,Z377,Z377⟩,⟨(R Z1515 u89 89),Z5170,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R (R Z2319 u37 37) u61 61),Z6701,(R (R Z2319 u37 37) u61 61),(R (R Z2319 u37 37) u61 61)⟩,⟨Z3439,(R Z7550 u82 82),Z3439,Z3439⟩⟩,⟨⟨(R Z667 u73 73),Z4514,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1650 96),Z5375,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2646,(R Z6837 u89 89),Z2646,Z2646⟩,⟨Z3671,(R (R Z7774 u37 37) u101 101),Z3671,Z3671⟩⟩,⟨⟨Z1008,Z4710,Z1008,Z1008⟩,⟨Z1924,Z5638,Z1924,Z1924⟩,⟨Z2984,(R (R Z7094 u61 61) u82 82),Z2984,Z2984⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4168,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1371,(R Z5007 u76 76),Z1371,Z1371⟩,⟨Z2189,(R Z6378 u82 82),Z2189,Z2189⟩,⟨Z3252,(R Z7393 u55 55),Z3252,Z3252⟩⟩,⟨⟨Z404,Z4358,Z404,Z404⟩,⟨(R u96 Z1547 96),Z5228,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2361 48),Z6742,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3493,(R Z7598 u83 83),Z3493,Z3493⟩⟩,⟨⟨Z721,Z4562,Z721,Z721⟩,⟨Z1749,Z5416,Z1749,Z1749⟩,⟨(R u118 Z2775 118),Z6871,(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3716,(R (R (R Z7812 u37 37) u55 55) u101 101),Z3716,Z3716⟩⟩,⟨⟨(R u53 (R u21 Z1058 21) 53),(R Z4744 u76 76),(R u53 (R u21 Z1058 21) 53),(R u53 (R u21 Z1058 21) 53)⟩,⟨Z1995,Z5692,Z1995,Z1995⟩,⟨(R (R Z3025 u51 51) u57 57),Z7143,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z3986⟩⟩,⟨⟨⟨Z288,Z4216,Z288,Z288⟩,⟨(R (R Z1410 u83 83) u89 89),Z5069,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2224,(R (R Z6538 u37 37) u101 101),Z2224,Z2224⟩,⟨Z3319,(R (R Z7465 u37 37) u101 101),Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z559 u67 67) u73 73) u76 76),Z4402,(R (R (R Z559 u67 67) u73 73) u76 76),(R (R (R Z559 u67 67) u73 73) u76 76)⟩,⟨(R u32 Z1579 32),Z5264,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2403 48),(R Z6779 u82 82),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3555,(R Z7630 u83 83),Z3555,Z3555⟩⟩,⟨⟨(R Z772 u111 111),Z4606,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1819,Z5467,Z1819,Z1819⟩,⟨(R (R Z2861 u54 54) u55 55),(R Z6969 u83 83),(R (R Z2861 u54 54) u55 55),(R (R Z2861 u54 54) u55 55)⟩,Z3794⟩,⟨⟨Z1184,Z4819,Z1184,Z1184⟩,⟨(R u48 Z2038 48),Z5738,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3077,(R (R Z7299 u37 37) u101 101),Z3077,Z3077⟩,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4090 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z1235 96),(R Z4924 u76 76),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2084,Z6018,Z2084,Z2084⟩,⟨Z3138,(R Z7330 u83 83),Z3138,Z3138⟩⟩,⟨⟨Z334,Z4270,Z334,Z334⟩,⟨Z1466,Z5141,Z1466,Z1466⟩,⟨(R u48 Z2260 48),(R (R (R Z6614 u37 37) u55 55) u101 101),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3394,(R (R (R Z7531 u37 37) u82 82) u101 101),Z3394,Z3394⟩⟩,⟨⟨(R Z639 u9 9),Z4480,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1635 32),Z5333,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2478 112),(R Z6812 u83 83),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3637,(R (R Z7741 u37 37) u101 101),Z3637,Z3637⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4668,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1857,Z5588,Z1857,Z1857⟩,⟨(R u113 Z2936 113),Z7061,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3857⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u76 76),Z4142,(R (R (R Z189 u66 66) u67 67) u76 76),(R (R (R Z189 u66 66) u67 67) u76 76)⟩,⟨Z1314,(R Z4979 u76 76),Z1314,Z1314⟩,⟨Z2164,(R Z6290 u61 61),Z2164,Z2164⟩,⟨Z3190,(R Z7369 u61 61),Z3190,Z3190⟩⟩,⟨⟨Z382,Z4308,Z382,Z382⟩,⟨Z1519,Z5183,Z1519,Z1519⟩,⟨(R (R Z2342 u101 101) u111 111),Z6721,(R (R Z2342 u101 101) u111 111),(R (R Z2342 u101 101) u111 111)⟩,⟨Z3452,(R (R Z7562 u55 55) u82 82),Z3452,Z3452⟩⟩,⟨⟨Z679,Z4530,Z679,Z679⟩,⟨(R u96 Z1655 96),Z5381,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6844 u55 55),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3680,Z7784,Z3680,Z3680⟩⟩,⟨⟨Z1035,Z4726,Z1035,Z1035⟩,⟨(R Z1946 u37 37),Z5654,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨(R Z2993 u114 114),(R (R (R Z7099 u37 37) u83 83) u101 101),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z3879⟩⟩,⟨⟨⟨Z257,Z4178,Z257,Z257⟩,⟨Z1375,(R Z5016 u76 76),Z1375,Z1375⟩,⟨Z2204,(R (R (R Z6417 u37 37) u83 83) u101 101),Z2204,Z2204⟩,⟨(R Z3261 u111 111),(R (R Z7398 u82 82) u83 83),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R (R u74 (R (R Z507 u66 66) u73 73) 74) u76 76),Z4370,(R (R u74 (R (R Z507 u66 66) u73 73) 74) u76 76),(R (R u74 (R (R Z507 u66 66) u73 73) 74) u76 76)⟩,⟨(R u96 Z1557 96),Z5242,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2375 112),(R Z6747 u61 61),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3500,(R (R (R Z7605 u37 37) u83 83) u101 101),Z3500,Z3500⟩⟩,⟨⟨Z737,Z4570,Z737,Z737⟩,⟨(R (R Z1763 u66 66) u114 114),Z5437,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),(R (R Z6880 u55 55) u61 61),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩,⟨Z3724,(R (R (R Z7816 u37 37) u61 61) u101 101),Z3724,Z3724⟩⟩,⟨⟨(R u21 Z1096 21),Z4762,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z2009,Z5701,Z2009,Z2009⟩,⟨Z3031,(R (R Z7149 u37 37) u101 101),Z3031,Z3031⟩,Z3998⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4226,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1418 32),Z5077,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2231,Z6543,Z2231,Z2231⟩,⟨Z3326,(R (R (R Z7490 u82 82) u83 83) u89 89),Z3326,Z3326⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4418,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1599 96),Z5271,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2407 48),Z6790,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3561,(R Z7690 u89 89),Z3561,Z3561⟩⟩,⟨⟨Z777,Z4618,Z777,Z777⟩,⟨Z1825,Z5474,Z1825,Z1825⟩,⟨(R Z2866 u54 54),(R (R Z7001 u37 37) u101 101),(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3826⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z4863,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R u48 Z2045 48),Z5745,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3082,(R (R Z7307 u82 82) u83 83),Z3082,Z3082⟩,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z4106 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u96 Z1242 96),(R Z4937 u76 76),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R Z6069 u37 37) u101 101),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z3152 u117 117),(R Z7346 u89 89),(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z341,Z4280,Z341,Z341⟩,⟨Z1478,Z5146,Z1478,Z1478⟩,⟨(R u112 Z2274 112),(R (R Z6619 u37 37) u101 101),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3424,(R Z7537 u82 82),Z3424,Z3424⟩⟩,⟨⟨Z648,Z4490,Z648,Z648⟩,⟨(R u32 Z1642 32),Z5351,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2485 112),(R (R Z6817 u61 61) u83 83),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3644,(R (R Z7746 u37 37) u101 101),Z3644,Z3644⟩⟩,⟨⟨Z989,Z4682,Z989,Z989⟩,⟨Z1863,Z5602,Z1863,Z1863⟩,⟨Z2962,(R Z7067 u61 61),Z2962,Z2962⟩,Z3861⟩⟩,⟨⟨⟨Z194,Z4152,Z194,Z194⟩,⟨(R Z1328 u10 10),(R Z4984 u76 76),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u74 Z2171 74),(R (R Z6357 u82 82) u89 89),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u118 Z3201 118),(R (R Z7374 u37 37) u101 101),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z389,Z4326,Z389,Z389⟩,⟨(R u32 Z1523 32),Z5192,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R (R Z2347 u101 101) u111 111),Z6733,(R (R Z2347 u101 101) u111 111),(R (R Z2347 u101 101) u111 111)⟩,⟨Z3460,(R (R (R Z7584 u55 55) u83 83) u89 89),Z3460,Z3460⟩⟩,⟨⟨(R Z697 u10 10),Z4542,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5385,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2672,(R (R Z6857 u37 37) u101 101),Z2672,Z2672⟩,⟨Z3697,(R (R (R Z7799 u37 37) u55 55) u101 101),Z3697,Z3697⟩⟩,⟨⟨(R (R Z1039 u82 82) u83 83),(R Z4734 u76 76),(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨(R u118 Z1966 118),Z5665,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2999,(R Z7104 u83 83),Z2999,Z2999⟩,Z3883⟩⟩,⟨⟨⟨Z267,Z4190,Z267,Z267⟩,⟨Z1380,Z5061,Z1380,Z1380⟩,⟨Z2209,(R Z6426 u83 83),Z2209,Z2209⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z7436 u37 37) u89 89) u101 101),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z512,Z4384,Z512,Z512⟩,⟨(R u96 Z1561 96),Z5253,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2385 112),Z6769,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3506,(R (R (R Z7610 u37 37) u83 83) u101 101),Z3506,Z3506⟩⟩,⟨⟨Z746,Z4582,Z746,Z746⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5447,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2822,(R (R Z6924 u37 37) u101 101),Z2822,Z2822⟩,⟨Z3758,(R (R Z7839 u55 55) u61 61),Z3758,Z3758⟩⟩,⟨⟨(R u118 Z1137 118),Z4773,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R (R Z2024 u101 101) u111 111),Z5712,(R (R Z2024 u101 101) u111 111),(R (R Z2024 u101 101) u111 111)⟩,⟨Z3044,(R Z7159 u55 55),Z3044,Z3044⟩,Z4012⟩⟩,⟨⟨⟨Z300,Z4234,Z300,Z300⟩,⟨(R u32 Z1425 32),Z5097,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2238 u111 111),(R (R Z6570 u37 37) u101 101),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3333,(R (R Z7499 u82 82) u83 83),Z3333,Z3333⟩⟩,⟨⟨Z590,Z4434,Z590,Z590⟩,⟨(R u96 Z1603 96),Z5290,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2411 48),(R Z6797 u82 82),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3591,(R Z7703 u89 89),Z3591,Z3591⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4630,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1843,Z5488,Z1843,Z1843⟩,⟨Z2872,(R (R Z7013 u37 37) u101 101),Z2872,Z2872⟩,Z3830⟩,⟨⟨(R u32 Z1203 32),(R Z4905 u76 76),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2058 112),(R (R Z5923 u37 37) u101 101),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3092,(R Z7313 u82 82),Z3092,Z3092⟩,(R Z4056 u76 76)⟩⟩⟩,⟨⟨⟨⟨Z156,(R Z4118 u76 76),Z156,Z156⟩,⟨Z1250,(R Z4945 u76 76),Z1250,Z1250⟩,⟨(R Z2133 u73 73),(R (R Z6137 u37 37) u101 101),(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R Z3157 u117 117),Z7353,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R Z349 u67 67),Z4288,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1502,Z5158,Z1502,Z1502⟩,⟨(R Z2292 u76 76),Z6629,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3433,(R (R (R (R Z7542 u37 37) u55 55) u82 82) u101 101),Z3433,Z3433⟩⟩,⟨⟨Z658,Z4502,Z658,Z658⟩,⟨(R u96 Z1646 96),Z5361,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2520 113),(R Z6832 u89 89),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3654,(R (R Z7769 u37 37) u101 101),Z3654,Z3654⟩⟩,⟨⟨Z993,Z4692,Z993,Z993⟩,⟨Z1867,Z5616,Z1867,Z1867⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z7087 u37 37) u82 82) u101 101),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4160,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R (R Z1355 u82 82) u89 89),(R Z4996 u76 76),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u74 Z2180 74),(R (R (R Z6372 u37 37) u82 82) u101 101),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R (R Z3235 u55 55) u61 61),Z7381,(R (R Z3235 u55 55) u61 61),(R (R Z3235 u55 55) u61 61)⟩⟩,⟨⟨Z398,Z4342,Z398,Z398⟩,⟨(R u32 Z1533 32),Z5211,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2351 48),Z6738,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3465,(R Z7591 u83 83),Z3465,Z3465⟩⟩,⟨⟨Z705,Z4554,Z705,Z705⟩,⟨Z1727,Z5402,Z1727,Z1727⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R (R Z6862 u37 37) u61 61) u101 101),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,⟨Z3706,(R (R (R Z7804 u37 37) u55 55) u101 101),Z3706,Z3706⟩⟩,⟨⟨(R u53 (R u21 Z1046 21) 53),(R Z4738 u76 76),(R u53 (R u21 Z1046 21) 53),(R u53 (R u21 Z1046 21) 53)⟩,⟨(R u118 Z1970 118),Z5671,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z3018,(R Z7133 u55 55),Z3018,Z3018⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨Z277,Z4206,Z277,Z277⟩,⟨Z1405,Z5065,Z1405,Z1405⟩,⟨Z2217,(R (R (R Z6503 u37 37) u89 89) u101 101),Z2217,Z2217⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7453 u37 37) u101 101),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z531,Z4392,Z531,Z531⟩,⟨(R u32 Z1575 32),Z5260,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2389 112),(R Z6775 u55 55),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3521,(R Z7621 u83 83),Z3521,Z3521⟩⟩,⟨⟨Z761,Z4590,Z761,Z761⟩,⟨(R (R Z1814 u67 67) u115 115),Z5455,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z6949 u82 82),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,Z3762⟩,⟨⟨(R u21 Z1149 21),Z4785,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R (R Z2029 u101 101) u111 111),Z5724,(R (R Z2029 u101 101) u111 111),(R (R Z2029 u101 101) u111 111)⟩,⟨(R Z3051 u115 115),(R (R Z7169 u55 55) u61 61),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4022⟩⟩,⟨⟨⟨Z314,Z4246,Z314,Z314⟩,⟨(R u32 Z1432 32),Z5122,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2243 48),Z6593,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3341,(R (R (R (R Z7514 u37 37) u82 82) u89 89) u101 101),Z3341,Z3341⟩⟩,⟨⟨Z621,Z4454,Z621,Z621⟩,⟨(R u96 Z1607 96),Z5303,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2461 48),(R (R Z6802 u55 55) u82 82),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3616,(R (R (R Z7709 u37 37) u89 89) u101 101),Z3616,Z3616⟩⟩,⟨⟨Z894,Z4642,Z894,Z894⟩,⟨Z1847,Z5498,Z1847,Z1847⟩,⟨(R u118 Z2879 118),Z7034,(R u118 Z2879 118),(R u118 Z2879 118)⟩,Z3847⟩,⟨⟨(R u32 Z1212 32),(R Z4911 u76 76),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2067 112),Z5966,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3100,(R Z7318 u82 82),Z3100,Z3100⟩,(R Z4066 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),(R Z4080 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u32 Z1221 32),(R Z4921 u76 76),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2076 112),Z6002,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3134,(R Z7326 u83 83),Z3134,Z3134⟩⟩,⟨⟨(R Z323 u3 3),Z4260,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u96 Z1452 96),Z5138,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2254 48),(R (R Z6606 u37 37) u101 101),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3385,(R (R (R Z7523 u37 37) u82 82) u101 101),Z3385,Z3385⟩⟩,⟨⟨Z633,Z4474,Z633,Z633⟩,⟨(R u32 Z1629 32),Z5321,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2469 48),(R Z6809 u83 83),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3632,(R (R Z7732 u61 61) u89 89),Z3632,Z3632⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4654,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1853,Z5544,Z1853,Z1853⟩,⟨(R u113 Z2927 113),(R Z7057 u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3854⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4132,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨Z1307,(R Z4959 u76 76),Z1307,Z1307⟩,⟨(R Z2158 u10 10),(R (R Z6262 u37 37) u101 101),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R (R Z3182 u54 54) u61 61),Z7363,(R (R Z3182 u54 54) u61 61),(R (R Z3182 u54 54) u61 61)⟩⟩,⟨⟨Z378,Z4300,Z378,Z378⟩,⟨(R Z1516 u85 85),Z5173,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2327,(R Z6717 u82 82),Z2327,Z2327⟩,⟨Z3443,(R (R Z7553 u55 55) u82 82),Z3443,Z3443⟩⟩,⟨⟨(R Z669 u73 73),Z4518,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1651 96),Z5376,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2647,(R (R Z6838 u61 61) u89 89),Z2647,Z2647⟩,⟨Z3672,(R (R (R Z7775 u37 37) u61 61) u101 101),Z3672,Z3672⟩⟩,⟨⟨Z1014,Z4714,Z1014,Z1014⟩,⟨Z1937,Z5642,Z1937,Z1937⟩,⟨Z2985,(R (R Z7096 u83 83) u89 89),Z2985,Z2985⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4170,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1372,(R Z5011 u76 76),Z1372,Z1372⟩,⟨Z2191,(R Z6390 u82 82),Z2191,Z2191⟩,⟨Z3255,(R (R Z7394 u55 55) u61 61),Z3255,Z3255⟩⟩,⟨⟨Z405,Z4362,Z405,Z405⟩,⟨(R u96 Z1548 96),Z5233,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2362 48),(R Z6744 u55 55),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3495,(R Z7599 u83 83),Z3495,Z3495⟩⟩,⟨⟨Z724,Z4564,Z724,Z724⟩,⟨(R Z1759 u114 114),Z5421,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u118 Z2776 118),Z6872,(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3718,(R (R (R Z7813 u37 37) u55 55) u101 101),Z3718,Z3718⟩⟩,⟨⟨(R u53 (R u21 Z1062 21) 53),Z4751,(R u53 (R u21 Z1062 21) 53),(R u53 (R u21 Z1062 21) 53)⟩,⟨(R Z1999 u37 37),Z5693,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z3026,(R (R Z7145 u37 37) u101 101),Z3026,Z3026⟩,Z3988⟩⟩,⟨⟨⟨Z289,Z4218,Z289,Z289⟩,⟨(R (R Z1412 u83 83) u89 89),Z5070,(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2225,(R (R Z6539 u37 37) u101 101),Z2225,Z2225⟩,⟨Z3320,(R (R Z7466 u37 37) u101 101),Z3320,Z3320⟩⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u76 76),Z4406,(R (R (R Z560 u67 67) u73 73) u76 76),(R (R (R Z560 u67 67) u73 73) u76 76)⟩,⟨(R u32 Z1580 32),Z5265,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2404 48),Z6783,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3557,(R (R Z7632 u61 61) u83 83),Z3557,Z3557⟩⟩,⟨⟨(R Z773 u111 111),Z4610,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1820,Z5468,Z1820,Z1820⟩,⟨(R (R Z2862 u54 54) u55 55),(R (R (R Z6984 u37 37) u89 89) u101 101),(R (R Z2862 u54 54) u55 55),(R (R Z2862 u54 54) u55 55)⟩,Z3799⟩,⟨⟨Z1194,Z4847,Z1194,Z1194⟩,⟨(R u48 Z2039 48),Z5742,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3078,(R Z7303 u55 55),Z3078,Z3078⟩,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4094 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z1236 96),(R Z4926 u76 76),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2105 u9 9) u33 33),Z6023,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3141,(R Z7343 u89 89),Z3141,Z3141⟩⟩,⟨⟨Z335,Z4274,Z335,Z335⟩,⟨Z1472,Z5143,Z1472,Z1472⟩,⟨(R u48 Z2261 48),(R (R (R Z6616 u37 37) u55 55) u101 101),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3395,(R Z7532 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R Z644 u9 9),Z4482,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1636 32),Z5342,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2480 112),(R (R Z6814 u55 55) u83 83),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3639,(R (R Z7742 u37 37) u101 101),Z3639,Z3639⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4670,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1858,Z5592,Z1858,Z1858⟩,⟨Z2946,Z7062,Z2946,Z2946⟩,Z3858⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4146,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1316,(R Z4980 u76 76),Z1316,Z1316⟩,⟨(R u74 Z2166 74),(R (R Z6317 u37 37) u101 101),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3191,(R (R Z7370 u37 37) u101 101),Z3191,Z3191⟩⟩,⟨⟨Z383,Z4310,Z383,Z383⟩,⟨(R u32 Z1520 32),Z5184,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R (R Z2343 u101 101) u111 111),(R (R Z6723 u37 37) u101 101),(R (R Z2343 u101 101) u111 111),(R (R Z2343 u101 101) u111 111)⟩,⟨Z3454,(R (R (R Z7563 u55 55) u61 61) u82 82),Z3454,Z3454⟩⟩,⟨⟨Z680,Z4534,Z680,Z680⟩,⟨(R u96 Z1656 96),Z5382,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z6848 u37 37) u101 101),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3684,Z7785,Z3684,Z3684⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4730,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨(R (R Z1948 u37 37) u54 54),Z5656,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨(R Z2994 u114 114),(R Z7100 u83 83),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z3880⟩⟩,⟨⟨⟨Z261,Z4182,Z261,Z261⟩,⟨Z1376,(R Z5055 u76 76),Z1376,Z1376⟩,⟨Z2205,(R (R (R Z6418 u37 37) u83 83) u101 101),Z2205,Z2205⟩,⟨(R Z3262 u111 111),(R (R (R Z7403 u37 37) u82 82) u101 101),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨(R (R u74 (R Z508 u73 73) 74) u76 76),Z4374,(R (R u74 (R Z508 u73 73) 74) u76 76),(R (R u74 (R Z508 u73 73) 74) u76 76)⟩,⟨(R u96 Z1558 96),Z5247,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2376 112),(R Z6765 u82 82),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3501,(R (R (R Z7606 u37 37) u83 83) u101 101),Z3501,Z3501⟩⟩,⟨⟨Z739,Z4574,Z739,Z739⟩,⟨Z1765,Z5442,Z1765,Z1765⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),(R Z6883 u61 61),(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩,⟨Z3733,(R (R (R Z7817 u37 37) u61 61) u101 101),Z3733,Z3733⟩⟩,⟨⟨(R u21 Z1100 21),Z4763,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z2010,Z5703,Z2010,Z2010⟩,⟨Z3032,(R (R Z7150 u37 37) u101 101),Z3032,Z3032⟩,Z4002⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4228,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1419 32),Z5083,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2235,Z6561,Z2235,Z2235⟩,⟨Z3327,(R (R Z7491 u82 82) u83 83),Z3327,Z3327⟩⟩,⟨⟨(R Z586 u10 10),Z4422,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u96 Z1600 96),Z5272,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2408 48),(R (R Z6793 u82 82) u83 83),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3564,(R Z7691 u89 89),Z3564,Z3564⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4622,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1828,Z5475,Z1828,Z1828⟩,⟨(R u118 Z2867 118),(R (R Z7009 u37 37) u101 101),(R u118 Z2867 118),(R u118 Z2867 118)⟩,Z3827⟩,⟨⟨(R Z1198 u85 85),Z4868,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2047 48),Z5746,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3086,(R (R Z7309 u82 82) u89 89),Z3086,Z3086⟩,(R Z4050 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4110 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 Z1244 96),(R Z4938 u76 76),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2110,(R (R Z6070 u37 37) u101 101),Z2110,Z2110⟩,⟨(R Z3153 u117 117),(R (R Z7349 u55 55) u89 89),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z346,Z4282,Z346,Z346⟩,⟨(R u21 Z1480 21),Z5147,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u112 Z2279 112),(R (R Z6620 u37 37) u101 101),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3427,(R (R Z7538 u61 61) u82 82),Z3427,Z3427⟩⟩,⟨⟨Z652,Z4492,Z652,Z652⟩,⟨(R u96 Z1643 96),Z5352,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 (R Z2487 u111 111) 112),(R Z6829 u89 89),(R u112 (R Z2487 u111 111) 112),(R u112 (R Z2487 u111 111) 112)⟩,⟨Z3647,(R (R (R Z7747 u37 37) u61 61) u101 101),Z3647,Z3647⟩⟩,⟨⟨Z990,Z4686,Z990,Z990⟩,⟨Z1864,Z5603,Z1864,Z1864⟩,⟨Z2965,(R Z7078 u55 55),Z2965,Z2965⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4154,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1333 u10 10),(R Z4985 u76 76),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u74 Z2172 74),(R (R Z6359 u82 82) u89 89),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3207,(R (R Z7375 u37 37) u101 101),Z3207,Z3207⟩⟩,⟨⟨Z391,Z4330,Z391,Z391⟩,⟨(R u32 Z1530 32),Z5193,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2348,(R Z6734 u82 82),Z2348,Z2348⟩,⟨Z3462,(R (R Z7586 u83 83) u89 89),Z3462,Z3462⟩⟩,⟨⟨(R u74 Z702 74),Z4546,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5389,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2673,(R (R (R Z6859 u37 37) u55 55) u101 101),Z2673,Z2673⟩,⟨Z3699,(R (R Z7800 u37 37) u101 101),Z3699,Z3699⟩⟩,⟨⟨(R Z1040 u83 83),(R Z4735 u76 76),(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨(R u118 Z1967 118),Z5666,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z3005,(R (R (R Z7120 u37 37) u89 89) u101 101),Z3005,Z3005⟩,Z3884⟩⟩,⟨⟨⟨Z272,Z4194,Z272,Z272⟩,⟨Z1383,Z5062,Z1383,Z1383⟩,⟨Z2211,(R (R Z6433 u55 55) u83 83),Z2211,Z2211⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7442 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z518,Z4386,Z518,Z518⟩,⟨Z1572,Z5256,Z1572,Z1572⟩,⟨(R u112 Z2386 112),Z6770,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3509,(R (R (R (R Z7611 u37 37) u61 61) u83 83) u101 101),Z3509,Z3509⟩⟩,⟨⟨Z747,Z4584,Z747,Z747⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5449,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2823,Z6925,Z2823,Z2823⟩,⟨Z3759,(R (R Z7850 u55 55) u61 61),Z3759,Z3759⟩⟩,⟨⟨(R u118 Z1141 118),Z4775,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R (R Z2025 u101 101) u111 111),Z5716,(R (R Z2025 u101 101) u111 111),(R (R Z2025 u101 101) u111 111)⟩,⟨(R Z3046 u115 115),Z7161,(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4014⟩⟩,⟨⟨⟨Z308,Z4236,Z308,Z308⟩,⟨(R u32 Z1426 32),Z5100,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2240 u111 111),(R (R Z6572 u37 37) u101 101),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3335,(R (R (R Z7500 u61 61) u82 82) u83 83),Z3335,Z3335⟩⟩,⟨⟨(R Z591 u10 10),Z4438,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1604 96),Z5293,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2456 48),(R (R (R Z6798 u37 37) u82 82) u101 101),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3613,(R (R (R Z7705 u37 37) u89 89) u101 101),Z3613,Z3613⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4634,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1844,Z5489,Z1844,Z1844⟩,⟨Z2873,(R (R Z7014 u37 37) u101 101),Z2873,Z2873⟩,Z3831⟩,⟨⟨(R u32 Z1206 32),(R Z4906 u76 76),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2061 112),Z5943,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3093,(R Z7314 u82 82),Z3093,Z3093⟩,(R Z4058 u76 76)⟩⟩⟩,⟨⟨⟨⟨Z158,Z4122,Z158,Z158⟩,⟨Z1255,(R Z4946 u76 76),Z1255,Z1255⟩,⟨(R Z2134 u73 73),(R (R Z6138 u37 37) u101 101),(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨Z3158,(R (R Z7354 u37 37) u101 101),Z3158,Z3158⟩⟩,⟨⟨(R Z352 u67 67),Z4290,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1508,Z5160,Z1508,Z1508⟩,⟨Z2295,Z6630,Z2295,Z2295⟩,⟨Z3434,(R (R (R Z7543 u37 37) u82 82) u101 101),Z3434,Z3434⟩⟩,⟨⟨Z660,Z4506,Z660,Z660⟩,⟨(R u96 Z1647 96),Z5363,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),(R Z6833 u89 89),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117),(R (R (R (R u113 Z2521 113) u114 114) u115 115) u117 117)⟩,⟨Z3656,(R (R Z7770 u37 37) u101 101),Z3656,Z3656⟩⟩,⟨⟨Z999,Z4694,Z999,Z999⟩,⟨Z1868,Z5619,Z1868,Z1868⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7089 u82 82),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3868⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4162,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1360,(R Z4997 u76 76),Z1360,Z1360⟩,⟨(R u74 Z2181 74),(R Z6373 u82 82),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R Z3236 u55 55),(R Z7384 u55 55),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z400,Z4346,Z400,Z400⟩,⟨(R u32 Z1534 32),Z5213,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2352 48),Z6739,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3467,(R (R Z7593 u55 55) u83 83),Z3467,Z3467⟩⟩,⟨⟨Z706,Z4556,Z706,Z706⟩,⟨(R (R Z1735 u33 33) u50 50),Z5403,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R (R Z2677 u114 114) u115 115),Z6863,(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,⟨Z3707,(R (R Z7805 u37 37) u101 101),Z3707,Z3707⟩⟩,⟨⟨(R u53 (R u21 Z1051 21) 53),(R Z4740 u76 76),(R u53 (R u21 Z1051 21) 53),(R u53 (R u21 Z1051 21) 53)⟩,⟨(R Z1972 u101 101),Z5679,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7135,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨Z282,Z4210,Z282,Z282⟩,⟨(R (R Z1407 u83 83) u89 89),Z5066,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2218,(R (R (R Z6504 u37 37) u89 89) u101 101),Z2218,Z2218⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7461 u37 37) u101 101),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4394,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1576 32),Z5261,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2390 112),Z6776,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3524,(R (R Z7622 u61 61) u83 83),Z3524,Z3524⟩⟩,⟨⟨Z762,Z4598,Z762,Z762⟩,⟨(R (R Z1815 u67 67) u115 115),Z5459,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R (R Z2836 u115 115) u117 117),(R (R (R Z6951 u37 37) u82 82) u101 101),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,Z3763⟩,⟨⟨(R u21 Z1159 21),Z4791,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z2030,Z5727,Z2030,Z2030⟩,⟨Z3052,Z7170,Z3052,Z3052⟩,Z4026⟩⟩,⟨⟨⟨Z315,Z4248,Z315,Z315⟩,⟨(R u96 Z1440 96),Z5127,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2247 48),(R (R Z6601 u37 37) u101 101),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3351,(R (R Z7515 u82 82) u89 89),Z3351,Z3351⟩⟩,⟨⟨Z622,Z4458,Z622,Z622⟩,⟨(R u96 Z1608 96),Z5304,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2462 48),(R Z6804 u82 82),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3617,(R (R (R Z7710 u37 37) u89 89) u101 101),Z3617,Z3617⟩⟩,⟨⟨Z895,Z4644,Z895,Z895⟩,⟨Z1848,Z5502,Z1848,Z1848⟩,⟨(R u118 Z2882 118),(R Z7036 u61 61),(R u118 Z2882 118),(R u118 Z2882 118)⟩,Z3848⟩,⟨⟨(R u32 Z1215 32),(R Z4912 u76 76),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2070 112),(R Z5973 u82 82),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3101,(R Z7322 u83 83),Z3101,Z3101⟩,(R Z4068 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),(R Z4082 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z1229 96),(R Z4922 u76 76),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2079,Z6006,Z2079,Z2079⟩,⟨Z3135,(R (R Z7328 u55 55) u83 83),Z3135,Z3135⟩⟩,⟨⟨Z328,Z4262,Z328,Z328⟩,⟨(R u96 Z1457 96),Z5139,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2255 48),(R (R Z6607 u37 37) u101 101),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3392,(R Z7524 u82 82),Z3392,Z3392⟩⟩,⟨⟨Z634,Z4476,Z634,Z634⟩,⟨(R u32 Z1632 32),Z5330,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2471 48),(R (R (R Z6810 u37 37) u83 83) u101 101),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3633,(R (R Z7733 u37 37) u101 101),Z3633,Z3633⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4662,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1854,Z5571,Z1854,Z1854⟩,⟨(R u113 Z2930 113),Z7059,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3855⟩⟩,⟨⟨⟨Z186,Z4134,Z186,Z186⟩,⟨Z1309,(R Z4960 u76 76),Z1309,Z1309⟩,⟨(R Z2159 u10 10),Z6269,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z3184 u54 54),Z7364,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z379,Z4302,Z379,Z379⟩,⟨(R (R Z1517 u85 85) u89 89),Z5176,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2331,(R Z6718 u83 83),Z2331,Z2331⟩,⟨Z3446,(R Z7555 u82 82),Z3446,Z3446⟩⟩,⟨⟨(R Z670 u73 73),Z4522,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1652 96),Z5377,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2648,(R (R Z6840 u37 37) u101 101),Z2648,Z2648⟩,⟨Z3675,Z7776,Z3675,Z3675⟩⟩,⟨⟨Z1015,Z4718,Z1015,Z1015⟩,⟨Z1942,Z5646,Z1942,Z1942⟩,⟨Z2988,(R Z7097 u83 83),Z2988,Z2988⟩,Z3877⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z4172,(R (R Z244 u85 85) u101 101),(R (R Z244 u85 85) u101 101)⟩,⟨Z1373,(R Z5014 u76 76),Z1373,Z1373⟩,⟨Z2200,(R Z6393 u82 82),Z2200,Z2200⟩,⟨(R Z3258 u111 111),Z7395,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u74 Z504 74),Z4364,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1549 96),Z5235,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2363 48),Z6745,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3496,(R Z7603 u83 83),Z3496,Z3496⟩⟩,⟨⟨Z735,Z4566,Z735,Z735⟩,⟨(R (R Z1761 u66 66) u114 114),Z5433,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u118 Z2780 118),(R Z6873 u61 61),(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3719,(R (R (R (R Z7814 u37 37) u55 55) u61 61) u101 101),Z3719,Z3719⟩⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z4757,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R (R Z2001 u37 37) u55 55),Z5695,(R (R Z2001 u37 37) u55 55),(R (R Z2001 u37 37) u55 55)⟩,⟨Z3028,(R (R Z7146 u37 37) u101 101),Z3028,Z3028⟩,Z3990⟩⟩,⟨⟨⟨Z293,Z4220,Z293,Z293⟩,⟨Z1413,Z5071,Z1413,Z1413⟩,⟨Z2229,(R (R Z6540 u37 37) u101 101),Z2229,Z2229⟩,⟨Z3323,(R (R (R Z7467 u37 37) u61 61) u101 101),Z3323,Z3323⟩⟩,⟨⟨(R (R (R Z562 u67 67) u73 73) u76 76),Z4410,(R (R (R Z562 u67 67) u73 73) u76 76),(R (R (R Z562 u67 67) u73 73) u76 76)⟩,⟨(R u32 Z1581 32),Z5266,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2405 48),(R (R Z6785 u37 37) u101 101),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3559,(R Z7688 u89 89),Z3559,Z3559⟩⟩,⟨⟨(R Z774 u111 111),Z4614,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1821,Z5472,Z1821,Z1821⟩,⟨(R (R Z2864 u54 54) u55 55),(R Z6990 u89 89),(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩,Z3800⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z4854,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u48 Z2041 48),Z5743,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3080,Z7305,Z3080,Z3080⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4098 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z1238 96),(R Z4927 u76 76),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6026 u61 61),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3144,(R Z7344 u89 89),Z3144,Z3144⟩⟩,⟨⟨Z336,Z4276,Z336,Z336⟩,⟨(R u21 Z1474 21),Z5144,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u112 Z2269 112),(R (R Z6617 u37 37) u101 101),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3397,(R Z7533 u82 82),Z3397,Z3397⟩⟩,⟨⟨Z646,Z4484,Z646,Z646⟩,⟨(R u32 Z1638 32),Z5343,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2481 112),(R Z6815 u83 83),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3641,(R (R (R Z7744 u37 37) u55 55) u101 101),Z3641,Z3641⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4674,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1859,Z5597,Z1859,Z1859⟩,⟨Z2958,(R Z7064 u55 55),Z2958,Z2958⟩,Z3859⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),Z4148,(R (R (R Z191 u66 66) u67 67) u76 76),(R (R (R Z191 u66 66) u67 67) u76 76)⟩,⟨Z1322,(R Z4981 u76 76),Z1322,Z1322⟩,⟨(R u74 Z2169 74),(R (R Z6318 u37 37) u101 101),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u118 Z3192 118),(R (R Z7371 u37 37) u101 101),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z385,Z4314,Z385,Z385⟩,⟨(R u32 Z1521 32),Z5185,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2344 u111 111),Z6725,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3455,(R (R (R (R Z7580 u37 37) u83 83) u89 89) u101 101),Z3455,Z3455⟩⟩,⟨⟨(R Z694 u10 10),Z4536,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1658 96),Z5383,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6850,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3686,(R Z7796 u61 61),Z3686,Z3686⟩⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z4732,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨(R Z1950 u54 54),Z5657,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R Z2996 u114 114),(R Z7101 u83 83),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z3881⟩⟩,⟨⟨⟨Z262,Z4184,Z262,Z262⟩,⟨Z1377,Z5057,Z1377,Z1377⟩,⟨Z2206,(R (R (R Z6419 u37 37) u83 83) u101 101),Z2206,Z2206⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7412 u83 83) u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R u74 (R (R Z509 u66 66) u73 73) 74) u76 76),Z4378,(R (R u74 (R (R Z509 u66 66) u73 73) 74) u76 76),(R (R u74 (R (R Z509 u66 66) u73 73) 74) u76 76)⟩,⟨(R u96 Z1559 96),Z5248,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2377 112),(R Z6766 u83 83),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3503,(R (R (R (R Z7608 u37 37) u55 55) u83 83) u101 101),Z3503,Z3503⟩⟩,⟨⟨Z740,Z4576,Z740,Z740⟩,⟨Z1770,Z5444,Z1770,Z1770⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),(R (R Z6893 u37 37) u101 101),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩,⟨Z3735,(R Z7832 u61 61),Z3735,Z3735⟩⟩,⟨⟨(R u21 Z1101 21),Z4768,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2013,Z5707,Z2013,Z2013⟩,⟨Z3035,(R (R (R Z7151 u37 37) u61 61) u101 101),Z3035,Z3035⟩,Z4006⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4230,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u32 Z1420 32),Z5091,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2236 u111 111),(R Z6566 u61 61),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3328,(R (R (R (R Z7493 u37 37) u82 82) u83 83) u101 101),Z3328,Z3328⟩⟩,⟨⟨(R Z587 u10 10),Z4426,(R Z587 u10 10),(R Z587 u10 10)⟩,⟨(R u96 Z1601 96),Z5275,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2409 48),(R (R Z6795 u82 82) u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3572,(R (R (R Z7697 u37 37) u89 89) u101 101),Z3572,Z3572⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4626,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1832,Z5476,Z1832,Z1832⟩,⟨(R u118 Z2869 118),(R (R Z7010 u37 37) u101 101),(R u118 Z2869 118),(R u118 Z2869 118)⟩,Z3828⟩,⟨⟨(R (R Z1200 u83 83) u85 85),Z4870,(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u48 Z2048 48),Z5800,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3087,(R Z7311 u82 82),Z3087,Z3087⟩,(R Z4052 u76 76)⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z4114 u76 76),Z141,Z141⟩,⟨(R u96 Z1245 96),(R Z4940 u76 76),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2112,(R (R Z6071 u37 37) u101 101),Z2112,Z2112⟩,⟨(R Z3155 u117 117),(R Z7350 u89 89),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z347 u67 67),Z4284,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u21 Z1483 21),Z5152,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u112 Z2280 112),(R (R (R Z6626 u37 37) u61 61) u101 101),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3430,(R (R (R Z7539 u37 37) u82 82) u101 101),Z3430,Z3430⟩⟩,⟨⟨Z653,Z4494,Z653,Z653⟩,⟨(R u96 Z1644 96),Z5353,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2518 113),(R Z6830 u89 89),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3649,(R Z7755 u55 55),Z3649,Z3649⟩⟩,⟨⟨Z991,Z4688,Z991,Z991⟩,⟨Z1865,Z5607,Z1865,Z1865⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7081 u61 61),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4156,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u74 Z1349 74),(R Z4990 u76 76),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u74 Z2177 74),(R Z6365 u82 82),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3211,(R (R (R Z7376 u37 37) u61 61) u101 101),Z3211,Z3211⟩⟩,⟨⟨Z392,Z4334,Z392,Z392⟩,⟨(R u32 Z1531 32),Z5197,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2349 48),(R Z6735 u83 83),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3463,(R Z7588 u83 83),Z3463,Z3463⟩⟩,⟨⟨(R u74 Z703 74),Z4548,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1712,Z5397,Z1712,Z1712⟩,⟨Z2674,(R (R Z6860 u37 37) u101 101),Z2674,Z2674⟩,⟨Z3703,(R (R Z7801 u37 37) u101 101),Z3703,Z3703⟩⟩,⟨⟨(R Z1041 u82 82),(R Z4736 u76 76),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1968,Z5667,Z1968,Z1968⟩,⟨Z3006,(R (R Z7124 u55 55) u89 89),Z3006,Z3006⟩,Z3885⟩⟩,⟨⟨⟨Z275,Z4198,Z275,Z275⟩,⟨Z1385,Z5063,Z1385,Z1385⟩,⟨Z2212,(R (R (R Z6501 u37 37) u89 89) u101 101),Z2212,Z2212⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7444,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z519,Z4388,Z519,Z519⟩,⟨(R u32 Z1573 32),Z5258,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2387 112),(R (R Z6771 u37 37) u101 101),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3514,(R Z7616 u83 83),Z3514,Z3514⟩⟩,⟨⟨Z748,Z4586,Z748,Z748⟩,⟨Z1796,Z5453,Z1796,Z1796⟩,⟨Z2833,Z6930,Z2833,Z2833⟩,⟨Z3760,(R (R Z7851 u55 55) u61 61),Z3760,Z3760⟩⟩,⟨⟨(R (R Z1142 u82 82) u85 85),Z4779,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R (R Z2027 u101 101) u111 111),Z5719,(R (R Z2027 u101 101) u111 111),(R (R Z2027 u101 101) u111 111)⟩,⟨(R Z3047 u115 115),(R Z7167 u55 55),(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4018⟩⟩,⟨⟨⟨Z309,Z4238,Z309,Z309⟩,⟨(R u32 Z1430 32),Z5110,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2241 u111 111),Z6574,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3337,(R (R Z7512 u82 82) u89 89),Z3337,Z3337⟩⟩,⟨⟨Z618,Z4446,Z618,Z618⟩,⟨(R u96 Z1605 96),Z5296,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2457 48),(R Z6799 u82 82),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3614,(R (R (R Z7706 u37 37) u89 89) u101 101),Z3614,Z3614⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4636,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1845,Z5493,Z1845,Z1845⟩,⟨Z2876,(R (R (R Z7015 u37 37) u61 61) u101 101),Z2876,Z2876⟩,Z3832⟩,⟨⟨(R u32 Z1209 32),(R Z4907 u76 76),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2064 112),(R Z5951 u61 61),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3094,(R (R Z7316 u55 55) u82 82),Z3094,Z3094⟩,(R Z4062 u76 76)⟩⟩⟩,⟨⟨⟨⟨Z159,Z4124,Z159,Z159⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z4951 u76 76),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2135 u73 73),(R (R Z6139 u37 37) u101 101),(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨(R (R Z3179 u54 54) u61 61),Z7356,(R (R Z3179 u54 54) u61 61),(R (R Z3179 u54 54) u61 61)⟩⟩,⟨⟨Z353,Z4292,Z353,Z353⟩,⟨(R (R Z1513 u85 85) u89 89),Z5163,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2302,(R Z6650 u61 61),Z2302,Z2302⟩,⟨Z3436,(R (R (R Z7544 u37 37) u82 82) u101 101),Z3436,Z3436⟩⟩,⟨⟨(R Z665 u73 73),Z4508,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1648 96),Z5368,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2628,(R (R Z6835 u55 55) u89 89),Z2628,Z2628⟩,⟨Z3658,(R (R (R Z7772 u37 37) u55 55) u101 101),Z3658,Z3658⟩⟩,⟨⟨Z1002,Z4698,Z1002,Z1002⟩,⟨Z1869,Z5624,Z1869,Z1869⟩,⟨Z2973,(R (R Z7091 u55 55) u82 82),Z2973,Z2973⟩,Z3873⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4164,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨Z1362,(R Z5001 u76 76),Z1362,Z1362⟩,⟨(R u74 Z2182 74),(R Z6374 u82 82),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3248,Z7386,Z3248,Z3248⟩⟩,⟨⟨Z401,Z4348,Z401,Z401⟩,⟨(R u32 Z1535 32),Z5217,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2359 48),(R (R Z6740 u37 37) u101 101),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3488,(R Z7595 u83 83),Z3488,Z3488⟩⟩,⟨⟨(R u74 Z714 74),Z4558,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5407,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R (R Z2678 u114 114) u115 115),Z6866,(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,⟨Z3708,(R (R Z7806 u37 37) u101 101),Z3708,Z3708⟩⟩,⟨⟨(R u53 (R u21 Z1052 21) 53),(R Z4741 u76 76),(R u53 (R u21 Z1052 21) 53),(R u53 (R u21 Z1052 21) 53)⟩,⟨Z1977,Z5685,Z1977,Z1977⟩,⟨(R (R Z3021 u51 51) u57 57),(R (R Z7137 u37 37) u101 101),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,Z3978⟩⟩,⟨⟨⟨Z283,Z4212,Z283,Z283⟩,⟨(R (R Z1408 u83 83) u89 89),Z5067,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2219,(R Z6525 u89 89),Z2219,Z2219⟩,⟨Z3317,(R (R Z7462 u37 37) u101 101),Z3317,Z3317⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4398,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1577 32),Z5262,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2399,Z6777,Z2399,Z2399⟩,⟨Z3540,(R (R Z7627 u55 55) u83 83),Z3540,Z3540⟩⟩,⟨⟨Z764,Z4600,Z764,Z764⟩,⟨(R (R Z1817 u67 67) u115 115),Z5463,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z6957 u82 82),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,Z3764⟩,⟨⟨(R u21 Z1160 21),Z4805,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2032 48),Z5733,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3054,(R Z7294 u83 83),Z3054,Z3054⟩,Z4028⟩⟩,⟨⟨⟨Z316,Z4250,Z316,Z316⟩,⟨(R u96 Z1444 96),Z5131,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2248 48),(R (R Z6602 u37 37) u101 101),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3352,(R (R Z7516 u82 82) u89 89),Z3352,Z3352⟩⟩,⟨⟨Z627,Z4462,Z627,Z627⟩,⟨Z1624,Z5305,Z1624,Z1624⟩,⟨(R u48 Z2464 48),(R (R Z6805 u61 61) u82 82),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3618,(R (R (R (R Z7711 u37 37) u61 61) u89 89) u101 101),Z3618,Z3618⟩⟩,⟨⟨Z897,Z4646,Z897,Z897⟩,⟨Z1850,Z5525,Z1850,Z1850⟩,⟨Z2891,Z7053,Z2891,Z2891⟩,Z3849⟩,⟨⟨(R u32 Z1216 32),(R Z4913 u76 76),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2071 112),(R Z5974 u82 82),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3103,(R Z7323 u83 83),Z3103,Z3103⟩,(R Z4070 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36210 ok36210)
