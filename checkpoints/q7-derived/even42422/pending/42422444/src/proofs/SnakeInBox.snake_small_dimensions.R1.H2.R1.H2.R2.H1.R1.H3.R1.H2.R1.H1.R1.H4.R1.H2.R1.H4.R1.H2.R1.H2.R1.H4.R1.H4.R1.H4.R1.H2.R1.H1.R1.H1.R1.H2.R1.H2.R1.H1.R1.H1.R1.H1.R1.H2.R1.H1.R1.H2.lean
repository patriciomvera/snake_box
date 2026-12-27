import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s19001 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1107974028146950152) (lf 548869) (lf 548869)) (node (lf 1515697) (lf 9002893895968383074326) (lf 1515697) (lf 1515697)) (lf 136355549880488) (lf 3162467)) (node (node (lf 100066162573463) (lf 1062958374515998790) (lf 100066162573463) (lf 100066162573463)) (node (lf 59928551661581) (lf 8707745999584586399782) (lf 59928551661581) (lf 59928551661581)) (lf 136905641074869) (lf 963849490866397200)) (node (node (lf 128104447402121) (lf 107756703039500) (lf 128104447402121) (lf 128104447402121)) (node (lf 16443416773) (lf 9224435001823744327762) (lf 16443416773) (lf 16443416773)) (lf 9445881521099197104318) (lf 139650460008515)) (node (node (lf 3825541145) (lf 1108015258624950284) (lf 3825541145) (lf 3825541145)) (lf 14832853205) (lf 3326245) (lf 8855256902879259574312))) (node (node (node (lf 9740205152083657170948) (lf 882794047717539862) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 117111747322053) (lf 1071964470836232218) (lf 117111747322053) (lf 117111747322053)) (lf 138554573168812) (lf 3309935)) (node (node (lf 51129237069837) (lf 1157560360003092588) (lf 51129237069837) (lf 51129237069837)) (node (lf 12322920488879339913230) (lf 1044950569250865202) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 17114783959) (lf 918820090991370268)) (node (node (lf 129754989985965) (lf 134148203429900) (lf 129754989985965) (lf 129754989985965)) (lf 118211661586583) (lf 3260675) (lf 1135039055815114819)) (node (node (lf 16778772667) (lf 137447141048334) (lf 16778772667) (lf 16778772667)) (lf 8523604055) (lf 3162419) (lf 1144016571477245996))) (node (node (node (lf 25840603766799) (lf 17247387684) (lf 25840603766799) (lf 25840603766799)) (node (lf 1646665) (lf 1071947978161569828) (lf 1646665) (lf 1646665)) (lf 131957436039342) (lf 3506553)) (node (node (lf 1318945) (lf 1044909887320064008) (lf 1318945) (lf 1318945)) (node (lf 14027448525) (lf 9076743947946906239044) (lf 14027448525) (lf 14027448525)) (lf 69827377979483) (lf 102265856221224)) (node (node (lf 3288702993) (lf 1071947978161569804) (lf 3288702993) (lf 3288702993)) (lf 8120901705) (lf 3211535) (lf 837764099160244252)) (node (node (lf 9298010295745849426076) (lf 1062957271447273486) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1056857) (lf 3342661) (lf 1117002671233892424))) (node (node (node (lf 12080873624) (lf 141301337702450) (lf 12080873624) (lf 12080873624)) (node (lf 128106595147913) (lf 1071964470836232228) (lf 128106595147913) (lf 128106595147913)) (lf 2023669) (lf 3408255)) (node (node (lf 1324087980348211239) (lf 1098953083654127624) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 14698586323) (lf 9076743949046417866822) (lf 14698586323) (lf 14698586323)) (lf 114852675792889672121417788) (lf 954858784151855150)) (node (node (lf 20535754803) (lf 1107993268392067084) (lf 20535754803) (lf 20535754803)) (lf 12765696389844770185298) (lf 3522841) (lf 9371720695450234617886)) (node (node (lf 516153) (lf 1099005860212703246) (lf 516153) (lf 516153)) (lf 9445732885817342951584) (lf 3293523) (lf 1144050657277231224)))) (node (node (node (node (lf 4630585349) (lf 10804822028) (lf 4630585349) (lf 4630585349)) (node (lf 2105521) (lf 8781541974282720559126) (lf 2105521) (lf 2105521)) (lf 1941613) (lf 3309923)) (node (node (lf 1253401) (lf 1157554860700041298) (lf 1253401) (lf 1253401)) (node (lf 15906513101) (lf 8781596026274342125606) (lf 15906513101) (lf 15906513101)) (lf 69827109511223) (lf 1134986279256612880)) (node (node (lf 19998818348) (lf 130849265795084) (lf 19998818348) (lf 19998818348)) (lf 47834326425623) (lf 1056889) (lf 1135019264605519939)) (node (node (lf 16711622839) (lf 82465788182542) (lf 16711622839) (lf 16711622839)) (lf 14832804045) (lf 3260711) (lf 9371846801737359360040))) (node (node (node (lf 109962438246537) (lf 1062938032812687382) (lf 109962438246537) (lf 109962438246537)) (node (lf 14228750533) (lf 1071965570347876378) (lf 14228750533) (lf 14228750533)) (lf 69826572574799) (lf 3482023)) (node (node (lf 1302559) (lf 1157560360137310318) (lf 1302559) (lf 1302559)) (node (lf 16040714439) (lf 1071986461069115442) (lf 16040714439) (lf 16040714439)) (lf 66528440393833) (lf 102265185132574)) (node (node (lf 3154436111) (lf 3355738124) (lf 3154436111) (lf 3154436111)) (lf 9076798002144061571270) (lf 3326211) (lf 837755302261784592)) (node (node (lf 8389107757) (lf 1071947978161569806) (lf 8389107757) (lf 8389107757)) (lf 14967070935) (lf 3326259) (lf 981886985025830958))) (node (node (node (lf 1216014783430656015) (lf 141302814277668) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 57730333745223) (lf 107756703334436) (lf 57730333745223) (lf 57730333745223)) (lf 111225898279995991998988336) (lf 3244411)) (node (node (lf 270353) (lf 74770146246664) (lf 270353) (lf 270353)) (node (lf 14027432137) (lf 9003074065242245660740) (lf 14027432137) (lf 14027432137)) (lf 17114833147) (lf 102266124656684)) (node (node (lf 11879702701) (lf 127550328553484) (lf 11879702701) (lf 11879702701)) (lf 14564384969) (lf 3440913) (lf 900822190525055004)) (node (node (lf 8523341871) (lf 1126007667169984526) (lf 8523341871) (lf 8523341871)) (lf 1827025) (lf 3342663) (lf 981897980947415118))) (node (node (node (lf 116560313417880) (lf 141303619682354) (lf 116560313417880) (lf 116560313417880)) (node (lf 119310502109321) (lf 1062958370958917668) (lf 119310502109321) (lf 119310502109321)) (lf 2023635) (lf 3539327)) (node (node (lf 100617059377319) (lf 9002893888271801679880) (lf 100617059377319) (lf 100617059377319)) (node (lf 64327672045651) (lf 9224434995226674561094) (lf 64327672045651) (lf 64327672045651)) (lf 9445872513900345000124) (lf 1135002771931029550)) (node (node (lf 1499191) (lf 1062958370958917644) (lf 1499191) (lf 1499191)) (lf 16846151899) (lf 3375389) (lf 900822190659272734)) (node (node (lf 499761) (lf 747680004066017302) (lf 499761) (lf 499761)) (lf 66528037642281) (lf 3424599) (lf 8855401035659521736776)))) (node (node (node (node (lf 1122313) (lf 134151224066060) (lf 1122313) (lf 1122313)) (node (lf 680003) (lf 3355738138) (lf 680003) (lf 680003)) (lf 68726792233005) (lf 3342697)) (node (node (lf 10330573028833030774792) (lf 1126015366369067090) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 130306960629957) (lf 945863679390810162) (lf 130306960629957) (lf 130306960629957)) (lf 1684412239320891446) (lf 102264782479384)) (node (node (lf 1417261) (lf 82466727706636) (lf 1417261) (lf 1417261)) (lf 135804250415315) (lf 2105593) (lf 1080977167783411779)) (node (node (lf 12416524441) (lf 3355738126) (lf 12416524441) (lf 12416524441)) (lf 14832738461) (lf 3162411) (lf 9372062974519473537064))) (node (node (node (lf 24740152582149) (lf 10804822042) (lf 24740152582149) (lf 24740152582149)) (node (lf 1468216364308684866) (lf 1099008059235991578) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 1648379043718479918) (lf 3228023)) (node (node (lf 34636696870927) (lf 1157562559563251828) (lf 34636696870927) (lf 34636696870927)) (node (lf 5436465225) (lf 8781541999571487998020) (lf 5436465225) (lf 5436465225)) (lf 113643749955258445145505848) (lf 963857187447791646)) (node (node (lf 91277957943850287122137102) (lf 127550328438796) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 9076798001593970114710) (lf 3482023) (lf 7527055287578597376016)) (node (node (lf 12685107357) (lf 127550328553486) (lf 12685107357) (lf 12685107357)) (lf 14967038159) (lf 3440961) (lf 1144016572014116916))) (node (node (node (lf 82209907429036952849072140) (lf 141303619682340) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 99135754527527676485861384) (lf 129749620244516) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 132507192107217) (lf 3391869)) (node (node (lf 1319057) (lf 882780298319003656) (lf 1319057) (lf 1319057)) (node (lf 14027399313) (lf 9076870048736472842308) (lf 14027399313) (lf 14027399313)) (lf 1144052860663316666) (lf 1080958476085649452)) (node (node (lf 11879686313) (lf 135247849472012) (lf 11879686313) (lf 11879686313)) (lf 16711885001) (lf 3211543) (lf 963872585308356636)) (node (node (lf 12819325087) (lf 1071965570347876366) (lf 12819325087) (lf 12819325087)) (lf 1810641) (lf 3391821) (lf 1080983769819512922))) (node (node (node (lf 47832447000599) (lf 891820487016497220) (lf 47832447000599) (lf 47832447000599)) (node (lf 8560262142083443769480) (lf 1108000964973576228) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 68727597867093) (lf 774698305241579536)) (node (node (lf 1384489) (lf 8707809033486695284744) (lf 1384489) (lf 1384489)) (node (lf 119311307530437) (lf 8707908153360427843666) (lf 119311307530437) (lf 119311307530437)) (lf 69827243729007) (lf 112162668904515)) (node (node (lf 65424633159703) (lf 1062964968028782604) (lf 65424633159703) (lf 65424633159703)) (lf 6241869909) (lf 3490077) (lf 963872585442574366)) (node (node (lf 1564861) (lf 1107967979624366102) (lf 1564861) (lf 1564861)) (lf 1621361844068098088) (lf 3318163) (lf 9150666042126304673878)))) (node (node (node (node (lf 40133852274697) (lf 129753177489422) (lf 40133852274697) (lf 40133852274697)) (node (lf 11953868503918762827842) (lf 137447141163034) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 139104396091565) (lf 3342701)) (node (node (lf 50029859676187) (lf 1126027460996972648) (lf 50029859676187) (lf 50029859676187)) (node (lf 61028197523471) (lf 945864778902454322) (lf 61028197523471) (lf 61028197523471)) (lf 16712130743) (lf 1143997876692082712)) (node (node (lf 59926403915789) (lf 3355656204) (lf 59926403915789) (lf 59926403915789)) (lf 122609976631495) (lf 3195139) (lf 1080980466318344259)) (node (node (lf 137451705696443) (lf 129749620129806) (lf 137451705696443) (lf 137451705696443)) (lf 6376087631) (lf 3309867) (lf 9297969755648862617644))) (node (node (node (lf 24740957888517) (lf 141303216979994) (lf 24740957888517) (lf 24740957888517)) (node (lf 117661570236615) (lf 891803990382395428) (lf 117661570236615) (lf 117661570236615)) (lf 132507191861423) (lf 3408249)) (node (node (lf 104464343359638) (lf 74770146230280) (lf 104464343359638) (lf 104464343359638)) (node (lf 5436448785) (lf 8560235113882099269700) (lf 5436448785) (lf 5436448785)) (lf 9445854497302812229816) (lf 1134993975838007326)) (node (node (lf 130853696299174) (lf 137447141048332) (lf 130853696299174) (lf 130853696299174)) (lf 5973401625) (lf 3211529) (lf 837756402310299672)) (node (node (lf 16980091061) (lf 135247849472014) (lf 16980091061) (lf 16980091061)) (lf 17114587295) (lf 3547567) (lf 9150666024534118629430))) (node (node (node (lf 114359947894920) (lf 1125991177113255974) (lf 114359947894920) (lf 114359947894920)) (node (lf 110514274869385) (lf 137447141163044) (lf 110514274869385) (lf 110514274869385)) (lf 9445818464107210014928) (lf 3506557)) (node (node (lf 1315075283132653572) (lf 7748380183268449107976) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 1522266157712302146) (lf 8560235114981610897478) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 68727732019261) (lf 102266258874414)) (node (node (lf 16174686377) (lf 1044942872669356044) (lf 16174686377) (lf 16174686377)) (lf 51133398278171) (lf 3408153) (lf 1135009371148746780)) (node (node (lf 12819226783) (lf 1071972167417741326) (lf 12819226783) (lf 12819226783)) (lf 2105561) (lf 3490127) (lf 1117024661466447984))) (node (node (node (lf 1252047979033116695) (lf 1157540566109143108) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1794253) (lf 1044926379994791974) (lf 1794253) (lf 1794253)) (lf 16980549845) (lf 900799095143686160)) (node (node (lf 57727112224777) (lf 1744945164) (lf 57727112224777) (lf 57727112224777)) (node (lf 134704738771141) (lf 9224416987425234813010) (lf 134704738771141) (lf 134704738771141)) (lf 140204578889967) (lf 119859250413635)) (node (node (lf 1107989974287311014) (lf 1126015363751493644) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 6241820749) (lf 3195173) (lf 1135009371282964510)) (node (node (lf 1548473) (lf 7305793441184017317910) (lf 1548473) (lf 1548473)) (lf 136905372803241) (lf 3473761) (lf 141296371384328))))) (node (node (node (node (node (lf 17314627588) (lf 1125988426656464904) (lf 17314627588) (lf 17314627588)) (node (lf 1515681) (lf 9076680872263355498518) (lf 1515681) (lf 1515681)) (lf 131957033337000) (lf 3195235)) (node (node (lf 117658348617879) (lf 1157554859894734918) (lf 117658348617879) (lf 117658348617879)) (node (lf 12249124504285802504260) (lf 8781532975879558823974) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 1135043461982617780) (lf 981863889644314640)) (node (node (lf 1044931881915957384) (lf 108856348885004) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 9003002018649834406084) (lf 9003083080138081812562) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9445881518900173848766) (lf 1144024264971190339)) (node (node (lf 8120639513) (lf 1126029657402867724) (lf 8120639513) (lf 8120639513)) (lf 14832853197) (lf 3162407) (lf 9150404808059149271080))) (node (node (node (lf 110512261177481) (lf 882787998994300950) (lf 110512261177481) (lf 110512261177481)) (node (lf 116561924391109) (lf 1098986069003108378) (lf 116561924391109) (lf 116561924391109)) (lf 131957301805228) (lf 3342703)) (node (node (lf 10478164998020239958028) (lf 1126029660020228204) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 14027448519) (lf 1062964968028782642) (lf 14027448519) (lf 14027448519)) (lf 140204310192311) (lf 774706001822973982)) (node (node (lf 15839232173) (lf 135247849275404) (lf 15839232173) (lf 15839232173)) (lf 135804653068487) (lf 3285391) (lf 1144046255204073539)) (node (node (lf 4094074909) (lf 91262820859918) (lf 4094074909) (lf 4094074909)) (lf 6376054815) (lf 3195187) (lf 9150548925446248644652))) (node (node (node (lf 43432789811215) (lf 107762944606244) (lf 43432789811215) (lf 43432789811215)) (node (lf 57729259987013) (lf 1098969576328445988) (lf 57729259987013) (lf 57729259987013)) (lf 139654017433774) (lf 3539321)) (node (node (lf 270367) (lf 1098953083653816328) (lf 270367) (lf 270367)) (node (lf 14027448521) (lf 9224317900536851087428) (lf 14027448521) (lf 14027448521)) (lf 207816154382459) (lf 1080956277062393896)) (node (node (lf 3288670225) (lf 107756703334412) (lf 3288670225) (lf 3288670225)) (lf 5973286937) (lf 3244303) (lf 837765198671888412)) (node (node (lf 4228309023) (lf 1071964470836232206) (lf 4228309023) (lf 4228309023)) (lf 106390194915959185433296928) (lf 3211591) (lf 1135017069743407176))) (node (node (node (lf 14228357272) (lf 141302814277682) (lf 14228357272) (lf 14228357272)) (node (lf 128107132035269) (lf 1107993268392067108) (lf 128107132035269) (lf 128107132035269)) (lf 2056437) (lf 3441023)) (node (node (lf 161631296618535) (lf 7305793433487435923464) (lf 161631296618535) (lf 161631296618535)) (node (lf 14698602707) (lf 9224317901636362715206) (lf 14698602707) (lf 14698602707)) (lf 114852675792886373586534460) (lf 963865983540813870)) (node (node (lf 1482805) (lf 1126007667169984524) (lf 1482805) (lf 1482805)) (lf 14832853203) (lf 3244315) (lf 837765198806106142)) (node (node (lf 516145) (lf 1108013059601661966) (lf 516145) (lf 516145)) (lf 2900034) (lf 3342675) (lf 1144052856300486780)))) (node (node (node (node (lf 2483134469) (lf 17247272972) (lf 2483134469) (lf 2483134469)) (node (lf 9445588753034933305504) (lf 9224263832052555104278) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 68727060930637) (lf 3342691)) (node (node (lf 10330428900450345598984) (lf 1157555960211685458) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 14832738501) (lf 8781695105466144456742) (lf 14832738501) (lf 14832738501)) (lf 66528440148023) (lf 1143993478645571600)) (node (node (lf 19998818348) (lf 134148203331596) (lf 19998818348) (lf 19998818348)) (lf 103366625961301253300994070) (lf 1056881) (lf 1144026463994478659)) (node (node (lf 12416622761) (lf 882787994900283406) (lf 12416622761) (lf 12416622761)) (lf 16980353237) (lf 3309863) (lf 8855401018067335692328))) (node (node (node (lf 109962438312073) (lf 1071945232067444758) (lf 109962438312073) (lf 109962438312073)) (node (lf 1630279) (lf 1098987168514752538) (lf 1630279) (lf 1630279)) (lf 69826572574767) (lf 3506545)) (node (node (lf 17044242358287) (lf 1126030759531855982) (lf 17044242358287) (lf 17044242358287)) (node (lf 16040845519) (lf 7748524331441874059332) (lf 16040845519) (lf 16040845519)) (lf 66528440393817) (lf 918821190502998046)) (node (node (lf 7449468967) (lf 107756703219724) (lf 7449468967) (lf 7449468967)) (lf 9076798002144061571222) (lf 3350935) (lf 837756401773428752)) (node (node (lf 8389107741) (lf 107756703334414) (lf 8389107741) (lf 8389107741)) (lf 14967070927) (lf 3350935) (lf 1135009372356706350))) (node (node (node (lf 1216014783430770703) (lf 141303082745892) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 99135754527527676485877828) (lf 108856349179940) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 111225898279995991730552880) (lf 3277179)) (node (node (lf 1319071) (lf 945830694041534472) (lf 1319071) (lf 1319071)) (node (lf 16174948557) (lf 9076861041537218084932) (lf 16174948557) (lf 16174948557)) (lf 16980599003) (lf 918828887084392492)) (node (node (lf 11879702697) (lf 129749620244492) (lf 11879702697) (lf 11879702697)) (lf 16711885015) (lf 3457297) (lf 918836589034569756)) (node (node (lf 8523341855) (lf 945864778902454286) (lf 8523341855) (lf 8523341855)) (lf 2105567) (lf 3424585) (lf 1135020368278290510))) (node (node (node (lf 1237015) (lf 141303753916466) (lf 1237015) (lf 1237015)) (node (lf 128106595131529) (lf 1107994367903711268) (lf 128106595131529) (lf 128106595131529)) (lf 2056403) (lf 702640711203520528)) (node (node (lf 11678318759) (lf 9224254817156718952456) (lf 11678318759) (lf 11678318759)) (node (lf 64327135158341) (lf 9003083073541012045894) (lf 64327135158341) (lf 64327135158341)) (lf 9445872513899808129212) (lf 1144009971319988270)) (node (node (lf 30239992635415) (lf 1098987168514752524) (lf 30239992635415) (lf 30239992635415)) (lf 16846119123) (lf 3391773) (lf 918836589168787486)) (node (node (lf 466993) (lf 82466727821334) (lf 466993) (lf 466993)) (lf 62129453998121) (lf 3473751) (lf 9150548940839411433544)))) (node (node (node (node (lf 13745036271621) (lf 141304022384652) (lf 13745036271621) (lf 13745036271621)) (node (lf 1613893) (lf 107756703219738) (lf 1613893) (lf 1613893)) (lf 1639371844329504812) (lf 3178861)) (node (node (lf 10268893321) (lf 1157562557281550418) (lf 10268893321) (lf 10268893321)) (node (lf 1062970472298815684) (lf 1062957271447273522) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 1684415537855774774) (lf 927825091357073432)) (node (node (lf 3020201997) (lf 945838390622994444) (lf 3020201997) (lf 3020201997)) (lf 119311441748119) (lf 2105585) (lf 1117005965339246659)) (node (node (lf 16711622825) (lf 107756703219726) (lf 16711622825) (lf 16711622825)) (lf 16980353181) (lf 3195179) (lf 7527082324569524437036))) (node (node (node (lf 24740957921293) (lf 107762944606234) (lf 24740957921293) (lf 24740957921293)) (node (lf 1468220762355195970) (lf 1108019656671526938) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 1648386740299874350) (lf 3252619)) (node (node (lf 52228882915343) (lf 1157562559697469558) (lf 52228882915343) (lf 52228882915343)) (node (lf 5436465169) (lf 9002902928456405270596) (lf 5436465169) (lf 5436465169)) (lf 113643749955257345633878072) (lf 981871586225709086)) (node (node (lf 131404458746023) (lf 130849265975308) (lf 131404458746023) (lf 131404458746023)) (lf 1777753) (lf 3514795) (lf 981886983012565008)) (node (node (lf 16980091067) (lf 129749620244494) (lf 16980091067) (lf 16980091067)) (lf 17114587351) (lf 3473729) (lf 981886985562701878))) (node (node (node (lf 82209907429036952849072136) (lf 141303753916452) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 114912455614661) (lf 130849266090020) (lf 114912455614661) (lf 114912455614661)) (lf 132507192107185) (lf 3416479)) (node (node (lf 24741763391493) (lf 945830694041714696) (lf 24741763391493) (lf 24741763391493)) (node (lf 16174948497) (lf 9224444001326417690692) (lf 16174948497) (lf 16174948497)) (lf 2072701) (lf 1116987273641484332)) (node (node (lf 11879686289) (lf 137447141163020) (lf 11879686289) (lf 11879686289)) (lf 14564270233) (lf 3277079) (lf 981886983817871388)) (node (node (lf 12819292335) (lf 1126008766681628686) (lf 12819292335) (lf 12819292335)) (lf 2105565) (lf 3457357) (lf 1117012566838542426))) (node (node (node (lf 47832447049751) (lf 945863679390810145) (lf 47832447049751) (lf 47832447049751)) (node (lf 8560262142083443753096) (lf 1126015363751493668) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 68727597867061) (lf 783705504496336912)) (node (node (lf 22542605918217) (lf 8781596009781667708936) (lf 22542605918217) (lf 22542605918217)) (node (lf 14564368595) (lf 8781695129655400267858) (lf 14564368595) (lf 14564368595)) (lf 115457138711704186634616894) (lf 113262180548675)) (node (node (lf 135802102669479) (lf 1071972167417741324) (lf 135802102669479) (lf 135802102669479)) (lf 6241869901) (lf 3359007) (lf 981886983952089118)) (node (node (lf 1564849) (lf 1062931982679687190) (lf 1564849) (lf 1564849)) (lf 1621357445551554600) (lf 3375457) (lf 134151224172660)))) (node (node (node (node (lf 40134926016521) (lf 134151224066062) (lf 40134926016521) (lf 40134926016521)) (node (lf 11953832472922519257092) (lf 891820483057057818) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 132507057627309) (lf 3211631)) (node (node (lf 155037179559963) (lf 1157562558757945448) (lf 155037179559963) (lf 155037179559963)) (node (lf 12322920488879407095878) (lf 1062958370958917682) (lf 12322920488879407095878) (lf 12322920488879407095878)) (lf 140204444672215) (lf 774704902311346204)) (node (node (lf 12617908397) (lf 107756703137804) (lf 12617908397) (lf 12617908397)) (lf 135804653068499) (lf 3219847) (lf 1080983764853276739)) (node (node (lf 137451705696443) (lf 130849265975310) (lf 137451705696443) (lf 137451705696443)) (lf 8523604059) (lf 3326251) (lf 918836590108311596))) (node (node (node (lf 42334217805837) (lf 141303753916442) (lf 42334217805837) (lf 42334217805837)) (node (lf 13826064583) (lf 945847186716147748) (lf 13826064583) (lf 13826064583)) (lf 140203773255855) (lf 3424633)) (node (node (lf 122056529404054) (lf 882780298318807048) (lf 122056529404054) (lf 122056529404054)) (node (lf 7583965257) (lf 8707809066472044118084) (lf 7583965257) (lf 7583965257)) (lf 9445854497302006923448) (lf 1144001175226966046)) (node (node (lf 130854635831471) (lf 91262820859916) (lf 130854635831471) (lf 130854635831471)) (lf 5973385289) (lf 3178765) (lf 981886983549435928)) (node (node (lf 12684992669) (lf 891820483057057806) (lf 12684992669) (lf 12684992669)) (lf 778321) (lf 3178821) (lf 918844287629230152))) (node (node (node (lf 114361021759633) (lf 1157562554328760358) (lf 114361021759633) (lf 114361021759633)) (node (lf 128107132035271) (lf 891820483057057828) (lf 128107132035271) (lf 128107132035271)) (lf 9445818464107209818288) (lf 3539325)) (node (node (lf 1315079681179164676) (lf 882780298319118344) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 1522266157846519874) (lf 8707809067571555745862) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 68727329366077) (lf 900815587818102830)) (node (node (lf 16174686353) (lf 1062957271447273484) (lf 16174686353) (lf 16174686353)) (lf 67626206978075) (lf 3424537) (lf 1144016570403504156)) (node (node (lf 17114325167) (lf 1108000964973576206) (lf 17114325167) (lf 17114325167)) (lf 1777825) (lf 3195219) (lf 1135039059975962736))) (node (node (node (lf 118208171548823) (lf 1157559257807093828) (lf 118208171548823) (lf 118208171548823)) (node (lf 1794255) (lf 1071947978161668134) (lf 1794255) (lf 1794255)) (lf 16980549813) (lf 918813493921603600)) (node (node (lf 89464347826477860678582280) (lf 2416033804) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14564368581) (lf 8781713144053909782610) (lf 14564368581) (lf 14564368581)) (lf 140204578824415) (lf 131953878499395)) (node (node (lf 1107989974287310998) (lf 1062977062656868364) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 6241820701) (lf 3227941) (lf 1144016570537721886)) (node (node (lf 1548465) (lf 7748515298953851863062) (lf 1548465) (lf 1548465)) (lf 132506789159081) (lf 3490145) (lf 1071945231127920648))))) (node (node (node (node (node (lf 872488965) (lf 1157562552315494408) (lf 872488965) (lf 872488965)) (node (lf 2105529) (lf 9224254824853300346902) (lf 2105529) (lf 2105529)) (lf 136355079848104) (lf 3228003)) (node (node (lf 117659959230615) (lf 1157562556476244038) (lf 117659959230615) (lf 117659959230615)) (node (lf 12249124504285802504204) (lf 7748524314949199642662) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 2023543) (lf 1080943082922860560)) (node (node (lf 1044936279962468488) (lf 115454223958028) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1761367) (lf 9076870056433054236754) (lf 1761367) (lf 1761367)) (lf 1056895) (lf 1080976068271767619)) (node (node (lf 12416639157) (lf 1108019656671526924) (lf 12416639157) (lf 12416639157)) (lf 16980353243) (lf 3211559) (lf 981886984623177768))) (node (node (node (lf 92369178460297) (lf 1044923634303172630) (lf 92369178460297) (lf 92369178460297)) (node (lf 13691846853) (lf 1107993268392067098) (lf 13691846853) (lf 13691846853)) (lf 138554371571884) (lf 3408241)) (node (node (lf 14832607389) (lf 1157562559026380908) (lf 14832607389) (lf 14832607389)) (node (lf 16040730831) (lf 1071972167417741362) (lf 16040730831) (lf 16040730831)) (lf 1144050661371592886) (lf 783713201077731358)) (node (node (lf 129754989985965) (lf 137447140966412) (lf 129754989985965) (lf 129754989985965)) (lf 122609976533143) (lf 3293443) (lf 1144050653250650179)) (node (node (lf 8389107765) (lf 882796790993436686) (lf 8389107765) (lf 8389107765)) (lf 6375989279) (lf 3277107) (lf 9371909854331165917228))) (node (node (node (lf 43433863553039) (lf 141300532297764) (lf 43433863553039) (lf 43433863553039)) (node (lf 40136939708425) (lf 1107976775717404708) (lf 40136939708425) (lf 40136939708425)) (lf 1974385) (lf 3187075)) (node (node (lf 270365) (lf 1107960283042775048) (lf 270365) (lf 270365)) (node (lf 16174948559) (lf 9224416979728653418564) (lf 16174948559) (lf 16174948559)) (lf 207816020156506) (lf 1144006672785104936)) (node (node (lf 7583703081) (lf 108856349179916) (lf 7583703081) (lf 7583703081)) (lf 8120901657) (lf 3260687) (lf 837768497206820892)) (node (node (lf 8523341879) (lf 1098986069003108366) (lf 8523341879) (lf 8523341879)) (lf 1827037) (lf 3227975) (lf 1144024268998164552))) (node (node (node (lf 14228553880) (lf 141303082745906) (lf 14228553880) (lf 14228553880)) (node (lf 114912455598217) (lf 1126007667169984548) (lf 114912455598217) (lf 114912455598217)) (lf 2007251) (lf 3473791)) (node (node (lf 161631833489447) (lf 7748515291257270468616) (lf 161631833489447) (lf 161631833489447)) (node (lf 119861130461395) (lf 8781713137456840015942) (lf 119861130461395) (lf 119861130461395)) (lf 139104664527037) (lf 981880382318731310)) (node (node (lf 64324987412517) (lf 945864778902454284) (lf 64324987412517) (lf 64324987412517)) (lf 16846135515) (lf 3277083) (lf 837768497341038622)) (node (node (lf 1056831) (lf 1108016358136594446) (lf 1056831) (lf 1056831)) (lf 1908841) (lf 3391829) (lf 8855392028460266979400)))) (node (node (node (node (lf 4630618117) (lf 107762944606220) (lf 4630618117) (lf 4630618117)) (node (lf 565315) (lf 8707809041183276679190) (lf 565315) (lf 565315)) (lf 68727060930605) (lf 3178857)) (node (node (lf 10330573028833030774806) (lf 1157559258746617938) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 15906480325) (lf 9003083055948826001446) (lf 15906480325) (lf 15906480325)) (lf 69826975031351) (lf 711652308504789016)) (node (node (lf 2441260) (lf 135247849177100) (lf 2441260) (lf 2441260)) (lf 103367511432038939215151126) (lf 2105599) (lf 963883575726948419)) (node (node (lf 12416622745) (lf 2416132110) (lf 12416622745) (lf 12416622745)) (lf 14832803997) (lf 3326247) (lf 9150548923247225389096))) (node (node (node (lf 900812294652559497) (lf 1098966829831716886) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 47834058006599) (lf 1062964968028782618) (lf 47834058006599) (lf 47834058006599)) (lf 62129856700463) (lf 3539313)) (node (node (lf 34636696870935) (lf 1157562559160598638) (lf 34636696870935) (lf 34636696870935)) (node (lf 131406606491847) (lf 8560181070686570725444) (lf 131406606491847) (lf 131406606491847)) (lf 66528440393785) (lf 927828389891956766)) (node (node (lf 7449468943) (lf 108856349065228) (lf 7449468943) (lf 7449468943)) (lf 9076770979996205891734) (lf 3416479) (lf 7526983229984559317008)) (node (node (lf 12685107381) (lf 108856349179918) (lf 12685107381) (lf 12685107381)) (lf 17114587355) (lf 3375425) (lf 1144016571611463726))) (node (node (node (lf 9346855575561) (lf 141303216980004) (lf 9346855575561) (lf 9346855575561)) (node (lf 99135164195684672269221896) (lf 115454224252964) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 111225898279994892218925104) (lf 3309947)) (node (node (lf 1319069) (lf 1062924286097997832) (lf 1319069) (lf 1319069)) (node (lf 14027432081) (lf 9224434994127162933316) (lf 14027432081) (lf 14027432081)) (lf 17114816731) (lf 927836086473351212)) (node (node (lf 11879702673) (lf 130849266089996) (lf 11879702673) (lf 11879702673)) (lf 14564384921) (lf 3490065) (lf 927843788289327132)) (node (node (lf 12819325111) (lf 1044943972181000206) (lf 12819325111) (lf 12819325111)) (lf 1826977) (lf 3457353) (lf 981901279482298452))) (node (node (node (lf 30238650343447) (lf 141304022384690) (lf 30238650343447) (lf 30238650343447)) (node (lf 8560262142083443769540) (lf 1062964968028782628) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 137455464251602) (lf 711647910458277904)) (node (node (lf 12215189671) (lf 7748524298456525225992) (lf 12215189671) (lf 12215189671)) (node (lf 12544200349672429731908) (lf 9224444002425929318470) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 9445872510601273245884) (lf 102266795745334)) (node (node (lf 65424633258023) (lf 1126008766681628684) (lf 65424633258023) (lf 65424633258023)) (lf 1126021967399051474) (lf 3440925) (lf 927843788423544862)) (node (node (lf 1056825) (lf 882787994900398102) (lf 1056825) (lf 1056825)) (lf 66527500509225) (lf 3539287) (lf 9372026963314640552008)))) (node (node (node (node (lf 40133315338245) (lf 107762944606222) (lf 40133315338245) (lf 40133315338245)) (node (lf 46734412161093) (lf 115454224138266) (lf 46734412161093) (lf 46734412161093)) (lf 1639378441399271468) (lf 3244397)) (node (node (lf 14563877001) (lf 1157559260223012968) (lf 14563877001) (lf 14563877001)) (node (lf 1695823) (lf 1071964470836232242) (lf 1695823) (lf 1695823)) (lf 17114800375) (lf 1080947480969371672)) (node (node (lf 7315234853) (lf 1125982378402168844) (lf 7315234853) (lf 7315234853)) (lf 135804250415303) (lf 3162371) (lf 1135020364117164099)) (node (node (lf 16711622809) (lf 108856349065230) (lf 16711622809) (lf 16711622809)) (lf 1826911) (lf 3244331) (lf 8855247897879028072492))) (node (node (node (lf 42333143965709) (lf 129753177489434) (lf 42333143965709) (lf 42333143965709)) (node (lf 1468220762757849154) (lf 91262820859940) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 140203907735759) (lf 3277175)) (node (node (lf 52231030431771) (lf 74767730311176) (lf 52231030431771) (lf 52231030431771)) (node (lf 5436448841) (lf 9076689904751377694788) (lf 5436448841) (lf 5436448841)) (lf 136905775554793) (lf 1080950779504255006)) (node (node (lf 104465417232550) (lf 134148203511820) (lf 104465417232550) (lf 104465417232550)) (lf 5973401685) (lf 3547567) (lf 7600977371862391160848)) (node (node (lf 12685058221) (lf 130849266089998) (lf 12685058221) (lf 12685058221)) (lf 14967038111) (lf 3506497) (lf 8855337975369133785142))) (node (node (node (lf 82209907429036952849055752) (lf 137449758998564) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 119310502125765) (lf 134148203626532) (lf 119310502125765) (lf 119310502125765)) (lf 132507191877809) (lf 3441021)) (node (node (lf 29140078338053) (lf 1071931485487136776) (lf 29140078338053) (lf 29140078338053)) (node (lf 1728595) (lf 9224471022924181962820) (lf 1728595) (lf 1728595)) (lf 68727732084845) (lf 1135001672419401772)) (node (node (lf 16174686381) (lf 891820483057057804) (lf 16174686381) (lf 16174686381)) (lf 16711884953) (lf 3293463) (lf 1080966175620202524)) (node (node (lf 12819292319) (lf 1044950569250865166) (lf 12819292319) (lf 12819292319)) (lf 1810593) (lf 3359055) (lf 1135026965348057178))) (node (node (node (lf 1252047977422454807) (lf 945863684692525124) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 14698537165) (lf 1108016358136594468) (lf 14698537165) (lf 14698537165)) (lf 66528305913909) (lf 810727102260609040)) (node (node (lf 57727112241189) (lf 9076743914961557405704) (lf 57727112241189) (lf 57727112241189)) (node (lf 121510330785989) (lf 9003056058540317540434) (lf 121510330785989) (lf 121510330785989)) (lf 115457138711704186097745982) (lf 116560715481155)) (node (node (lf 135802505322663) (lf 1098993765584617484) (lf 135802505322663) (lf 135802505322663)) (lf 8389369947) (lf 3490079) (lf 1080966175754420254)) (node (node (lf 1564833) (lf 1098960780235522070) (lf 1564833) (lf 1564833)) (lf 1621361843598065704) (lf 3408225) (lf 137449759055994)))) (node (node (node (node (lf 40134926082057) (lf 135250735710222) (lf 40134926082057) (lf 40134926082057)) (node (lf 11953868501719538221060) (lf 945863679390810138) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 139104127393965) (lf 3244399)) (node (node (lf 1286173) (lf 1157555961956515948) (lf 1286173) (lf 1286173)) (node (lf 12322848423588720590862) (lf 1071965570347876402) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 140204444672183) (lf 783712101566103580)) (node (node (lf 129754989985965) (lf 115454224056332) (lf 129754989985965) (lf 129754989985965)) (lf 122609976631447) (lf 3227907) (lf 1144034160575987779)) (node (node (lf 137451705696443) (lf 134148203511822) (lf 137451705696443) (lf 137451705696443)) (lf 6376087583) (lf 3457327) (lf 981886984891613228))) (node (node (node (lf 9887797121270329483268) (lf 141298384551972) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 14362935495) (lf 1044926379994693668) (lf 14362935495) (lf 14362935495)) (lf 139654084813006) (lf 3449251)) (node (node (lf 999903581619609750) (lf 891787497707765768) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 5436416017) (lf 8781596042767016542276) (lf 5436416017) (lf 5436416017)) (lf 9445854496202495295672) (lf 774711499381112872)) (node (node (lf 130854635823270) (lf 882796790993436684) (lf 130854635823270) (lf 130854635823270)) (lf 8120901717) (lf 3244301) (lf 837756402578735132)) (node (node (lf 16980091053) (lf 945863679390810126) (lf 16980091053) (lf 16980091053)) (lf 761945) (lf 3227973) (lf 981894682412531784))) (node (node (node (lf 936845490254913672) (lf 107762944606258) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 114912455614601) (lf 945863679390810148) (lf 114912455614601) (lf 114912455614601)) (lf 9445818464106941382832) (lf 3359103)) (node (node (lf 1315079681447600132) (lf 945830694041829384) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 120410953392339) (lf 8781596043866528170054) (lf 120410953392339) (lf 120410953392339)) (lf 114852675792889672658419804) (lf 918829986596020270)) (node (node (lf 168228903354419) (lf 1071964470836232204) (lf 168228903354419) (lf 168228903354419)) (lf 67626341195803) (lf 3473689) (lf 837761900271173662)) (node (node (lf 17114325151) (lf 1126015363751493646) (lf 17114325151) (lf 17114325151)) (lf 2105553) (lf 3227987) (lf 1144046259230720112))) (node (node (node (lf 118209782161559) (lf 1157562556342026308) (lf 118209782161559) (lf 118209782161559)) (node (lf 14631420108) (lf 7305793449980110340134) (lf 14631420108) (lf 14631420108)) (lf 139104933028053) (lf 927820693310562320)) (node (node (lf 97318121824393) (lf 91262015356940) (lf 97318121824393) (lf 97318121824393)) (node (lf 134705007206597) (lf 9003074072938827055186) (lf 134705007206597) (lf 134705007206597)) (lf 9445881521099734106334) (lf 136351925076035)) (node (node (lf 3825655833) (lf 1108013059601661964) (lf 3825655833) (lf 3825655833)) (lf 6241755165) (lf 3260709) (lf 7600977379558972555294)) (node (node (lf 1548449) (lf 8707745990788493377558) (lf 1548449) (lf 1548449)) (lf 136904835670185) (lf 3514795) (lf 1098966828892192776))))) (node (node (node (node (node (lf 2483101701) (lf 10804740108) (lf 2483101701) (lf 2483101701)) (node (lf 1450145) (lf 8707754997987748134934) (lf 1450145) (lf 1450145)) (lf 1117024664621220008) (lf 3260771)) (node (node (lf 963870386419859607) (lf 1157552661676752978) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 14027432133) (lf 8707809049979369701414) (lf 14027432133) (lf 14027432133)) (lf 69827109511255) (lf 1116971880478695440)) (node (node (lf 1044936280432255112) (lf 129749619949580) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 65426781003847) (lf 9224444009022999085138) (lf 65426781003847) (lf 65426781003847)) (lf 1056893) (lf 1117004865827602499)) (node (node (lf 12416639129) (lf 1126034055449444364) (lf 12416639129) (lf 12416639129)) (lf 14832853149) (lf 3227943) (lf 7896107275837910876200))) (node (node (node (lf 109961364504713) (lf 1157552657650221078) (lf 109961364504713) (lf 109961364504713)) (node (lf 14228717765) (lf 1126007667169984538) (lf 14228717765) (lf 14228717765)) (lf 1957999) (lf 3457393)) (node (node (lf 120958896832669) (lf 1157559260625666158) (lf 120958896832669) (lf 120958896832669)) (node (lf 14966972615) (lf 1071984262045827122) (lf 14966972615) (lf 14966972615)) (lf 2039929) (lf 810734798842003486)) (node (node (lf 1433647) (lf 91262015537164) (lf 1433647) (lf 1433647)) (lf 135804116066455) (lf 3318163) (lf 1144052852273938499)) (node (node (lf 4094009373) (lf 945847186716147726) (lf 4094009373) (lf 4094009373)) (lf 8523603999) (lf 3309875) (lf 9150666019036560490540))) (node (node (node (lf 43433863667727) (lf 141301337702436) (lf 43433863667727) (lf 43433863667727)) (node (lf 57729796874311) (lf 1125991174495322148) (lf 57729796874311) (lf 57729796874311)) (lf 62129856946281) (lf 3219847)) (node (node (lf 270361) (lf 74769206722568) (lf 270361) (lf 270361)) (node (lf 14027448465) (lf 8781713136357328388164) (lf 14027448465) (lf 14027448465)) (lf 207816154374234) (lf 783720897659125804)) (node (node (lf 7583703057) (lf 115454224252940) (lf 7583703057) (lf 7583703057)) (lf 14564384981) (lf 3293455) (lf 837769596718465052)) (node (node (lf 4228243487) (lf 1107993268392067086) (lf 4228243487) (lf 4228243487)) (lf 1827033) (lf 3293511) (lf 981896881435787340))) (node (node (node (lf 14228553884) (lf 141303216980018) (lf 14228553884) (lf 14228553884)) (node (lf 128107668906181) (lf 945864778902454308) (lf 128107668906181) (lf 128107668906181)) (lf 2056439) (lf 3506559)) (node (node (lf 161631833538599) (lf 8707745983091911983112) (lf 161631833538599) (lf 161631833538599)) (node (lf 1744981) (lf 9076861042636729712710) (lf 1744981) (lf 1744981)) (lf 9445872513900345131228) (lf 1080959575597277230)) (node (node (lf 134153036562613) (lf 1044943972181000204) (lf 134153036562613) (lf 134153036562613)) (lf 14967070931) (lf 3293467) (lf 837769596852682782)) (node (node (lf 499769) (lf 882787994900316182) (lf 499769) (lf 499769)) (lf 66528037642313) (lf 3359063) (lf 9298113886230101524552)))) (node (node (node (node (lf 4630814725) (lf 141303082745868) (lf 4630814725) (lf 4630814725)) (node (lf 581699) (lf 8781596017478249103382) (lf 581699) (lf 581699)) (lf 62129722466349) (lf 3211625)) (node (node (lf 84628054252200188107210760) (lf 1157560358258262098) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 15906611405) (lf 891820483057057842) (lf 15906611405) (lf 15906611405)) (lf 1684415537923154006) (lf 783709902542848024)) (node (node (lf 2441262) (lf 82465788182540) (lf 2441262) (lf 2441262)) (lf 119311441748167) (lf 2105597) (lf 981897974504865859)) (node (node (lf 16711622837) (lf 91262015537166) (lf 16711622837) (lf 16711622837)) (lf 16980353229) (lf 3424553) (lf 9372026945722454507560))) (node (node (node (lf 15944059559941) (lf 1125988427595989014) (lf 15944059559941) (lf 15944059559941)) (node (lf 12027664488512367419458) (lf 1071972167417741338) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 69826438094895) (lf 3211639)) (node (node (lf 52228882915351) (lf 1157560360539963508) (lf 52228882915351) (lf 52228882915351)) (node (lf 1071978771065200838) (lf 8707755023276515573828) (lf 1071978771065200838) (lf 1071978771065200838)) (lf 113643749955258445950812216) (lf 954849988058832926)) (node (node (lf 61026049777679) (lf 115454224138252) (lf 61026049777679) (lf 61026049777679)) (lf 9076798002144061472918) (lf 3449251) (lf 837764098354937872)) (node (node (lf 12685107373) (lf 115454224252942) (lf 12685107373) (lf 12685107373)) (lf 14967070879) (lf 3408193) (lf 981886985428484148))) (node (node (node (lf 44533509398537) (lf 134151224066084) (lf 44533509398537) (lf 44533509398537)) (node (lf 99135754491495030974873608) (lf 127550328553508) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (lf 132507192107241) (lf 3375485)) (node (node (lf 1319065) (lf 74770146426888) (lf 1319065) (lf 1319065)) (node (lf 16174948553) (lf 9003083072441500418116) (lf 16174948553) (lf 16174948553)) (lf 17114816699) (lf 981879282807103532)) (node (node (lf 16174686383) (lf 134148203626508) (lf 16174686383) (lf 16174686383)) (lf 14564368585) (lf 3522833) (lf 954865386053599260)) (node (node (lf 12819325103) (lf 1062958370958917646) (lf 12819325103) (lf 12819325103)) (lf 1810649) (lf 3490121) (lf 981902378993926230))) (node (node (node (lf 47830836387863) (lf 891820483057057825) (lf 47830836387863) (lf 47830836387863)) (node (lf 7969930299079227113608) (lf 1071972167417741348) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 2007157) (lf 756683906732064784)) (node (node (lf 12215238823) (lf 8560235080896750436360) (lf 12215238823) (lf 12215238823)) (node (lf 12544308438262711230532) (lf 9224480031222948347974) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 2089087) (lf 109963645616195)) (node (node (lf 65424633258007) (lf 1044950569250865164) (lf 65424633258007) (lf 65424633258007)) (lf 1810525) (lf 3473693) (lf 954865386187816990)) (node (node (lf 96718788214909369626001440) (lf 945838390623109142) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1621361844068098120) (lf 3359067) (lf 9372062992111659581512)))) (node (node (node (node (lf 22541666230281) (lf 141301337702414) (lf 22541666230281) (lf 22541666230281)) (node (lf 46734143692805) (lf 134148203626522) (lf 46734143692805) (lf 46734143692805)) (lf 139104396091597) (lf 3309933)) (node (node (lf 7969822190145161576584) (lf 1157560359734657128) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 52232104501263) (lf 1126007667169984562) (lf 52232104501263) (lf 52232104501263)) (lf 16712130775) (lf 1116976278525206552)) (node (node (lf 7315234829) (lf 2416132108) (lf 7315234829) (lf 7315234829)) (lf 119311441649815) (lf 3187075) (lf 1144027563506122819)) (node (node (lf 12752224443) (lf 115454224138254) (lf 12752224443) (lf 12752224443)) (lf 6376087639) (lf 3260715) (lf 9150395803058917769260))) (node (node (node (lf 42334217707533) (lf 141303082745882) (lf 42334217707533) (lf 42334217707533)) (node (lf 118211393167559) (lf 882796790993436708) (lf 118211393167559) (lf 118211393167559)) (lf 140203907735727) (lf 3342711)) (node (node (lf 86441664369572614550765582) (lf 74769206706184) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 7583965261) (lf 9224263857341322543172) (lf 7583965261) (lf 7583965261)) (lf 9445854497302812360920) (lf 1116979577060089886)) (node (node (lf 1071961176731410598) (lf 135247849357324) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 5973401673) (lf 3178761) (lf 837755302798655512)) (node (node (lf 12685058205) (lf 134148203626510) (lf 12685058205) (lf 12685058205)) (lf 17114587343) (lf 3522881) (lf 9150485880549023481910))) (node (node (node (lf 96767761850504) (lf 141304022384676) (lf 96767761850504) (lf 96767761850504)) (node (lf 128106595147973) (lf 135247849472036) (lf 128106595147973) (lf 128106595147973)) (lf 132507057856689) (lf 3473789)) (node (node (lf 1315079681447624741) (lf 1107960283042971656) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 1522263958689046594) (lf 9224480030123436720196) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 68727732084797) (lf 1144008871808360492)) (node (node (lf 11879653521) (lf 945863679390810124) (lf 11879653521) (lf 11879653521)) (lf 1794139) (lf 3326231) (lf 1116994972639232028)) (node (node (lf 17114325175) (lf 1062964968028782606) (lf 17114325175) (lf 17114325175)) (lf 1777873) (lf 3457359) (lf 1144034164602814554))) (node (node (node (lf 1252047979033067543) (lf 945863682545041476) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1695949) (lf 882796790993535014) (lf 1695949) (lf 1695949)) (lf 68727329169461) (lf 102264245608464)) (node (node (lf 57727112241161) (lf 9224317867551502254088) (lf 57727112241161) (lf 57727112241161)) (node (lf 14295916741) (lf 9076843034835289964626) (lf 14295916741) (lf 14295916741)) (lf 115457138711701987074490430) (lf 117660227125315)) (node (node (lf 135801968320663) (lf 1108000964973576204) (lf 135801968320663) (lf 135801968320663)) (lf 6241869853) (lf 3178789) (lf 1116994972773449758)) (node (node (lf 2105535) (lf 1125982378402398230) (lf 2105535) (lf 2105535)) (lf 136905372803273) (lf 3440993) (lf 725162012505718792)))) (node (node (node (node (lf 9740205152083120300036) (lf 137449758998542) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 11953868503918561476612) (lf 1062957271447273498) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 138554573168844) (lf 3285391)) (node (node (lf 33537051025421) (lf 1157559260491448428) (lf 33537051025421) (lf 33537051025421)) (node (lf 100949364644900102929432590) (lf 1126008766681628722) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 136905775308983) (lf 102265050914844)) (node (node (lf 15839133869) (lf 129749620047884) (lf 15839133869) (lf 15839133869)) (lf 135804116164807) (lf 3252619) (lf 1117024657037197379)) (node (node (lf 16778756283) (lf 135247849357326) (lf 16778756283) (lf 16778756283)) (lf 6376054863) (lf 3506479) (lf 1135009372222488620))) (node (node (node (lf 9887797121271134789636) (lf 3355738145) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 14362984647) (lf 1062940778772611108) (lf 14362984647) (lf 14362984647)) (lf 139654084812974) (lf 3473785)) (node (node (lf 122058542678175) (lf 945830694041518088) (lf 122058542678175) (lf 122058542678175)) (node (lf 7583965201) (lf 9002956971651933814852) (lf 7583965201) (lf 7583965201)) (lf 2056315) (lf 783718698635870248)) (node (node (lf 3288719377) (lf 945847186716147724) (lf 3288719377) (lf 3288719377)) (lf 5973385241) (lf 3293453) (lf 837761900136955932)) (node (node (lf 16980091037) (lf 1044942872669356046) (lf 16980091037) (lf 16980091037)) (lf 761937) (lf 3293509) (lf 1080973874214862920))) (node (node (node (lf 14295474329) (lf 141300398063666) (lf 14295474329) (lf 14295474329)) (node (lf 128107668906183) (lf 1062957271447273508) (lf 128107668906183) (lf 128107668906183)) (lf 9445818463007429755056) (lf 3383707)) (node (node (lf 1368103) (lf 1071931485487251464) (lf 1368103) (lf 1368103)) (node (lf 14430150867) (lf 9002956972751445442630) (lf 14430150867) (lf 14430150867)) (lf 114852675792889672658288700) (lf 927837185984978990)) (node (node (lf 20535738419) (lf 1098986069003108364) (lf 20535738419) (lf 20535738419)) (lf 67626072694811) (lf 3490073) (lf 837764099294461982)) (node (node (lf 516157) (lf 1062977062656868366) (lf 516157) (lf 516157)) (lf 1712289) (lf 3277139) (lf 1135043458022473848))) (node (node (node (lf 118209782210711) (lf 1157540566243360838) (lf 118209782210711) (lf 118209782210711)) (node (lf 1679437) (lf 7748515307749944885286) (lf 1679437) (lf 1679437)) (lf 139104933028021) (lf 954842291477438480)) (node (node (lf 101716168335497) (lf 3355557900) (lf 101716168335497) (lf 101716168335497)) (node (lf 14832804037) (lf 9076861049233799479378) (lf 14832804037) (lf 14832804037)) (lf 9445881521099733975230) (lf 138550948364355)) (node (node (lf 3825639449) (lf 1099008059235991564) (lf 3825639449) (lf 3825639449)) (lf 8389369885) (lf 3309861) (lf 7379517376979811090472)) (node (node (lf 2105533) (lf 8781532967083465801750) (lf 2105533) (lf 2105533)) (lf 136355549880520) (lf 3539297) (lf 1157559253780561928))))))
set_option maxRecDepth 524288 in
private def p19001 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30c05b4145857605125b0c51116d52d6e0688bac961f03445d447eb835e2df23c6c0c917411e2e2858b8a87570d3c1d54735819a2e0a324c18b16c90166068805880af034402b405d81a2017202dc0d100b5029e06680a6817b032c05e445d8a26117222dc51308b51166289845889db143c27644bd8a2212f2281c50d0a0512ee28884ba8973144425c44b78a2212da05fc0cb017d1406286850089ff143427f44fd8a1a13f2275c50f09d513a628784e889cf143c273461d837617ea2c7c63d0b1d16de0b085a50219160e0f783c316e216da2bbc5770b0516b62d681ee8b7307bc2dc85b68c0b058408785a596c216922f0c3e3164e182430285f10c661784324873505b504f61f18b0f0c3904e609c81f30279039e5ad80e68b2b059406b45478be2151a1f6c59507d91dfe107821110fd150e31980ab0a86012a2cac77f0b2918d630f86348c97187c325477f891a1dfa3c3c8850f1622ca2cac5110b2a1e1a3c5c30711251656288878b0b2a1e32118c20f04611e1e3c587eb07d21e1a5a8c35f0fad1fbe28987d08fd313541f184c5169e18123dcc6330c3915de322857701b1149600185250b151e461f180030a4a18223c5c5130f15170e18485c28f171e2c2ca87e887db144428687dd07da1e441f587ee8f6f131c5a882da8f6b1224593478382d22c9a2e1c20f046a146600185c30c8e14623c0c52305b51dfe28985110efe1ee43da83e90f6d1dfe28985110f021e0c1f3877e8f23144428683ed0f212ede0b58b26976b13c42194bb39692043a30dc6470c351e361f3878c8e6b123426347318f361d0401a872e8e5b1cc439a80470e592ec6062818101212ebe00c814100662e320a2c50b028a0fac2264bad82a6016a5d5c2c907060f82225c50b08952ea6168805a974f06ac2704ba586920ec416183e097230f0c5c880b6849b0cec10a824c8147032401a837d01452e8e06281a70066028a2a5c183068a0f0c2a5808c8fc7143c28681ff03ee065c3f1452f8192060c1a2852f00a5174612b85d08c17182c1f1454d8bfa15325d0c147057e01425cec301044d1e261bf8789173a138a5cfc25904492e7632c85718bfa15c25cdc20d0b751d6e3ad877b01321f5a5ccc22105252d4e5a9844c972f09640144b95818a028a58dc0c716351f76286851303fe07dc3ee455b8c7a156a2d8c5b103dd2e360638b8c9727156c31e85488fbb065c3ee455f8bfa157a3f6c07d16bd1e260d580a287db144c286878907ce0fb23c4c5130a1a1e243f64b918ae617ca5c7c3c30a97156c31e85f68a6314c42a545738cbe15ca58dc0910ab2028a2d1c4930b4618be323862e8f1f2ce40ae45218a42000a042c09301090fb61f6878e8f130fa43c44653860208a22a7c26b044914d629a854e845f08bc300cb1b07c515ae30083e28ab315ac32985588c4f14c431345cd8c5217322e8c5130a220ffa296c52d0ba20a125c6c0550a5f1524297855b01212e2e0a382bf089918e60d5837f0966138c31c86518ca619425c4c5c10b0203722dfc5f10b7d158629a85608b77086c1f185bb0c8a1802407c80f0226212a2efc2db0006177c30f85208a6f191429b4b8782d6146a5c2c321047d2e0e1c380a697030fe425e41a98e8206a43ac43ab85920eaa5b7cb6f01452dfe1e184f30cba17ca5bec14902410eae110826e84eb0b0c1d58b7707c209d45bdc34f0451117e28982cf08bd2de6289845e96ef0e041c182288b5f16bc0f74b75888e10c25b6cb6d03dd2dce1c080628177032c05d4b718a6a17fa31dc52f0c752dbe1e1856b0ca617d22fdc0cd0722029a176c3c305da17d42f2c6530bc914ce29985fb07852db62d6865d8cbe19722a8c6470aa12dae1a884ba8ac7026c2ee86330ac52da6180816696cf0ff425e485590aa215c1054b65836a059a05cc0cb01712d8e2b28b618c3e165a04bc0cf06a6025a5afc0cf012d074606581d101712d760d58b5696b7012c2c386330a8513de28283a109ed2d6628284f696af141c1bf81ef014616bc5aac6530ad52d4e0f786270c5216ca5a8c5dd169f18cc32445e78cbe179a2eac65f0ba92d362c886138c8a184a5a5c58501c5180e30183e28aa7187c2a9457b86be15ea2e3c5f10b8d147628e80028b3704a408745958a2614442ca452b8a56166a5a4c5990a4f000c292c5270a491636295858c8a83191c2a0451b8a36039a3dcc5130a220fac1f687b88af708442bd459587d60fb43f8457b860e08d416d85178b86191c2ed421f843e16ec28b85158a2a000a28fc59501b2147c2bd45818a56160216cc21105b12d1e5988590963b000c58e80dc968b0844239847102be2ce416c4b438be217825a0c61f0bbd2cfe12b83fe8b0b0f8c2c286470c052cf6146841e96770b64291c5df0a46181a59cc5e10be2169a59bc12f01cd2cd60b68b2787c62c9c0b0451b8b0a146c2d181608f3305b40b046078c0e0f8a3c9c1650f261e54205879896671684598c6450aed2cbe5968b2707c52cb60b2815e8a77191429d4b2b85ee019a594c3e302be2c9e3038b258c3e1692589cb1302192c8e17b82289643164c28d858501c52c7e32285ba963b15dc32285149637180c58cc6470b852c461f18b11021d2c5e3198594962b18141f14b1387c62c462ca8b0f8c661812586c12b1612039c2c98b0b8c8e1612584c12b021d) (ReplayFast.packedGroup 6 0xffc13580f1100a215c4078b8282bb082410281ff03ee21541368c2f114a057445885130a1e082410281ff022a047443681670f2509b63eb8885041e30bc452860b0a56144c286827f1026045c0858be5024e10fc4564219985e22943eb8885041e057445883e30b7e182c2c085130a1e0f741ec83d310fa1e8c44d826d18661e1c449830305d608643f3840b0fc91e8e43e85130a2210040788857101e30ea3c3c87d0fae221410783e30b7e0f741ec8209040a07fc0fb83e5048609b43c3800f10a91e1e442820f043609fc23487b482bb11940ff8209185e047440787d7110a083c1f18b430c1616a443688930a2214341ec83cb0f0e11840ae832911661e8c24487a48f0f11843c347d7985e229428985110fae226c1ff85d104c2090443e8805041a00241f185bf04360a0440947d7841208140ff81f710da1f5c23488930422118430588b10b521f640af886c8fb3059442a47d790da30bc4528c45115a111c3ee88b30fb2216c243848908ca224c108860b07c616a45a1815d8a22143c16b87d702b9216e61788a5188a22b422385130a2208240fb871f18aa05a442d8c65827603ba3ecc8b303fe07dc0cc8c2f114a311445684470a26144445884a90fb1318e08b810a96ff0e9c0e58b7e98c3180c2fc8bde98bf111c4454bdd985e2f7262ec52b0219316e25484470e3d316631d85f2827b04f45da4be1964a05725eec8a1022a214a3f7c5ff08251f5e0b182e70905123e61782110a22143c27886030c16181c3f1862f0b522d0424782d708e20b9c44f8be102bd1f162c28b368f87084428683d3079607fc0fb84bf06be0db40ce87d70fde10ac58847c197ba012a3dfc7710ece01c439c47bb89821dea3dac1ff03ee066461785130a22143c28687bf0f861f143e087bb081622843da886498af136c2c1422f890e08ba62acb2710d9314e08a87a6901f30bc104820503fe07dc452811510a9202e4078115022e202a628c4f1114d313e07a80e2989b17141184b399672057a625c5110fa53126254848e988f02ac0254b899712086a622c5130a1a0aa421e4c438c96165a620c12f01c530fe32885b490b7216c459816d10d930f60cb84d09877003c06c4c39911e13c44494b3996720b621fac4a90c0617e41fa4c3784e2089261ac55b012130ce442887d0486226a618c1130c1616045ae4c2f83fe144c28784210412046a616c00d0b7530ae21d85029853062425d4c27819217d42f985310ab6014c0f58090984b016c02c81570055308e05381b700c9308612f823d06960ffa60fc14f08b5307609c813b029603b260dc1d9017d30661a7834704712f962238be50825146628c82309703049c5c04c1787920caa606c127181930561838234904f090411e4825904e20941054c138ca216ba608c12702d21812607c16d01c930363c180ee981705c40724c0982de0582603cb49021530161658b789807055422d46358c6a1622600c4db06ea160a5ffc30704652ff622d8bfb858a08ea5b6cb6d09e900f608b803c97f30b5c5fbc241060a08f2311c52b0c452fd6135822697e72c942904bf1837213b25f7c18909712fb608685a502bd2fae12c823c97d30bdc11345cd8b9a17d25f3c25704492f96309856a97c7171c11a4be182c6120a5efc44707e52f762a3859897b709641134bd984a608ea5ebc25704752f560798b8297a704b40854bd1800e149a5e7c4a907dd2f360b686048aeb15d40f74bcb84ae08f210bc60307c62c645a182d70a4e085c1194bc98c0208ca5e3c227044a0d1c1c483e0978b064c1a584b8968f2d1c0854bc384822f061738226977f03cc5a54bbd8252042a5ddc505038a191c27a4bb9812600aa31ec63d07c52ec6114824105ce2ebe11985178a2e0b5a5d6c4fb08792ea617f8228974f013401e4ba1844e09041194b8b858a05645bc4b83800e03625c0c16901dd1916182864496e314fc2cc478f8f1e0b5a29ec0ef01da049c078853c96df0904599c295047514f628f810a8a3b0134002851d0a7a00f206ecb3301b92dae2de85ff08292d9e08580f116cb049c0754b5d801603625abc4a90c0618bc24847b7835e04823c4c2eb05ad197e04980628c8f14cc3334645852a08fa31ecb4305ad18e62208445082518ce31385f48c5308443db40c5818a2dba2a5c2bd175d031e063854a8c3f03143c446158a0e18e2307c0c516ad18360628b5c8c130cfc5d8424d856a09322fec507174d17c62888b808bb314445b34219841a0862259c509096512c628484b089e7141427944f58a0a13d210ec20d0439086e106821a895f14242574233841e08ca02ac0c900a901460648050889b142c2264091818e0242046c0c70119022e063808a811f031c04744df8a0e137a271c50709c5137628384dc89c3141c27044498a1611222e7c5fd0bb116ae2fe85ce8aeb17f42ba40038b56000a2d4c5ab0b51155e2d585568acf17c42b345558be2155229fc5f10a7d175e31485d68ba718a42e9459d8c5216722f4c63d0bd1172e31e85ca8bdf197c2f745658c3e15922ffc6330c2914f6319853c8bf3191c30745398c8e14e22fbc6450c190f8e30483e2878717fc1e145f58bf20f0a2f9c5f7078516d62fa83c28b6717cc1e141ef8b6a07ba294c5b303dd000e294800285af084416b42db84220b6a029c0c900a508d61078234816f)) (q (ReplayFast.packedGroup 6 0x84410688e481b3044c06c4837841e090c5e44817825a10c2409c46309fd063e0c7848109790bf60a9805c85f30be417e81f6901f08f4161823e901706f4402c14902351f063e0810e8ac71f741af85628f030e0c11382c90f011ffe178822685e70bcc18982e48ff30e2c1c782288fe32c543dc8b748fcf084459d440384ae100a3f2c11916b91f8e27c843c8fc3034406780268b63003c5c44275811a156c2d841df83be078413a8b948fbf06ac26f418b858e1e5a0c2c18b030a03b20dcc1b5037210923eec35f05b5048e130823a823f047c0fd81228fb7051c15f844a8663060c1a2808f1726014a196c331078e0cb23ecc041038e02da3ebc2b906f217ca1dcc3b901791f0e1a7834704791ed611b8645044a0e2411347b18a462fec22e445f88be2fec5bc47ad829e128c291823a8f570d2c25b47a5858a116205fc1dd077202fa3d1c2e700c91e861c284ea8f3f075c2804797829a016a288c1db0a211e561e584d0876f0edc0eb84fe8f2710f42218783829e2de23c0c3a903ee1dfe1a48347044d191610283b1044e0d1c0fb45e1847608fc104c3a90411176622384128ba30ed460d4595987e137a2acc04d003d148e167845c8a270edc2804511876e30aa104c3490411143e145825503ed01fe0ea807f076a02f2286c0d1019e0092251c2c50872053c22e448f876a02ea245c43f08862e2c075447389322fba1f8c49f17dd0fb61a584ba8327064c2ec43e18766075c25184fe87bb06f420e84ea87b313ac1e5c46309d909d62ac808c807b045c01e8b710215086604a8269004d082e2278440809715042a8804b0c8a01e20aec15d178d08260ae8baa840b05745d241ff82ba09d20fbc15d07c106860ae820a833f067c0f881a082bb1444289815d08c60f2c10883dd040a214408a856b03ee2cc444a840107fe03c406c8c3b000e21ec13587fe83ef0574287850d03fe07dc61e83cb0422057423383dd07c62d0c23183d9040a229c22387dd10d222bc1ab82db091a2c9a102c3dd07b230bc2898511041207fc08e83f1043212a4102884d088e202c3d3420587da0fc410c84a9040a057423181ff02ce0824617811d07ba144408a81650f2d0fb61f88219095207fc1048c2f023a0f741ec85130a22219c420844718a508661e5821107ba15ac59885130a2208644208863022a10041ff80f11876036442f800704d61fe210cc3cb042211cc59383dd079608442b58b310a22144c20080f104320fc40b4816d07da20f2239c3cb0422181c5928b2d10910fc6102815d08c607fc0b38209185e04741e5821108ce0f742b58b3107b2144c28888a910d62f74429859502ca03c43ca8401088e225a1f6c3d9041207dc63243dd985e212c1e58c2f10ca0574231889f04222cba1ecc3cb04222c5458b85130a1a0f621e5c5130a1a0f7458a8b1707960f6621f83d3824e043a1e5c15d08d611cc43f83cb07b2119c1948463111a30bc44483dd0c06186c2fc888f07a6221c25485130a2208140fb888b0f460fc41f787f101e2090411683ed16ea2d940bc447382ba11ac231888d185e222423383dd0c06186c2fc888f07a6221c2548c4511161e8c1f7824116662dd4096881687bb05742358467111e118c44683d3110e12a428985110efe1c7c62287a287a7057423583d3041a1dfc2e8887887a71444289840101e230bc0ae846b1112118c44688610c1616044238219822a16520aec2190a2614340ae843f024e2c440ff8209185e04740ae8c4503ee083c422811503321b2210cc5130a1a057421f8127188a30bc441820f16210576617850d041207fc0fb82190fba1f8c0cc815d0f4a22720aecc2f04321f8c3ee815d081a07fc0fb81990a1a08243d0415d87a611842398211185e228430585a903fe07dc0cc821908e6057461785110a1a2194247816109161f821e9c1ff03ee067410c87e30fba30bc286820903fe0f4c3d2889e87a708643f1847305aa057426a83dc843311cc61785110a1e07fc0fb821908c206642918865113e1784617852302ba0864432847308c2227c0ff81f703320b541e983cb09822d141b68c4a8a4711cc108852308e60864230815d0f02135443484c10422144428682db060a1e0c25247818f0207fc0fb81990a26143c10487aa8f0307fc0fb821903321184239815d185e1444287889d114e219c26a85e18fbe0844288850d164e182c0b485a9094a057c18284750c790866239815d0f2622a42f082190f011786288850f03fe07dc0cc85e10fbd1e0610884870f0117863c9847302ba13042f0479382ba13c423982d50f8620ea239c15d185e11cc3c9846508d21eb43cf889d09e222823d6cc51115d1e7e0ae84d503fe07dc3c9819908e611a40ae8c2f0a1e082408e879f022a2f74278884c8f2711cc0ae8c2f0a26143c10481ff03ee2224445879308c222340cc84d50f571f6c215813b0f5511ce3f187dd185e143410481ff03ee11cc444840d03321e82239c7e3185e1444286820503fe07dc23281990f5a227c3f0816708e61ec23d6c1ff03ee06643f187dd185e143410487a5881a1e8609087a08f4730bc62f88888f2730e444545e1842222a42f088668f0f02643ac43dd985e20dc0ae850d07a60f2c444836d16a109b63d587ad09821ea210cc35f1071057628985110fae2214107860b0b0208640ae889b0802) (ReplayFast.packedGroup 6 0x142c1ce85750182109c21d874d0086070c0708787093a1f843a3875100da0ce45c840e1868a03820e1c0cd03fa0f541ba83710eb21d3c23c84ec81c303440668729057e051c28583db01820f7c29985b3078618ac2ea853508960a7c02983e507ce08ac00882710e9102c606880cd03ca0264394869f0aea013c06581e3039602c405681c703861d6c3a18747096212743aa8787057e0cc400b80130a4e1cfc2c580e901c2136442c84f90b59079606580cd0ee608bc3e881e50396071c3ad84b10f510796066875301961dcc1ef8207045e1f4422d85950faa06ac1bf8427019e1cec0f287d3068a060c1e580d10e66013c06083a50eb60e9c27a86670cd214cc2dc82b3027e1f2421c87a8874b0f7c103845b01a21ccc0658773018212c421a87a90f9204fc1d282b30b0516560fe83d507b108be067873b03ca1f4c1a28183079603343a980d10e66032c3b980c103fa0f5410382750faa13b411780b5034e2132117c0cb0ee603340e5822f0eb502d605a82bf028e160c0f780a10a9a157c3c680ab011902d60a380b484eb051c1a281830356165405ac0b5015e09d22cac1ab06fe0afc0a383450306160c05680c683cb0f2c067873b019a1d4c068873301961dcc02783db040603040fe83d50bda07940c0817d02fe1e143d987af108a12743e8875b057e0e9c2ca84ed0972064c3ea84850f7a0dfc1a18b7e8b2b033c39d80cd0ea60304237848108fe1f343ea837b067e16521e5c04f03fa0f5428387f507961f520f2c84b0bda204c067873b019a1d4c0688733009e0f6c10180c103fa0f5410381ef0b5e157c42486510f7a07943c280170c121f3442384ed097a1f541fb837f0bfa1f44206884d824a1e720f2c84b0bda204c0688733009e21140f282bf0fa1212e0658773019a072c0e1875b093a1eca2f6c0cd0ea607f41ea81a303561ebc2f687d483cb033c39d80cd0ea6034439980cb0ee60f6c06081ef0b5e157c32888490f7a064c42387cd06f60cfc0f285829093157c1a183a2908f11bc23e87d506fe137a409c0d10e66050c0a38785108a1f423f0c3db079a080c0fa849b0fb7204c25c47cf893a1d6a2f6c47f09d912761ed83cd03ea12744098bee8b5b080c0fa817889b3081c0fa813689af08bc27644b187be081c21b845a85df024405182ef002616ea1d1c019012101a623f847d00d10c360088270845f0f340fa846110250796057808c804b034406787e107fa0092039c02d002e200a027c3cd03ea12fc11784ff03ca127424d804f0196033c04383d503fa12fc27580d1018203341ef82070ee61ccc3ea87530e761f3c3d9850706fe06ac0398339074605f40e1882909aa20b425a8b790fa2051c15f8582809f12fc1e681f509fe121428083d503fa13ac06580c1019e0d6c1af835d0aea1cdc283804f013218fc3df8771067209b62f985e90619013e28380cb019e021c06880c1019a1cf439487470ea201b40be81c306720c3441485ed0bce13642b085ad0b66013c04741e5845e09b425f83cd03ea13fc242850101a203343c381e5096218fc04c8729057e0acc3aa84350e9912c62ba834503060f540fe84bf09d61cdc283835d06b6034406080cd07be081c258853307ca19045bc84af09ae160c32380990e52051c3aa464781a2032c39581470ee907961ea81fd097e13ac39b8575079a07d4280842709fe121432381e48f0f032c066877701321d5a39bc0cb019a1e1a323c0d1019a18fc04c81c70e521d0c15f84370ea918fe06880cb0e560afc1598775086a1db22bac0cb019a033c39b80990e7107960f181e103ca0d741ad80cb018203341ef8207068a12c429983e50c8218ac5bc84af09aa11243ba80990ea909b625f83cd03ea08bc280842709fe12141ea81fd09d6034406580c107be081c067826d16f218fc3b987330faa1cec3e987d10a0e06ac0c18345028e0afc2ba85610b7202b4046463f819a1d4a2bac6430c5a12bc26a844884db12fc1e681f5045e13fc242850107aa07f427583e504d912c62848183068a3164258426d884e034406580c1019a033c3b987330faa1d4c39d87d30a0e0dfc0c18345096218fc32086270fb61f4421a87c9074a0acc299422f87aa07f425f84eb01a2032c06683df040e033c3ad850510821dcc39987d50ea61cec1d3837f0aea08bc0a08147028604fc3ce87d10f0a09b46018b7907f20fec21c87d30f7a1f241a28019057a010c613422f819a1d4c1ea81fd097e13ac3ea837f0356032c3b983a70396033c39d80d10e66141406083df040e191c0f785b90cd2190c5ac8485108e1f445bc83e5045e1f4c1fb87bd057a0d0c2c1422f819a1d4c1ea81fd097e13ac3ea837f01961dcc1d380cf0e76034439986f90a0a030424383450f9e14cc25982bd056613543de822f0f9208dc4404847818216e431680cf0e76034439983db04060afc3ed858307ca0d1425d87d28c8f032c3b983a70396033c39d80d10e6614141ed8203018206040be818302fe1e143d987d30f5e21143e882bf108e12ec0c78485093e1f345ac87cf066a191a423c3e507fa112c3de862b068614ca422c3df040e0fe45bc457587aa07f425f84eb019603343ad884107be081c213845b0fa210ac136820703ea04ea05bc06d02fa15d405b48418196033426087878f0e1de241ec12b179920ee3e181f69073))) (q (q (ReplayFast.packedGroup 6 0x80c06084bd109617c41fb87850f7a060442481ee815f11bc04f80d10e66033c39d80cb0ee600bc01283db0406063c3ea850706fe028c0f58143028e1e143e885f108361f4c3e38345057200d45ca80c50ada02bc2ad808c8147063c3ea837f01a21ccc012840903461f4420d87c7057200d407080d10e6600940c787d503461f4420d87c7013e15bc05141a386fe141c04f80d10e66033c39d80cb0ee600bc012840907b6080c06080cd04ea0afc3e984bd10960f943c5862b0c5a189c2a685b9074a05f43c28285032612743de875b06860e9c2fa418f813e03443998025083210743e887c7006a0df40c7856f1729063e0688733057e009420480e0813f00bc0688733019e1cec01281e703d2069c04f81a303561e743d787d508321f440c7801708f61e142378648831f034439982bf019e1cec012840907b601545c6854d067e0d1431587cd0fa611341f2818e88f71ebc0688733019e1cec37c80170026149c2bf80d708f6213a225c4e3057230fa224c147057e2d4a1f3c41710810f6615f86330f150bbe15c80350a5a16d2034c02f004a118c23784090196033406781e50eb601a406580cd0e7a072c1ce80d10e5215d41ed8203019e1cdc420837509ba193c32b865d0c4e13cc27a8485084e12ec1f2878b0eaa0fe41fb82ef0e7d0f2e06780cd00d10cc62308330874b005c0c08055013e16e2198c3db040612ec0688733019e1cec012844f07f20fdc3c282ef805a005c401880109e21fea0f2c3cd03ea0792142c02f019603343d9876701321d1a117c44f0386132420f41e588c213fa0e1c44f087d06960a3844881cb13c4249402f805e043458b81fd040e046c3648b1481c3174c142402f9062044c4034025804a00bc10381fd024220d4403811701a21cba017c025106a00bc08b8806805f081c0fe811d019a009440386c9021a1d042cc802f0a4d01ce10181fd02cd01b63dd8772809f30d42f9402583ca013c06880cb018203340fe83df07aa081c2ba80250e7a1cac070806d0f0e060c07283bb057e0acc3ba876d08b601cc21c83d9084e1d6c3b18737039204fc0d58b6c81cb032c06880250e5607942ba80cd0e7a01b43c38183068a03841bb80c101ca1d6c1cd81a50785039607081e50aea01b43c3834501960334012873d06ee030407283c30306034439581a58d5203ec092c0130f2103ee2b0809081cb07940658025079a07d41cb83990ee21db407282a901f6128427f40fb89f20f6c1e6846b065103961e681f501631284281407387be081c21a845a80db0384065802503ca0334058807300da0e5c1cd87710fc21d6a070c0cb004a03340fe83d50a0a141c3ad84d70ef101ce0658025019a1cf40f2857507b6080c19f833906861dbc3b887690fc21d6c039864701c2039425d84bd031e127c23e87650ece1cdc0d2817f038a183a072c0730c8e032c3ba80b101a21cac10381f507ca0ff43ae8017030201542a4854d0b1e18ac07d844b01be109c21581370ec5038606580d10e56033439e83df07aa00d45cc876a80e70f7c10380728163032c068872b07be081c15f82bd0eea1da4039c3f716f101b60f280cb019a009439e837701a21cac2ba80c107be081c29985b5078619645aa85e50ac201b43ba8b79108a0fdc3ae876903020e8a036c1e501960334012873d06ee15d402781fd07aa01b423784ed0e6e17f4206875f03fa081c092406d8196034439580cd0e7a1aa40fe83d50fbe1de4276847d08fe1dbc3b2817f03460e8c177402587aa07f401284eb00da1e52012c0e101a203340f280990e5201cc3aa82bf028e032c036875b0a0a02c41ce8575009e030439b84d106ea228c4558447113200943c38183068a160c29984db0c8212ca012c0d1019a1ca401288030032005c3a483fd0e7d038606880cd03ca026439480730eaa0afc0a380cb00da1d6c28280b1073a15d402783db040603040fe83d5084e13d433286670c4e112c1f280e509d61cdc1ba8533068a1e1c07084bc81cb07f41ea879481c311bc33086510cce0304066837509be14cc0d2833f0e8a12043a7407381960334036875b0a0a02c406881e501321ca41ce8575009e0f7c10380cf08b62de421383e50b2a13d439b84d10cc6199c3348375114618ec0708787108a0fdc039873e81c3034406687290182060c1a284b30a66136c15985b90e9a04fc21c874280db02c406880cd03ca0264394839d009e0f6c10180c107be081c036875508b612c421a85950e861d340e18737027e01041598819103e141c27c8463103a12e440d8787095612b462b406d816203340f280990aea013c1ed83cd0406032c0fa80cf01c208bc0728787093a1f843a3808700da20bc27c87da81cb109c06880cd01321ca43a18041057e051c285869f073a15d40608345038614cc2d983c30b3e18ac2b985350262112c3ec805307d201b407280130a4908be0f2809901620f340fa822e81c302c40f28099079a07d4070822f8a0612141178787038607942ba83450306034406680990e520afc0a3850b01620e7406081fd07aa081c2c185330c8212bc23784ed023a06a2117c3cd03ea140c06880cd01321ca415f81470a160e742ba8203019603040fe83d5040e033c24e87e10e8e021c3a8806d02fa20a419c882b088e209425a84ed105a300439b40e181a2033404c8729057e) (ReplayFast.packedGroup 6 0x1d8c0d384e10392304a062c02f00a2032c066875b016e0e6c39e8377005a15d41a28509004a10241ed83cd040603040fe83d503ea033c29986590bfa1cdc274846708d6031c035817b06561efa05bc1fd07aa12fc2748840816b032c068872b01820f941fd80b4815f006415e804e80db014406580cd0e7a0ddc068872b005a00bc2ba8183068a14240128409018201b405783e5016202d61ec877481630f340fa844f02fd02be06580d10e560f6c06083df040e02bc3ba845d0116109c31f84370eda16cc1e187630baa158407d8045053e0e8c008822b04e21da2057c2030182081c15f83c301f60044083406d819600bc0288575005a009420483cd03ea0eec1cc83970eda1dc4036808b0eea02c406580d10e56060c1a283db07be109c15481a50c5618b442480fb061a1da2045c3df040e10d422e406d81960e5c3b883bb08120f340fa83e500da11343ba844f016101b6065835d019a1cf41bb840903fa0f54312865100d317f439b84c909d100b6028802f004a10241ed820301a2032c06080cd019e00b404c83770e561ce43bb806d0116064c25e85f10ed20f9403487750686142c3c5862b109214cc0be839b0f9e0a12045c06d00a200bc016809901961ddc1bb8025081203341ef820708de118c0f283cb0eb61cdc1cd88410356138c327865d0116078c32384f507f2109c22e408b88de00b401780510132032c3bb83cb0e6e06ac1bb80250812138c32b86270c9e1974066846303ca1d6c420839b00da034439583db0406022c0f084f3090a12ec1f283f900d211343ba408b88de00b401780510132032c3bb83cb0e6e06ac1bb80250812138c32c806d0196033c39c80d10e560f6c10188490ed20ff423084ba80db0144017802d0132032c3bb80cf0e72034439580cd0eba005c036846303ca0f2c3ad88410a1a200a036c02f00a200b406780cb01321ce4068872b002e050c3bb802508120f6c10184b9097a01a40458055006600d43af876b083a1cdc24a8499092e119c03687bf010e20ba045c0cb01a21cac10183db097a01a41f280cf0e72005c0a181810a9215342ad862b089a1dd41fb80b70ed101a615f82bd0eea0fdc3b4402d80a200bc012840907b6080c06880cd0f0e01a405a84bd015e15d4394802d01160afc15e875507ee1d22045c0d1019a1ca439f801702860314029402d81a20334394873f002e0604065873d04060f6c25e83e5081202ac021874d005a1d543c5862b0abe022a016c3cd01a20f7c06783f7089e00b415787f7064e08f2062c0d1019a1ca439f80170286060410183db097a0f942a4854d0ab618ac226875507ee1d2405bc343012102be01780510f0e080c1ed8069097a0f940128409015e064c06880cb018203342ba87290d3e1cf43aa8749073a142c0a382bf0f160d0c00c862b0a9a16ac299805504a20dcc1b8800d043d02d602883db040601a425c40af80a20f6c10180cd0eae01a42f84051819a01443a940a3815602cc5c7808e813f1d6c21a8500811b03a409b4051805e009410180d10196030406683df040e07d406787730e761ccc04f808d015e03143e98509068a028c23181e50eb6072c1d380b50fa203841f2845d084e01443e484a30f52118409f80410a5202dc2ce82850262037c0bc4051818200bc065877301a21ccc067873b018a1f4c2848345015e027c06680250146118c0f2875b039602d43e883a7011a1024159804300a205043ce84190faa0dfc299865909c5014629485830a62028402840a3819e1cec06287d3068a1424057809f01a21ccc0658773005e030406681fd07aa028c3e88275016a1f540e584e909921d6a051c0cb0ee600bc1e680cd03ea028c0e581c70eb61ea421b817f8a02119c28140a3819e1cec06287d3068a02bc046809f01a21ccc01280c107be081c07083e508ba05fc051879d006620420bfc0cf0e7603143e983450a12023404f80d10e66032c3b9802f004a102406080cd028204fc3ce87a9031e106c21b87d50f8e1d6c1bf84e305720e9c61f40e18a12102430a84b30faa190c20c85b902821e72062c0af011a027c0688733019e1cec017802508120f6c10180c1109603143f984bd07ca11243e885f107ee1e1401680170ff90316017884b015e023404f80d10e66033c39d80cb0ee6009420480c1019a118c0f2875b0a0a03143e88147016a16e41de833f0cb61f34271847d0fa9031606580cd005e118c0f283310eb502be046809f01a21ccc067873b01961dcc01780250812030406681ed02fa060c0bf82850fa61ebc24e875b074e02bc23f84810faa1f341bf833f09c6187c32c8033006a14cc3ce87c7057e106c3e840af819e1cec0c187d302fa0a141ed8472811b033c39d83db08de02340be8183050a11cc3e9408d81a21ccc057879d0282027c067873b005e030404683c1077a0d145d187d30ae2212c0f7408d83fa0f5423780c50faa13a40688733015e1e74067873b07b6152c3de808d06fa0dec3e387cd044211ac181408d81a21ccc067873b015e1e742a587bd00660504237809f01961dcc01783db01822e8c58d856d0ae2005c2ad8785011a064c05687d30a1207ba062c0d10e6602bc3ce80330282033c39d80cb0ee600bc1bf80c50fa60d140c1860d015a077a062c46f01a21ccc057879d0282068c3e88507013e033c39d802f07b6)) (q (ReplayFast.packedGroup 6 0x10e641d82ae858b0b1421c8c1e889b106c601444b8c362ed2224cb7706d910ee196832b086b0d2411d43938726029a20ec0930105056e0ad805a8833074c0a781a0880f0d4425b42ad855a2eb21fec44f07f3108c20f81bd071613a21f8c381068e0ea40fb43ed825204b454443e78422177a1efc20f0a310f763c0822881630d4c05843db841a099c0a3800f001a08345db892687970f2c03a426184c210121ecc29504f90f5608080eb1822050a1e5c08900c50f0e00689368783044c2db43bf82c6019a1dec44f07fd0eee1d98106877310141d2c15908b50b5e18382d687470834006800280bb055c02e439d876613f21a2c20d06890e6e096810e86ff0444211437d891e02ec153823e86f705b459b42eb82da09d2025c0ab00950876055809a832306445af419b85d60872060c1f507aa07f40cd80c086ef06241f64375876614021b9c017117d0d0e05583430a410d6608a85b6850b02ac1428520868b003429343438aa601e219fc16b16190cc65a48b0881a30bac068430d83b610ec28942ef9692166a163c00d125d0af65a68412853f045408541cd8a4e0732057c305015d041608280d8850b159404d421d97f2087213ac1290a35099e305852b181a043a128c3150479076610681d88473174c2fa4235822a087e08685a51659085e0068b9a840f045c08642018016044c58e41ef81ea023a0f6c0f50aee313a0f5c0eb024e318a0f4c00d03c500c60ab803083cf083c1f141e582522e1a0f1c20f0f21078614c81df825a02ac3e041dd96ce30ea0ecc00f0f2107362cc8bbc8397045458941c781e2303a0d4c309041e085a0d3ca4f01ee28d20d2c16f0b45068e1af898c831f1fbc2de418381ea03e446c4181861208d20bfc093010a174404041058246040407580ed00a604120bec18d069a2d7a0bcc1150a79051e1068790828704040764141839a073c077413f83b202f2098c0cf019a0182082c237020a04c209bc14d00b904c611b8407058a10e422d4125861e097c11e40db81b62f842be410783b61402082c14f080d040e18380a281f7097c18b823c81c30aa411f40d1841a0f8c2df80d1060a028a06cc26104790346413821c818f0c2441b40c597e62cb2060c36d002502de60c8302816b2d7c04b80b1869a08e2057c2eb014502b61208b9a8147084431e409f81921f5a048c2530a1d023e00580d8811700145d3406d820a0804081406984ce1ffa02ac1dd0771014e1a583f080a30e3c1ee404f860e145a018c2c700b500be0de838b09d500b61468b9e804b05dc077401380a2032c066802f004a00c42318013013207943ad839b01a21cac1bb802d0aea0d14284840901820bbc028802f0026026406580cd004a00c423181e50eb60e6c068872b06ee00b42ba8183068a14243b58053015e032c068872b01821dd415f804e80a7032c35480d1024a1caa009c051005e033406887290aea014c009869f0f21014e06580cd005e0094018846303ca1d6c028873d073a0344394846f005a15d40c183450a121024060805300aa1d5403481e902821d0420d84190e96112c39b4069819a03042ba80d10e52032c39e839d00aa1d540e580b1057201b41f3874a80ab051c15f80b080a700bc018846300a20d6c1ac8465112100c6016802f00a215d40c183450a12009406880c1019a01a41ce80990e52022c3aa8147057e00c43a0805301620dd41b98737083a1d2a029c0cd00a200bc034809901a21ca434f81250ae900c60668051005e01a404c857503fa0f54029837506e60dc41ac87370e9e13a404f802f00a201a404c80cd01a21ca40458755057e051c34f802d0aea060c1a280910156023c2ae853100aa00c43c8409f819a1d2c34f80d10e52006400987490b7608842358874812303440668729057e051c297405381a20334028802f00d20264394808b0eaa0afc0a3869f073a00b42ba8183068a142406083c30a6a0494051805281170334028802f00d202641ce802d0aea0d1428480250182031404f873f01160f0c2b080d1019a1ca42ba8183068a080c10380910022006408383fb0e91022e028802f00d20264066809f0e7e0344394802d0aea060c284802501960ae415982bd0e961d343a4841b07f61d0404581410eb6072c05b806c813f009401780510132031406880cd0e520e74016857503060d1428483cd019603040fa80b505720acc3a5874d082e1cdc05684bf0982027a056c099019a034439480c10aea0e7406280b505721d2c20b8737083606a400b8143081201b427080ad0caa156c04740c5819a0dd41b98737082e1d2a05ac017028602c605183c30a6a014a036c0d1019a1ca420480c1077e0ae43a5841b082e06a439b85b90cb61382034c02d005e01442ba8183068a009406880cb019a1cac39e837700da1d7400b8069018a0ae415f876b0eea02be20d875f034e00cc58d4069819601b43ae802d00a200bc01283cd03ea01a431f817e80d315d406580d10e56005c066873d06ee060c1a28509081203040fe83d501f6196c1e1835d00d101b606580d10e5600941ef820700da191c0a0813f0ebe1d8c20d876b05720314058843708b901b602880cb019a1cf41bb80d10e5600b4017857503060d14284802508120304036875b073602bc3b480b5016e031415c82bf05661dac3ba876d0836105c251875f0e6e) (q (ReplayFast.packedGroup 6 0x2b242e68a9281af04545a380d684bf097c08985b084bf29b44cb803d11a5082e154820b09ae113c2ef85e103b6132420f8289051e08ec12f819c8bc30aa426b84a101c1177e2b880e08ba70aa45eb41dd8226160429581dc8ba3014c0c484b904790fd61fa8bf716ad173600380c48b97035459440d7822a035a1a6c34d0a1516fe167823a893b03d424e45b9879e142a2dac1bf072516ce18381e716861f721dbc3e1076e08fa296c2eb1291073e007820d0005065e0e78503032d08b61cf822d066e14b22d7c2cd00b116b622383e504fe0a1c2ec84590c2e1b4429340e38252038a2c2c9ef142a0a144cb404b825a0e6c025859287ff234c51d83e500da29bc1e48409088e116407b86c30b0a0ffc4cb45a58206267a2cec0ed01de03c4093859c8b47043462184c2895f0aac0ce4021895e00822cfc007001622e2128c25504a116763f88b6f18c1165622380ab0d69163e108860a8b0704545f6456f801624022a4c8e9046a239a1ffc0f718810ee61dc83fe8a63137c2b789a489bf04a40968a82875b0d8c0ce434f869e0eb223ec1f909be0fdc23e4507920a044c4cb402b87ae00aa26dc20f0a610d461a88506896b0e7c2a442d1801e12d202ec34f09b5008e168802300b915f6305852b17a515de36686a30086011c33887970d8d15d63d680ea84970b4402c4215842a0de42e6824a8aaf155c0898115120d15ce1d883b3088515c61d883b3087915be09589c286770d24168819c849b0cec126456d862a06722b0c2890339157e08a892e8abb04a40968a8a826b073c09a81968ab708fc153819c88bb055422e438387060ea40ce4165822e022a09ec20f053204f206ec16502322cb400580dc86d70dac13e45298dca14a4341455791f6045c4cc454d92d625144b48235125911361468b7b04050b2e165844c88970e6c096844b0b25152e2df8b43033514d611482250586004a20cc2590831086600789e881fb0f2429a408d8296074c04640cb854e0a8c009851f012208a204ac29904060a3412080cb189900ae1348219012a016c07e802a891b04b45e9862316e9071624681c48a9308b4158829a8a6f0db413e453585561e4a27bc20f041a296a121ca37147a090c51c41c5838a13da1dec34906960ef2272c2870339101e20387ff096d06e627281b9090511fe13e83cd047d06b61518bd8826306b40a0847f026114ce18c81d785ea06720c2c4d503ad04c60c281308a630f8c14c8be2890308f4240823a8103024c040441997d6106411d40758aa201d2297c32701c1122e2ab863683af02ac3bc41338266122c0eb80ee8053040401443af875e306a296c5b30bce0c2a25cc351097105761d8815c805303ac135854f005214a61668796826b07c40fd81348a4b0a0408b841489f32f2c5eb82570831055e05583090ac5015e0ab805688ab13e43f1879308aa3012290c28d13f500f6026803c8a3f089411382c1002514661c880628a2f11040ed843c8a1f2c0c0b28a6e8a1b299c0b28ade8a17308c031450787ae0d2c11e82ae8a0707c40fd813a89ff2df40a481f102750be612c823a81f7095c5eb8bcb01f60ec415182f9033a0a2c11141db83b613fa280c2f5045113d620f880b084513ce0f984fe89db0aa45ec82f505e2067418c80e089c705641fd852289bf0fdc5b044dd85860892126c09f0b96093226dc38906ab0b240ce42fd859a0bf20cac355032a12e226cc4d914d2045c49644d9822a044c4b443ed87da269a262c1ad039e04c223bcb251682192c0af82d908ee131226bc44f0879131e107860117fd12d6004800d116d06960d28c088967131c08784ef024e110a0d3c1a701e603e453c44b1876a0ca224cc25b033912560798007092910e6089800b180d03fe07e80ff026110661d88225058205721f8c51f02190bee1a3832880c30184031816305ce1e3a009c01305f50f760098418875b004c1d643cd80260fc21bfc01308710be600982f88413004c2f04205802608220ffc01307b907f600987b483ef004c3224091802602420aec01302b907d600982048343004c0ff419d802607da098c0130341033600982a7055207dc1c580cc819f0a3411440cd883e10940aa852281472f0405140cb8f722c5c14c812d102e042c222837e80270f3400940ad815a08ea009c0cb028e004a065c4b30027126440684b51066004c40a80ab0962033443a80cb03fa07d4359836b033a1aa2066c0cd019e04c4031816305ce2ce442e44bd82522c845de44bb84221e4225ac00b108512ce006800f101111be0968bb2868b02ac27886ba843f044c10f40c1841a0d141f1407382261cc2009c01300e620b423280c080e704c423780728963004c4198815050a208206dc16501b512be29b8514892b083c071c52501c5059e02080450ef9004e009816701960334067849484070a341124167840607f40608166895b045c2db40c188c603021e6c203019a07f4067813116d2018a060c3cd018112760948b4a827b04b409e449986ae004a24bc16f0b6d07b609481ec892b020c16e806282cf059c098401383fa07d40cb801285f70bec17f81f689030ec4195447f81da052c077447d88c212f222dc14d0275054e0a9811a85a706ec08d415b85a6056a0c3c18708b511ee108852688e72fcc3cc42bd857a042a22dc34d0fd90eb61c083ad03ed) (ReplayFast.packedGroup 6 0x17407083a906da0e1413c84250072017401080e107520db41c08387036a019a03dc0210072017407083a906da0e141c082a904760d2413c807b083e1094229811b08fa06e203dc03900ba01ec04dc00f058d01ee010803900ba01ec07082a907520db41e8879307c2026c08f8279041a0294053899705de28ea053c19f041a045405382810f35029e482893f093a25ba052c0210072017403d80e105520ea41b683d10f260f8404d819f023e084c11d834904e60e141c3824101da04cc07f81c102c605945cd409b841a275c4b88af114da003424e81130a7a2a1a03dc0210072017407083a906da0e141c08387055208ec1a4824104f20834105812308c2092c03e8099065611141fb83fb090601ec0758127176501ee0b1807d041a018c03d80a5024e029c0b2809b0aae059c396416582ca0a042c18946814f2a1c0c28aa2814b01f410680a5014e05942c18a87030b11cc57f416594da0a0449740a780fa097c053892e81e728344eb8a8703ca2a8a04dc18f0435026601082a9088210f42ef81da80bb0174154823f04760c3c0b2813480bb026c02e82a9170a0084172827d08d2119418c830f091e09fc098823b048205940ce838f013203cc0c28217123d06160cf81b1030a085c49141b192322864006811709aa2dac10d418582de061410b8924830b13543e587790c0a16dc023811711f103ce5198a311242285c0b784ac81330084154809b00ba11945c282e5091e09f413f830f063204c411d824102ca06741c7839106de11a4106822b185a09f413f80f3033e02644c38983046a24e204cc099030a241c26a890a830b109c055873d0ef21db43b981ab172a13041cc85690ef617540ed829b08820acc0ad872a81e7067c10b894b11fe253c0c28952813701741548b85004208fc11d8319061e09040b28135033a09f4232828f072209fc079821b0b7a17042ff85a901360efc0af40f3801e0034487409b93ee27cc48889f509aa149201cc0390136017407980cf037d03ce15480f3047605961e4802105520b3c220843d047e0c7c0ed40f381e60aa45c289e700422814172827d08ca0c64187848f033e04c4500819d13fa13541c8838f01331de43ac80990fa904d61b383ac81e70aa41b38363033a0c3c11f409b80720084154809b04fa08ec0708349075214dc1e88387070203cc10580cf04e6197c4fd40f38552026c13e802101c20ea429b8381070e08a455d8957022e019c0b18bed1521026e070809b00720aa407989fb031a08ea079c09b04fe0084154823b0a5e0c94164818d157626f44ab8117021a16642c8853f0c26059409a88e4813700e41548409051e03cc11f831706a900e607080390362026c14689bd0552255c1448209026215cc2b883b5024e106c52e81130aee10e2104c2a90869026e01c81b100420aa413e835701c20ea429b8381019e28744de8ac30156026c2b285670b2e193425941b180420aa411d80e106920c7c18c813104fa0d8c0d8819c82630a3c2b0405d855208ec070831905ba017413e4039826200e40dfc4ed055208ec070818d045100e601082a9007209f41b38363047603841a4831f016a06c6167851680730384154823b06320c7c03582a9091e09fc01082c900ba0a4c2328391071e00e44b181b1159900e60cf81bf1382287c565895b152602ac0b78c090e7a1aa42db85a70072149a0dfc1bf036224020dfc19f037e06c608b81b0837f246c0c2895e836301ac08685910c26018c0338065026b048c3c981db0c7104c61548131026a08ec07082c9060a063450e89bd0526255c05583910712045c08685930aa20f2a0c6c5d301220ecc07e413582620aa413e8357026a28744de89570156045c04d8b63021904d6154827d004203841d48448826301ac1548abb13ae06b42e9879312e20154098827d05f20d5c4788059145a001402680ab0cda0a12098c2a9157606b42e98793047603841d9809081e7148450640d782e2302c31a8492816b067414983a904f90086154802104fa0da41b2823b01c20d241b540b18162002c00288d0816324ac00388ba814b0b444a38aa30502097a03ec00f0012234a032c18d0169008601080a500ca0aa4070840102fa14642854021814a09fc03282a9047614bc11f8325062e0d5410482c9080202441478391071e018c231807d00421344221813102690086031818d047612e411f807d01120c5c1398241170a133c0b180b100422a4455f8a5d046a2aea010c2110042234452f892b132610dc28e40218422035c0778021138a26ac11a89c080430844010854911b5008600380210a2a03cc29d8a8102ca24f2058c2d11735029e2d88115022625c2052c0650552048c11d80e104120d241648259080211ac052819d051e0e4422a806301260caa052c3c5055a15cc1d9850b0526114c20b84d1031a1312032c2a9014e0c0c0328067016206c40df80a5099208ec10482c909a213ec0ce4355847608fc192835489930aa4058827d06d208ec1b5c19d059e133421e43038552306411d80e108020dac13e847f0702094c18144018476088420040a7814e0aa411d84c9035a088423f44c9814e0aa460c80e108020dac13e8381060510de08b81151255100611d8c1900ba0e2418c830388c60c0a053c2a900ce029c39a839104f9035e09384d1086e100407880d711ce))))) (q (q (q (ReplayFast.packedGroup 6 0xc5456083b90209048e33f847508e219d45f88688820b08441068abd15761e9462d8ab881cf0374108846300ca0834235846701ce2b04548820d0422255c4de805d157a2aec1b2811717a6164c585837b14fe041414a827d07120e441df8bec820b08341088abb022e2f4c2c98541025a12340248ab9009a041441c40e786ca0f4414581fd04f90376235820f0422299c107821100ca2b6c4b2846315be037454c403d95e227544b788ef0aba00f206dc253044901ce14584e480cb0194231807280ef02ac352407380ca036c106821108d62afc4ab8a91043e2972032c06500e6048c18c813100ee0b8c13e407780ca01cc0918319064204c42478021063e0e7403b83e501b610241068295054608dc13d819d06de119425b80e7031a059456889ff1386059c567418d841a2b5c56a8a051392059e25480ab0d6d0596106816509e2271c0ef8a0282cb083438586bb0e061c7439282b501860d74284834101fd039e1068a25144e28840738a228247036c1068211158601cc0108abd024613c4242839d033e1c02091c21101b608340398021157a01940918ac102620c9c4fd89bd025a287405580890f820d5c1ec4089821e2d8c10e407780ee022423081648113022410880db041a01cc4de8021157a04b45488ac30c0a05a424284f105d60e7438086eb14fe050460e408988ca01de039802102ce121403b839d031a063c044807300ca0c64098827d046e0a8c6128321091e083c16f819f014a1bbc37a87010de219dc1d38505003209320c7c2e3031b059c242846c82cf01cc01080db041a08440b2831f157a2afc4de8a91041a08441cd8597164a2cb452e416580e6036c10682111582271c1908a03091e289409fc0ab0149048e06d8073041a08441918319158101de242846d00ee01cc0108485073a036c10683211046281450089ff09e2059424784ab027d01de0398021090a0e7406d820d060a01ac2478167024601dc0b78165030b2a5c2788a9482cb1a640ca8724824701ac0918509095605920b3c20d14462b3c56a83451389048e0398021090a0e7406d8065041a084455e8ac315720cac27882a7076a038435d81230e2e16bc4de80430d1505960358073004212141ce848f027f019403983190262083c16f82e304fa08dc052819f01861bbc37a87010de20ad41d382148267067c36c40ff84720a0a073c4f107ca12a425b872481b7036c039403381ce00cc01a86ca81cf1a8401b869a81b7033c14681ad079a09f411b820280e701cc107821100ca0834555828d01c2036c19440e187520ec413e40db841e0844039820d15560a34114820312ca119c230819f07f20b3c0ad80a7079a0e340fb827c814f1bc433b80350d3d0296235819f0d5101ce039807b841e08344aa846515662a3c10f8a5a80e701941468073026a09f41d88501033901ce14683d1079208a416e807303ea080a03bc07709161242032c349068e089c03280a500f60c3c18b834706960f1c1e7836d091e08441068463157e1abc35b847109961ae2032c0a50422083403d830f062e019455e89fb062a2b041a583c7079e0c140398295137a029c35b8a1d025a0a5462386a50a8a14442a986bb091201e2053c211041a26f403289fb027e01fc0778a7f0a6205c407340a58422083403d830f062e27ec4de80ab143901ee1e383cf041a08441078aab00f60b8c039407b878e01ea04cc20d041e000420280f101b6296a03dc20f041a286c1088aab062627e41888ab506960f5c4dd82af017602ac1de86b7155a12a403ac465156501ce13e8131068e0d32010c2a900420174032823b0a5e08fc1928099059e01cc03a81230ba601ec16884ba80f7048c10880b10f2101d622f84f30f2501ce1548065047e0c5c192823b0a5e0264167819d04160a3c13e847f070e033c32f827280cb01741088021055201cc032827d047603841be824106920c1403a807b014a082c09883b3064615cc2b88127088a106c0538ad712c6289c4e48ac501562994005811300060d0c3b0861109120fba053c211014e246c21c8a12814b0174154802100e60194070830500ea01ec13e823b059209fc16a821105260f141c783890876118405280a71446246c50f811709aa1054056cc5d0c31029621d837d15aa258c51389c9159a02ac08b851d11d6048c3c9849b033e1ddc3bc84710edd01ee50280a713cd01d615480e1047609f4146818c80cb0d5c039805d00420aa4070830500ca022405282f9015a01ec16d89c9140a176c0558074815b289c16d85dd162e2d3c25940a58042017416a80e107520db41c083870552018a032c05d05aa00841d4836d070e2dca031c06700ca018a039c07300ba038418283e705520d5c13e82a900ba08ec13f8073048208442dd407380e6003c006891680e70aa4010805d01c20c1403980a5014f0d7c03d40a5801a24541ed895280e70174154807301c209f41ab830507cd01ee3ee86290bba13bc58b83d3088501ce154827f015901761548073047609f4120827f0072017404d8b9a80e701ec01c805d004201cc297846c80e700840cf80a5023e01ec01c805d013603841d4836d070e0f44154823b04f20d5c106843b0b0a029c091824b00e6251c4ba823512e1029e2508792814b00e402e802101c20ea41b6838504f2029420f842508a6046a052c0210072) (ReplayFast.packedGroup 6 0x2b8c56d8965022e047c36786d709821b5436481b309d500be01880fb076200bc14581f50a3d00be018802f01f60ec4091813f026214040fa413f868e075a098c2230061048e01880fb0582137207dc0310efe00bc2328031005e03ec0398123088a15c403280b70516139c18e83b50766036c10781310e4e1c5435c8429141227440558a288263019405b8031005e036c07d8287070601cc1d98123088a15c41da820f0262050438b842b027e1b7c57489d309fe10342bb413182622bb20a0c031005e036c032820f008213fc26c8056827f1304214870e82632b9426a8aea8247019405b803101f60a2c273802f00e60ecc143838304fe036c091857102b22de41fd82df044d048e10783a50e221c6c390872309822ba44b68aed022e10bc15e40fb806203ec01740418852010207dc27d05ba07fa070c40b0da1036e06d8319061e01cc15182370a66088a06dcbd906320c3c03985330451035e09583ec80f301e44b8811314d901e608b855e805f084407880b700ca00bc580813114e5015e05b8429085a1b5c1dd86c6805f015c01783a901c200c403c8347079a01cc06d407983fe00c202bc0e100620a8c0fe402f8422038402e80d7006202dc03280fb05f208ec03c8bd706fa015c120802f141a25c447889d7145a02ac026866c805f03c40918117021a164c29c85f9027e2f7c01783f2827f084400089d50ab223ba091c211122625cc482891d0b2a25ba07dc21101c2017406b803101e202dc032830504fe0a2c1438167074a0e7409f8123028203ec0988117125d03ee57d8aff141a03ec0d28aa2828304345a682110da21b5c36786cd098210a420a8afa827f084437c86fb0de61c0421484c115f625cc37f811700a21b22091c1510f6d0386107821100ca2b6c078813114cd035e06b820f0422299c06b820f0422019456d80f10261035e03280b700620c5c193832500e6084402e807901c20e7406b814112e6084402e8065016e00c418b8327064a01cc03c80e1073a035c0a08123027e2e7c017c21115f6015c0bc867b081e102c3388689005e08a20a0c1230422017403c80fb09e2050209fc211173e015c09f868509e205e64ec804d11e5048e108805d00f2276c0b28977173e048c47a414184222be42238b9f027f08444bc89dd11ee048e02b804d0d0903ee57f84f11601035e108805d00f21c2c39180d713ae2e7c478805712e2013434540e1864e2cfc07d8bc481af103c20586d70e4e06f43fc84ea806302dc1068211006205e402e80b501ae038409f89fb064e0e7456084f1137a04b4375808d0272048c52e413f806205e407080d70422017405a80b7041a0c7c190839d140613c4106898b025a1bac0468139024627b2070c065041a084455d832113f9035e05b820d04222b0c1908a04816b08341088abd064227fa018c17900620834108831f00ca2aec078800101ce297204cc605152100c6106803100ca2b2c108820d041e2ad402e8ad10132258410680f118c6164459887e514c5026609689c6806302dc1068211041e00c455b805d15a6026409689c88133083405b80f100ca2b344b18c630b222cc43f28a6480f3056403c403180d6019401880d701320cbc1e283c9076202d204cc06b0062035c196815900ca083410783d706920d2c5bc846515662a3c0b7809881af0564032821100ba01e62718bfc806301ac07880b7041a08441828079073a05e40188abd09e2035c53f820d0422019455d8723088e2ae452e8c210656048c1d880e90e2e010621686ea806301e40bc80b7073a03840188141016e0e740358065091e04fc27886bb0d161bac0208557031b047c36b413f80d6123c1068a21027e270a0a5c4c10df1038603580b7091e0504070802304750506106814b011a04ec09c81410e021bb40b7818481c3063407084f10e4610b438b40e1841a288407089c2831b083436f86730dd61a942788043138505e6078806509ee083c1068aaf026300040734079841a083c182802100f213bc0d28a8e80f3083c106806500422abc0788305137601e453e843f01d2048c52d40798042302c0b8858b0aaa01e40558a1a80c70e440314123800205e2082c1fd0475039e08a83f081c302ac356866d008a1a9206ec6d10da60fa435e40b788d6039c06e821100ba118c03280b7035a0414098845902ce063c0c6819d072a0ea41d883b501c2048c192848082471424108820f04b2092c1108123032a1c64342871b0e221ad419e80c906e20acc02185f50bae0a72091c21115ea27544b788ef009a048a0cac165032a111c2548afc832b2c0c2548af2831f118c06e80e7016e0414032821100ba06b409884590e3e06340ce83b107660ed419287130e4a1adc21489d9141e02ac517418d8efe02da0b3c3230ad9059657f8b05088e2bda098c257077104160d6834b033a0ec41918bd70f5502de108820d016e119c56040b7816e1214108820d020a28740738065137a04c44fd848f01561adc1a58c17016904c605b8485020a084406e820d01ce0c9418b819d12ae08ec06e8463041a084419d825d04b623943d5804d0d0d02de108820d020a28742318abf01ce03742548ab9016e26f409889fb064a0c5c24c823a8263019403580ab091e1abc23a84710d4e2fc435c41058422118c1068abf01ba017403280e707620a8c11b819d0696)) (q (ReplayFast.packedGroup 6 0x35a01fc03f003100c609689ca803301140008427041a14c400c8001084e049c075803109c608f200cc001003210ac04e8054803300042138127041a14c4022801901de0a9c02a846b033e1e7c380405580020834108812d13790116000820d041e04b44dd40198032049c106853101d600c411f4001841a000400c89c300020064106812709be08340758a9501de05a407881610b422cc4530820d011e257200cc127041a0844107803913762a3c4aa812914fa03bc27b81690781000600c80450002015200fc04d0ce10006008822900ae0044180800108d60bc41fe83f908a230da000c1270422083c4e58129150a083c10888ed0022272c0008965009a089412080eb01e2007c29c8579011e299a02bc3010422083c02b82f715bd015e17b8211041e2b6c54c823514cd015600c8054808b00640228055841e00441088b2315b9011602282650022049c114805504fa0aac29a4055869e0684221401980320146065823e803300445cf8127005e03ac00c803f00a2019410682110072015a028c20d042200e4579403f85ee00fa022c0110449010e06d822905e20bd411e82530ab500fe008822880332f9c008c01904ee0044033846b007e010c0cf820d041e1aa436c86f3008e08fc4dd4043803209dc033846b007e010c0cf80bf041a083c38086d90de610bc5c284431561010e008827700ce006423580bb0172074402183c903e61b64379804500b619da021c20f00aa067c36c87010de61bdc0e4842f073e0a842e7866716b2071424284870dda1bf40ea818902f5006601f801100ce08341078075143602d44dd80f300320b241d5826f05ca0d4c1d780430cda02ac04189f88087004413b80b501e600fc1068075041e26ec033801907560b941d78051151e0b241378353008602b4106820f02d201c404389f8803302d4079803f041e083403a88e304ee0044033846b156e286c438886f042202841e38367033e1bcc37c86f70dde19dc159835b0036006411686c10d2201ac0c840a1816a03cc01f820d00ea083c4dd88e3002209dc60d805112aa028402683370cf1010e34680430d2503ce16681368143004413b803f041a01d410789bb00a202d4471806708d62adc50d887110de049c1088955009a19e433e866d05620e7c055830b045a17ac1ad80a10bae14a433584b50e6a109c28140b584ee004411f81270022019c01f820d041e2a3c302846902d2021455a816f13f102b60938604813b11ac045c19f0df501d613b8011047d019e106803f042209dc008820f047e2aaa031c44715f1017621480430d75015e1088afb12e627644798a89022e03dc25e403f802209dc11f803e80a31a0438680430d6101064ec89dd09e2276a01fc011007e09e401e403f84fe0a34107821115b600fc4b28117021a165c5928a9902be058c03383010a1900fe107821112ca045c000809d007e14fc2cc810c807b0bdc172401184ee084410680510072010402e803d016e004405a8abd063e2b4424b818480230104008842908561b7c02e8211041a014401c844500ae01943f586f28023084410680510072010402e8011085e1b34165871080230174008827f05790146020803d016e0834108820f156e2aac0288ab109e211a455a40578da2015c3664051807a0834107801100ba00bc13f8051088a104c15e8619024e14ac4dd8bbd01d629f2028c04109de09dc21e4041807a0104028820d041e084455580b7156e004402e80630b4501461d980b707c2017401e802f00ca0834108803901da0dd4083839d03e207cc18f8abd14fe048409586c6808302dc02e86d700a21c9c008803d041a08441078041156e2aac031c4d500e9010602e86d7005e00f40328211041a00e427f80eb0a621baa008c20d00ca02dc01e8acd0422083c5578039158e2aec18f8acb09e20e7402e86d705961c8c01786c500c600440458703046e1c5c27f80408117083410783eb028a0aec31585ab049d018e02e8211041a00f4032820f155e00e405b8abb063e0e745668ac7159613c436b895b11ce0bf4345804d1381017601e820d086e083401e806512b6044c52f403d80ca083c14380fb007a095c26c828701f60d24039805d063a0c6c01e8257016e083c0318aef153e125c5054063815a0a1c07d834900e6017418e831b040a0ed41d9803d04ae02dc032827f033e022c07980630c3a1b22079c20f140e2b9c24b8a9a80c7083c20a84d500c628aa045c46500b9018e0a5875a80bb0a1c07d803d04ae09ac032827f0422083c476896500f204342cc853f0116272a01ec0fb069209fc0328211007a01cc02e8079015a083c108806515b62b641d985d901fa2b7202ec0fb051607d41a48073076a0ecc01e802f00ca083c18d8465080e03f422c811f09b203742bb89cc807b03ec110834917b608dc01e83190642018c0ce403d81f60d2401e832300e500f607d8349016e0194108807300ba0ecc01e896f15f22bc457b8af3022e13c40c6403d807a0194108805d08b200bc03c811f01b900f607d834900e608dc1458355042201741108bdb04fe00bc0328001185203b408f803d01e60ffc08a81830d7903ee11382f7020a089c1c480fb068e0674107821100ca2b6c4b2811715b20ecc00080fd023e16b456e40fb82ba2f5c1138389068e06741d983cd016e0194108820f05ee) (q (ReplayFast.packedGroup 6 0x46c00b81bb035e006c108820f002600741068aab00322cf44b2801102b6029a00ec11f002d006600b880b0001005e00d8013041e08444b28017003a00444e585b5084a2b6c00c8117003e23b200ec0110075006600d820d041e08440098aab0022153c00b800112ca2b6c08b8671006616d40188783059e088c02f8026802f000400d820d041e08440098aab0022053458782248003006c106820f0422004c555801715b6004400c8423167a06f400086dd12ca0e4c0a98673006a1a7200cc01b0026083c108896514ce044c009801b0422083c00880010dba2594363815502b619cc01a82d30d39005e00d8013041e08444b280010812299c08c811f0d8d004e02581ad003201640098017005e08fa00bc0130032005c0258211041a00e400d800101da04e433986bf17ae0072009c04b054e00440d68013045100660258beb005e00dc5cb40178022012c5cf80190422006c00b88f713ba06b4000897900b20134339802301d2016a011c01100962e7c00c82110036005c47b89dd12f201340d68059041a00e4011866f00ca2f2c57c80f914e5008e10888f713ba25e40268b01160e000402c8673183e100c0318684802f008c02580190422083401c801b00a206b41db8059002e03a402b8065183e100c020837700a9010610880410d0a1a2c337816509e22bcc07c8a6e80af03a41db8211047a08fc5e58255094630a402a80410d021a1c342868b0cde0fa42438af680ab084402a88ef0d8a1c8c1f487248083084402e804d13aa010402b899680bb08444bb897312de24bc278805781f21b12028c211041a00e409c8017802e014200ec05700ba013449f80f712dd005e01180190422083401c801b000200bc1f081870d7e1bac3478055002e0074339824b0db5015647984f111e9008e108820d0072006c000802300a2019409c811f00a90146028804a80bb236447780f511a5016e0258011005e2fac5f3806c806f012c0d6801b006e1e5c5ad80650002084402ac0790d8d00de11e8beb0495008e108820d007205d401b802308b603aa011c02f004608f201bc04b04a205cc0bb8175090a0064108820d00720004008803700aa00bc046823d17d608fc40786dd0dc619cc04b82a70a26032415c868f017a067437583390d4a0dbc1d0806f0a0a09b202ac0eb0a0606643604037809609440b9817702ea05a4108820d0072006c07880eb172e140c09d8b5f07ba05242018055006e127c028403780b603c4008821101ba1a5c38380370d0d016e07880110422129c1f480dd0d0a1c1434a8037806e0dca02ac00104221814550404b841a006c10880190072012c017805b064e015409c820d042227ec4de8001143a123c03b405580aa03b202dc02f060a08341088ac3137a2af4000839d158213c4375813901da05a403f81d301ca04ec318814f029a1ee4391868b00ba2ed2025c20d0036084400c8ac3137a00e455e823f052a0a9c025805b08962b0202dc23d00aa03bc076830d094a11841a8819280ab0004106821102d20262025c20d0422006401c813900b5006605b823f0032004411482a7052a006405b8211041a00e400d8abd009608341088a1d137a21dc4398abd0002004402a80b300d6043c2c985410c36012421882bf032e1b84371833500ce1b72035c20d042226f450e8055016601ac43b80010022083c37a86f70de2043c19a8593061615042f4809f009101561068211137a00043e0404b841a084450e89bd10ee21cc0008011017627ec0558c470d561ac435785410a8e0de419a85930c42042c2188433056e103c1d080fe803302dc00c827b047d006600880b7097e08441068039003609f415182a706fe0dbc1c5838d0096140c00c8805084900661068211058a00640098aba8097000400882110dba1ba437186e50d3a0e5c1b081ab0bde193c27084090822006460186c6803711ac00d8211041a015401c804b0716016c281847909d1012e025805b800204ca025c0550096019411f804b00ca006c108820d00aa00e400882a30a0608f43e180cd084a107c22b811a8097012c162805b0062052402a8211041a00e4281811c80b7015414a801100860834566820d0022015402189c1042200e4563844b08d22b2a025c01100aa010c108820d007204e411f8b85005e03b40b481d309fe04ec0a78031143e2b1c4fe804b1381006e008801b00aa0d5c23580430422083401c800100b608fc032832100e201d400c87a10a0606f436e86c7081e1b9a00cc001002200c427f801880eb015400d836306ce016c11f830f0b7e0672038c001041a287c4fe80891381019e106821106f20bb202dc46b00360d9c108820d00aa00e4151813508d213f4187833300020044108819f0dea1b6437886f70e020de460d83a10a0a1aa40928351047a030c25186fd06a6022c2438691056e01bc136401b802211ac02a8001041e067c37a86d90de209f4153830d0316306c38082e50cee029428283a7005e08dc36086ef0036093202ac011164601ea022c27d054a12ba01fc2cf040500c6008804500621034208870480630044384840f0e41006636e86e908161b9a000c03f0032083c10880310001011600886d501c21b2a00cc01100322c8c093805501d60004108804480af269c46580f713a9015600c802f00a100ee019867b0cd600ec3384045884e) (ReplayFast.packedGroup 6 0x7c4634009801212ea00ac8d1132604b414c802f0736164c58c85410029012614c807a802b08c400a80488023004405c807114a500460448011012a2642008c089002202861468b22809f0c1c146804e80230224008846701420a3411482e70161004605e8089014202544ce898d01460d7c00840bd817a02260448071017102fe14c85c2811329440448117125102260448990817b0a3432940b98172027c00f898e81772fa4034826300ea067409a831d007902e6520803b0a56166c4cd40b1812a1692054c2991829028e04a89a0814329bc04a8996809f080c114824105ce013c1194093946a0246028899081070a641ef407b8302024c2e2406f8076039c29580f103d5019e0898088809b044c0864043801e02e2009c01301b6010c11e823f054e024201cca65001a24e2009c02100f6004c01c89b500a229ea01cc01300f600e4047806f134500e6009807b08d600e452c8a35009a27ac23480b114ad0136234808314ad00e6009807b009a076401c8942809b076453b401380f608ac02680130142290423482eb14e9004e009898f08d220f44cf4013802604bc28d816d08d202a403340138146004c05cc00d124d028e51b84690145013603d80b9017626a4234804d13c902ee05d800f00ce250410f8465151902ee541846905d62b4205cc07b003e027c05a88fc80f701c403d899100ff007c529407b80f62a54059894c80f701ec4d580b311fd01ee096807f001e01ea03fc07f1285020e0b8808281632e1414a844a815f298400488d4812704b42a1408f9322003c4d54007800e003c00488ce800f292400388da810b26ac00488c8810302bc007856e800303bc075816901e2000203bc28d084901d6145850080db0b44058403585860332016c0070975006e09480d300350076235802d003a00d44cb82eb08ce29c201ac2d5006900de08b8074806b00bc03b808f005a007401b88fb000a231c01a898902d60c2403680618aae16da01ac467006a267a01bc02f011e08ac016801d05d609d40b4816b08ce24dc4f8800511ae02040428093076a12c417d85b8806b05b41838093006a00dc03082e7036e17ec1144077803a01dc02880af9326003447d4077805a007423d859900ee166c233899e81530f0c531408f805a007404f80a1003a0bac04740a385d6298a047c08f0042119c53a40a1932a00844cd408f88ce29aa031c005005d00b600e802d1499017e18280a9083900b602f802d003a26444948a4900c6119c52b4063860e018c528806d851a2ec41014063822e02da02fc02d003a293449483a30bc6119c52b83070f12118c52a402d8142018c00e80a30042293c4c8892914a629240368005119e00b45cf8a5104fe045c02f406d81be023c03681a7022e233c0168a508147007452540a1803a03044944063803a018c52584f91491018e00e8a4d003a292c231802f05a2003406c80af126901460948016807304ac03f401d8146007401c809711fd00e60058051001615fc0f789b1017a018c23089e0803b028c01c81290176028407a8c4f0b0e162458b8b250252023c065846b0039028623380be8073028c0ec80b9014204a405d80c3189e16242c68b250072119c06240cb821203540af40c592a2118c59689848187025c4a440a1825202ec0508958817f14b44be40398bc6172401c82d68147076405180c508ce030c47f890d02da20f41ac8909017e241a061c0a308ce002c065846b0185032e00584ba818b24044d5800b00ee018c4e384611389028e05180bb08ce11ac4bb82eb128d028e0658467025202e424a80bb014622e417588c48147153c135828d01460bac06289808147254418380a28197076405d894305d6119c4b040bf851a02fa064c9d503de2412061c9af00ee276a05ec9b100ee278a05cc0c3004202e406b800f0016001c05e80c9083222d446081290195032606f80c8817b008427c800b001e24044ae80bd01a7034c05b40d7897602e2064c5310192032e627858d0b1d03264ac80bb137d031608a80b6818700bc003800b001e240c4aa88bd018602644b340c388c6153c146854c817f113c27a822e817b04ac00d40bb8016044c036401d9542251c00e89ae811b04ac04640b9813e11ac05c802113b2119c58282eb154902e64e5846715c20bac54c409d81ea027205bc0a5177900c60b78030816b002c01740b383ba00ea04bc03b005e14ac04b810c815b040413040ab800e00ba053c3fd04510296295803a814303d400d409f8256005a000c00107e902760008c308133000424e40978002172a047c00101c502360008bbe811700042ce4089800215f2043c0010fd1020e00087c480ff000421c407b80022eca03bc00108e501d60008b1280e30004133406f80020cc2036c001039901ae00081ca80cf0004177406580020802031c0010189000e000800280bf00045f2405d80022f4202dc0010ad501660008b1480af00041f140558002180a028c0010a4d01360008b3480970004597404189a6130a01dc0010c1500e65e18bfe806f00d404987a2806b0c1c16b8baf0bb6090458581c7177100ce17b8ba080630004593402f80021e42013c001060e2d5a011c0010c0d007e0968016803b044c00581ec803700045a54019822a044c4a5401780022c42009c00108dd004600084770c0d000600080170292)))) (q (q (ReplayFast.packedGroup 5 0x9e007800700e22934000800908c6295425f8991107e109c4948005119e00a4527846703ce295c02a85c70c5e009a015c001000e0024146844d04520bd41708044804b0c1c01d857b0ac614ac023810e8033113400c4007812e001c007800b11fd001e007809700fa009404b800f001601ac0034025806a025c007800b004a0002013c307098e040c0138c151892092412382e9052e2eea012c947123200ac4a98157002e16cc4888127004a2542015c02b005225244a3805900ae2c5c2e38b4300862534231801908ce253c4a58951053e2e0401340439232012405489110022254200cc28d04520b9c00c4035812e167c007c1e30001001e050894a8003000400380711495001e00080711322008403f4001800201c405a894480070d4c138400180e2001c00088ff000602cc4d5400391fe002c01084f9008601bc00189b2800f01c40ec8021006a10640034003851a033c59e847907f1000603880011496000c0098a4d149224a4006805e800700040388a4b0832233c0318928800301c4000800303b22a3a001c00100e226b40078a9b08d60a3454c894500ce2a74226822905ce002c00185e300330b6417f83570089003e02c803b162e160414f812701d603c43f289448003118c00040078b3e00ba000c0710002004c4d78021154a00ec2958bd30226251a000c02100e2001c4db80010032023c00c80d1135500064d98467022a26dc02d8b1f00462d04000805309f202140cd89aa800326e44da89b71362010c2548447011600042e881d3027605243d34007800e01c400c8035001e015c01d854b03ba253a01aca9500ce250a00cc1ad09f20a3406782250f8600d2003c0710032014c27c800700da015c2a5805d11c101b6052806c8033016401d8b170032073c036ca95152604545e940198832167c00c8bd300d900d601a847e80fb003c005894280f7044c4bd407780ee117459e406d9552237c55380f901cd014e05680d908c6014c0a1405f8006178c2e0846303362952021c57502b21ec201cc207147d00560218a36802305dc0bf80248013017c00a802f00120044006808108d224dc09e846b00710056008801513da284c0f08992802b004400a801100da00ba004c00900bf004453081e912650026008800914ba026c0f1400980be0044004807b005e06a404f821880f727b4524833f146d0026004805f002201f404180c100f5020e1ea89eb1252264400680be80fb27b45098049132501ee48780c71261017e0048011002a00bc006801f11f500564c98299025a1f0402f84da8013004400480af005d002600880150012234c4cb807d048a020a004c0150012) (ReplayFast.packedGroup 4 0x1ea008c01b005d00362cf800c800f001c4c8803b0b52001c00889970002263c2348799133d004600380150102001c00881e3132900560008007131e00740008007131e00444ca801508c2267c4c8804f02da018200ac007133a26844c880070046068c23b4011800e00044c78021013e266a003c0510002001c51c8021003e2902006c029119d00261488ba8800f001c0008051146e00540a34007800e00040048051147500260008051124e002402b803b168614ac00c8038800f001c0098001147200342348a6a800f11ac2328469002200040128009000e01445228a3f148e290c0188017010e27a40938357007a2c8c179857300e50096050800680230004049400f851a029a003c0130002001c004805114710036009800c800f00042348013000e28e4535800d85d6292a003c051000e28fc02c8b17040e249a003c46b000e016458b859b00b22d3c58b844f148e005c08681270222070c21084ef0081001e009805b00ae17dc2e38051148a090c51e80170462119409382950882290c2228bce800b2cf401f807680030014038800700010016003807114920014528803712510016015800700e2001452480018002078c0068928800b003c0388007004e29645268001132224a400288cf142200940ab8a57002227aa014c0051251)) (q (ReplayFast.packedGroup 3 0x2fa413182f717ea08a40348075026a142c1728b5f02fa07e42fd8b2a800b001c00a8009051a080c114865307f2001400a828d0ca6001c007854f001a005c04f8018801b003401680b50096230a006c00d097500664b9850f00c9005e552808d11b9001600b80050a4607ec2744017889a0a341148009008a0d5c17387e70032044c283809912dd0056003801b0046005400b401b803609ac5ce8023000e00ec295804d1296012c4bf401b8046001c00d88f100b62cc4010401b803602ac466401b803612ea011c06b000d008603c8bd4803f2a6c4e782eb15cd006602d80b71662032200bc907013a277a00ac0b70132) (q (ReplayFast.packedGroup 2 0xc0008007012e00bc005893a800b025c0034003800607640484003800e000c00889aa8007007400280a1000a00240068003050e2c8a001c07505ee142c009800317d100360028007002611a400680551632003c035801e801f0c14019400d85ee00345f4803d04d204d2006c265050e088a004c0050176) (ReplayFast.packedGroup 0 0xa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19001 : (runProg 6 (evenMask 217) (s19001,get4 s19001 0) p19001).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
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
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h29 h50 h51 h53 h57 h66 h67 h69 h74 h77 h82 h85 h89 h101 h114 h115 h117
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u70 := (R u101 (R u69 (R u65 Z227 65) 69) 101)
  have u71 := (R u101 (R u69 (R u65 Z233 65) 69) 101)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u121 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115) u117 117)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s19001 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z6022,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 Z1652 96),Z7359,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R (R Z2676 u114 114) u115 115),Z3765⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z6582,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1943,Z7592,Z1943,Z1943⟩,Z2988,Z4027⟩,⟨⟨Z1025,(R (R Z6891 u70 70) u71 71),Z1025,Z1025⟩,⟨(R u74 Z2182 74),Z7826,(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3261,(R Z4551 u29 29)⟩,⟨⟨(R u32 Z1430 32),(R Z7029 u70 70),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2375 112),Z3496,Z5359⟩⟩,⟨⟨⟨(R Z165 u3 3),Z6254,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨Z1749,(R Z7449 u77 77),Z1749,Z1749⟩,(R (R Z2782 u114 114) u117 117),Z3824⟩,⟨⟨Z680,Z6684,Z680,Z680⟩,⟨(R Z2003 u37 37),(R Z7712 u89 89),(R Z2003 u37 37),(R Z2003 u37 37)⟩,(R u121 Z3037 121),Z4155⟩,⟨⟨(R (R Z1145 u70 70) u85 85),(R (R Z6943 u70 70) u77 77),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,Z2230,Z3323,Z4715⟩,⟨⟨(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R Z7094 u71 71) u82 82),(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,(R u48 Z2407 48),Z3553,(R Z5463 u29 29)⟩⟩,⟨⟨⟨Z308,(R (R Z6360 u82 82) u89 89),Z308,Z308⟩,⟨Z1818,(R Z7497 u82 82),Z1818,Z1818⟩,(R (R Z2836 u115 115) u117 117),Z3863⟩,⟨⟨Z777,(R Z6725 u70 70),Z777,Z777⟩,⟨(R u112 Z2058 112),Z7752,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3108,(R Z4271 u29 29)⟩,⟨⟨(R u32 Z1215 32),(R Z6967 u70 70),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u48 Z2259 48),Z3384,(R Z5091 u29 29)⟩,⟨⟨Z1570,(R Z7132 u71 71),Z1570,Z1570⟩,(R u48 Z2466 48),Z3641,(R Z5714 u29 29)⟩⟩,⟨⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),(R Z6508 u89 89),(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1854,(R Z7527 u82 82),Z1854,Z1854⟩,(R u121 (R u113 Z2921 113) 121),Z3882⟩,⟨⟨(R (R Z958 u17 17) u51 51),(R Z6836 u89 89),(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u121 Z2115 121),Z7780,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3182,Z4395⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57),(R Z6999 u70 70),(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57),(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57)⟩,(R Z2316 u37 37),Z3439,Z5221⟩,⟨⟨(R u32 Z1628 32),(R Z7160 u71 71),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u112 Z2487 112),Z3704,(R Z5751 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z6046 u70 70) u82 82),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z1656 96),Z7366,(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2734,Z3773⟩,⟨⟨Z565,Z6636,Z565,Z565⟩,⟨(R u101 Z1953 101),Z7614,(R u101 Z1953 101),(R u101 Z1953 101)⟩,Z3006,Z4043⟩,⟨⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u29 29),(R (R Z6897 u70 70) u71 71),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u29 29),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u29 29)⟩,Z2204,(R u48 (R u32 Z3283 32) 48),Z4615⟩,⟨⟨(R u96 Z1446 96),(R (R Z7054 u71 71) u82 82),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2385 112),Z3503,Z5381⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z6274,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R Z7457 u77 77),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,Z2795,Z3830⟩,⟨⟨Z724,Z6696,Z724,Z724⟩,⟨(R u101 Z2015 101),(R Z7723 u89 89),(R u101 Z2015 101),(R u101 Z2015 101)⟩,Z3054,(R Z4211 u29 29)⟩,⟨⟨(R u21 Z1160 21),(R (R (R Z6948 u70 70) u82 82) u89 89),(R u21 Z1160 21),(R u21 Z1160 21)⟩,Z2236,Z3327,(R Z4757 u29 29)⟩,⟨⟨(R u32 Z1534 32),(R Z7103 u71 71),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2428 112),Z3561,(R Z5537 u29 29)⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),(R Z6380 u82 82),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1826,(R (R Z7512 u82 82) u89 89),Z1826,Z1826⟩,Z2864,Z3869⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6737 u71 71) u89 89),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u112 Z2067 112),Z7760,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u121 Z3132 121),(R Z4327 u29 29)⟩,⟨⟨(R u96 Z1229 96),(R (R Z6986 u70 70) u89 89),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2273 112),Z3394,(R Z5138 u29 29)⟩,⟨⟨(R u32 Z1581 32),(R Z7136 u71 71),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u112 Z2474 112),Z3651,(R Z5727 u29 29)⟩⟩,⟨⟨⟨(R u74 (R Z511 u66 66) 74),(R Z6524 u89 89),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1859,(R Z7534 u82 82),Z1859,Z1859⟩,(R u121 (R u113 Z2933 113) 121),Z3886⟩,⟨⟨Z967,Z6845,Z967,Z967⟩,⟨Z2142,Z7790,Z2142,Z2142⟩,Z3207,Z4415⟩,⟨⟨Z1360,(R Z7004 u70 70),Z1360,Z1360⟩,(R u101 Z2335 101),Z3451,(R Z5258 u29 29)⟩,⟨⟨(R u32 Z1633 32),(R Z7307 u82 82),(R u32 Z1633 32),(R u32 Z1633 32)⟩,Z2646,Z3719,Z5775⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z6090 u70 70),Z141,Z141⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z7400 u77 77) u82 82) u89 89),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2754,Z3800⟩,⟨⟨(R Z591 u10 10),Z6650,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1967,(R Z7690 u89 89),Z1967,Z1967⟩,(R (R Z3023 u51 51) u57 57),(R Z4079 u29 29)⟩,⟨⟨Z1095,(R (R Z6921 u70 70) u89 89),Z1095,Z1095⟩,Z2218,(R u112 (R u96 Z3309 96) 112),Z4635⟩,⟨⟨(R u96 Z1456 96),(R (R (R Z7084 u71 71) u82 82) u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2389 112),Z3517,Z5416⟩⟩,⟨⟨⟨Z259,(R (R Z6294 u77 77) u82 82),Z259,Z259⟩,⟨(R (R Z1788 u3 3) u51 51),(R Z7480 u77 77),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,(R (R Z2810 u51 51) u53 53),Z3853⟩,⟨⟨Z738,Z6708,Z738,Z738⟩,⟨(R u48 Z2035 48),Z7737,(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3077,Z4231⟩,⟨⟨Z1173,(R (R Z6953 u70 70) u82 82),Z1173,Z1173⟩,Z2241,Z3335,Z4817⟩,⟨⟨(R u96 Z1548 96),(R (R Z7122 u71 71) u89 89),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2432 112),Z3616,(R Z5607 u29 29)⟩⟩,⟨⟨⟨Z377,(R Z6392 u82 82),Z377,Z377⟩,⟨Z1844,(R (R Z7517 u82 82) u89 89),Z1844,Z1844⟩,Z2869,Z3874⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6796 u82 82),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u112 Z2074 112),Z7764,(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R Z3155 u117 117),Z4355⟩,⟨⟨(R u96 Z1238 96),(R (R Z6990 u70 70) u89 89),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u112 Z2285 112),Z3424,(R Z5142 u29 29)⟩,⟨⟨(R u96 Z1601 96),(R Z7141 u71 71),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R u112 Z2478 112),Z3672,(R Z5743 u29 29)⟩⟩,⟨⟨⟨Z522,Z6535,Z522,Z522⟩,⟨Z1869,(R Z7550 u82 82),Z1869,Z1869⟩,Z2958,Z3991⟩,⟨⟨Z989,Z6864,Z989,Z989⟩,⟨Z2164,Z7818,Z2164,Z2164⟩,Z3222,(R Z4519 u29 29)⟩,⟨⟨Z1380,(R Z7017 u70 70),Z1380,Z1380⟩,(R u48 Z2349 48),Z3456,(R Z5262 u29 29)⟩,⟨⟨(R u96 Z1643 96),(R Z7318 u82 82),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R (R Z2650 u50 50) u51 51),Z3756,Z5857⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z6150 u71 71),Z159,Z159⟩,⟨(R Z1733 u50 50),(R (R Z7443 u77 77) u89 89),(R Z1733 u50 50),(R Z1733 u50 50)⟩,Z2775,Z3817⟩,⟨⟨Z622,Z6670,Z622,Z622⟩,⟨Z1996,(R Z7698 u89 89),Z1996,Z1996⟩,(R u121 Z3029 121),Z4119⟩,⟨⟨Z1114,(R (R (R Z6935 u70 70) u77 77) u89 89),Z1114,Z1114⟩,Z2226,Z3319,Z4659⟩,⟨⟨(R (R Z1514 u85 85) u89 89),(R (R Z7090 u71 71) u82 82),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u48 Z2403 48),Z3524,Z5441⟩⟩,⟨⟨⟨Z264,(R Z6336 u77 77),Z264,Z264⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z7492 u82 82),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,Z2823,Z3859⟩,⟨⟨(R (R Z771 u71 71) u77 77),(R (R Z6720 u70 70) u89 89),(R (R Z771 u71 71) u77 77),(R (R Z771 u71 71) u77 77)⟩,⟨(R u48 Z2045 48),Z7748,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3101,Z4247⟩,⟨⟨(R (R Z1197 u71 71) u85 85),(R (R Z6958 u70 70) u82 82),(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,(R u48 Z2249 48),Z3352,(R Z4926 u29 29)⟩,⟨⟨(R u96 Z1558 96),(R (R Z7126 u71 71) u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2437 112),Z3620,Z5702⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u71 71),Z6446,(R (R Z401 u70 70) u71 71),(R (R Z401 u70 70) u71 71)⟩,⟨Z1848,(R (R Z7521 u82 82) u89 89),Z1848,Z1848⟩,Z2887,Z3878⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z6811,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R (R Z2108 u9 9) u57 57),Z7776,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,Z3167,(R Z4379 u29 29)⟩,⟨⟨(R u96 Z1245 96),(R Z6995 u70 70),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2302,Z3433,(R Z5146 u29 29)⟩,⟨⟨(R u96 Z1606 96),(R Z7154 u71 71),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u112 Z2482 112),Z3686,(R Z5747 u29 29)⟩⟩,⟨⟨⟨(R (R Z538 u3 3) u9 9),Z6544,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u101 (R u69 Z1906 69) 101),(R Z7582 u89 89),(R u101 (R u69 Z1906 69) 101),(R u101 (R u69 Z1906 69) 101)⟩,(R u121 Z2978 121),Z4011⟩,⟨⟨Z1005,(R (R (R Z6886 u70 70) u71 71) u77 77),Z1005,Z1005⟩,⟨Z2176,Z7822,Z2176,Z2176⟩,Z3248,(R Z4535 u29 29)⟩,⟨⟨(R Z1408 u89 89),(R Z7021 u70 70),(R Z1408 u89 89),(R Z1408 u89 89)⟩,(R u48 Z2359 48),Z3489,(R Z5266 u29 29)⟩,⟨⟨(R u96 Z1648 96),Z7353,(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z2672,Z3761,(R Z5988 u89 89)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17),Z6026,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17)⟩,⟨(R u96 Z1653 96),Z7360,(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R (R Z2677 u114 114) u115 115),Z3767⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z6584,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R Z1945 u37 37),Z7593,(R Z1945 u37 37),(R Z1945 u37 37)⟩,(R Z2998 u114 114),Z4031⟩,⟨⟨(R Z1038 u82 82),(R (R Z6892 u70 70) u71 71),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z2183,Z7827,Z2183,Z2183⟩,Z3262,Z4587⟩,⟨⟨(R u32 Z1432 32),(R Z7030 u70 70),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2376 112),Z3498,Z5360⟩⟩,⟨⟨⟨Z186,Z6255,Z186,Z186⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z7450 u77 77),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,(R (R Z2783 u114 114) u117 117),Z3825⟩,⟨⟨(R Z697 u10 10),Z6686,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u101 Z2004 101),(R Z7713 u89 89),(R u101 Z2004 101),(R u101 Z2004 101)⟩,Z3044,Z4195⟩,⟨⟨(R (R (R Z1146 u70 70) u82 82) u85 85),(R (R Z6944 u70 70) u77 77),(R (R (R Z1146 u70 70) u82 82) u85 85),(R (R (R Z1146 u70 70) u82 82) u85 85)⟩,Z2232,Z3324,Z4719⟩,⟨⟨(R u32 Z1531 32),(R (R Z7096 u71 71) u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u48 Z2408 48),Z3555,Z5496⟩⟩,⟨⟨⟨Z309,(R Z6362 u82 82),Z309,Z309⟩,⟨Z1821,(R Z7498 u82 82),Z1821,Z1821⟩,(R (R Z2839 u115 115) u117 117),Z3864⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6728 u70 70),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u112 Z2061 112),Z7753,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R (R (R Z3127 u29 29) u53 53) u57 57),Z4299⟩,⟨⟨(R u32 Z1218 32),(R (R Z6982 u70 70) u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u48 Z2260 48),Z3385,(R Z5104 u29 29)⟩,⟨⟨(R u32 Z1578 32),(R Z7133 u71 71),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u48 Z2471 48),Z3644,(R Z5715 u29 29)⟩⟩,⟨⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),(R Z6512 u89 89),(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1856,(R Z7529 u82 82),Z1856,Z1856⟩,(R u121 (R u113 Z2924 113) 121),Z3883⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6839,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u121 Z2121 121),Z7781,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3184,Z4399⟩,⟨⟨Z1307,(R Z7000 u70 70),Z1307,Z1307⟩,(R u101 Z2326 101),Z3445,(R Z5224 u29 29)⟩,⟨⟨(R u32 Z1629 32),(R Z7161 u71 71),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z3706,(R Z5752 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z6048 u70 70) u82 82),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z1658 96),Z7369,(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2748,Z3774⟩,⟨⟨(R Z586 u10 10),Z6640,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u101 Z1955 101),Z7619,(R u101 Z1955 101),(R u101 Z1955 101)⟩,Z3009,Z4047⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R Z6898 u70 70) u71 71),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,Z2211,(R u48 (R u32 Z3284 32) 48),Z4619⟩,⟨⟨(R u96 Z1450 96),(R Z7058 u71 71),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2386 112),Z3505,Z5404⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z6278,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1765,(R Z7458 u77 77),Z1765,Z1765⟩,Z2796,Z3831⟩,⟨⟨Z735,Z6698,Z735,Z735⟩,⟨(R u101 Z2017 101),Z7734,(R u101 Z2017 101),(R u101 Z2017 101)⟩,Z3055,Z4219⟩,⟨⟨(R u21 Z1161 21),(R (R Z6949 u70 70) u82 82),(R u21 Z1161 21),(R u21 Z1161 21)⟩,Z2238,Z3328,(R Z4773 u29 29)⟩,⟨⟨(R u32 Z1535 32),(R (R Z7118 u71 71) u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2429 112),Z3613,(R Z5540 u29 29)⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R Z6384 u82 82),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1839,(R (R Z7513 u82 82) u89 89),Z1839,Z1839⟩,Z2865,Z3870⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6741 u71 71),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u112 Z2070 112),Z7761,(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R u121 Z3137 121),Z4335⟩,⟨⟨(R u96 Z1232 96),(R (R Z6987 u70 70) u89 89),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 Z2274 112),Z3395,(R Z5139 u29 29)⟩,⟨⟨(R u32 Z1582 32),(R Z7138 u71 71),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2475 112),Z3654,(R Z5730 u29 29)⟩⟩,⟨⟨⟨Z512,(R Z6528 u89 89),Z512,Z512⟩,⟨Z1860,(R Z7537 u82 82),Z1860,Z1860⟩,(R u121 (R u113 Z2936 113) 121),Z3979⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z6847,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z2144,Z7791,Z2144,Z2144⟩,Z3208,Z4419⟩,⟨⟨Z1374,(R Z7006 u70 70),Z1374,Z1374⟩,(R u101 Z2338 101),Z3452,(R Z5259 u29 29)⟩,⟨⟨(R u32 Z1636 32),(R (R Z7309 u82 82) u89 89),(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z2647,Z3721,Z5776⟩⟩⟩,⟨⟨⟨⟨Z152,(R Z6100 u70 70),Z152,Z152⟩,⟨Z1712,(R (R Z7401 u77 77) u82 82),Z1712,Z1712⟩,(R (R Z2757 u50 50) u53 53),Z3810⟩,⟨⟨(R u74 Z593 74),Z6652,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R Z1976 u70 70),(R Z7692 u89 89),(R Z1976 u70 70),(R Z1976 u70 70)⟩,(R (R Z3025 u51 51) u57 57),Z4091⟩,⟨⟨(R u21 Z1101 21),(R Z6925 u70 70),(R u21 Z1101 21),(R u21 Z1101 21)⟩,Z2219,(R u112 (R u96 Z3310 96) 112),Z4639⟩,⟨⟨(R u96 Z1457 96),(R (R Z7085 u71 71) u82 82),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2390 112),Z3519,Z5434⟩⟩,⟨⟨⟨Z261,(R Z6310 u77 77),Z261,Z261⟩,⟨(R (R Z1789 u3 3) u51 51),(R Z7486 u77 77),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,(R (R Z2813 u51 51) u53 53),Z3854⟩,⟨⟨Z739,Z6712,Z739,Z739⟩,⟨(R u48 Z2039 48),Z7738,(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3078,Z4235⟩,⟨⟨Z1192,(R (R Z6955 u70 70) u82 82),Z1192,Z1192⟩,Z2242,Z3337,(R Z4854 u29 29)⟩,⟨⟨(R u96 Z1549 96),(R (R Z7123 u71 71) u89 89),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2433 112),Z3617,(R Z5658 u29 29)⟩⟩,⟨⟨⟨Z378,(R Z6396 u82 82),Z378,Z378⟩,⟨Z1845,(R (R Z7518 u82 82) u89 89),Z1845,Z1845⟩,Z2870,Z3875⟩,⟨⟨Z895,(R Z6799 u82 82),Z895,Z895⟩,⟨(R u112 Z2076 112),Z7765,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3158,Z4359⟩,⟨⟨(R u96 Z1241 96),(R (R Z6991 u70 70) u89 89),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u112 Z2286 112),Z3427,(R Z5143 u29 29)⟩,⟨⟨(R u96 Z1603 96),(R Z7144 u71 71),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u112 Z2479 112),Z3675,(R Z5744 u29 29)⟩⟩,⟨⟨⟨Z531,Z6541,Z531,Z531⟩,⟨Z1870,(R Z7551 u82 82),Z1870,Z1870⟩,Z2959,Z3995⟩,⟨⟨Z992,Z6865,Z992,Z992⟩,⟨(R u74 Z2166 74),Z7819,(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3234,(R Z4523 u29 29)⟩,⟨⟨Z1395,(R Z7018 u70 70),Z1395,Z1395⟩,(R u48 Z2350 48),Z3460,(R Z5263 u29 29)⟩,⟨⟨(R u96 Z1645 96),(R Z7348 u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R (R Z2651 u50 50) u51 51),Z3758,Z5943⟩⟩⟩,⟨⟨⟨⟨Z160,(R Z6158 u71 71),Z160,Z160⟩,⟨(R Z1735 u50 50),(R Z7444 u77 77),(R Z1735 u50 50),(R Z1735 u50 50)⟩,Z2776,Z3820⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u29 29),Z6672,(R (R (R Z644 u5 5) u9 9) u29 29),(R (R (R Z644 u5 5) u9 9) u29 29)⟩,⟨(R Z1998 u37 37),(R Z7700 u89 89),(R Z1998 u37 37),(R Z1998 u37 37)⟩,Z3031,Z4131⟩,⟨⟨(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R Z6936 u70 70) u77 77),(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,Z2227,Z3320,Z4695⟩,⟨⟨(R (R Z1515 u77 77) u89 89),(R (R Z7091 u71 71) u82 82),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,(R u48 Z2404 48),Z3525,(R Z5455 u29 29)⟩⟩,⟨⟨⟨Z267,(R Z6344 u77 77),Z267,Z267⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z7494 u82 82),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,Z2833,Z3860⟩,⟨⟨(R (R Z772 u71 71) u77 77),(R Z6721 u70 70),(R (R Z772 u71 71) u77 77),(R (R Z772 u71 71) u77 77)⟩,⟨(R u48 Z2047 48),Z7749,(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3103,Z4251⟩,⟨⟨(R (R Z1198 u71 71) u85 85),(R (R Z6960 u70 70) u89 89),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,(R u48 Z2253 48),Z3372,(R Z5007 u29 29)⟩,⟨⟨(R u96 Z1559 96),(R Z7128 u71 71),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u48 Z2458 48),Z3632,(R Z5708 u29 29)⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),Z6448,(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,⟨Z1850,(R Z7522 u82 82),Z1850,Z1850⟩,Z2890,Z3879⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R Z6829 u89 89),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R (R Z2109 u9 9) u57 57),Z7777,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,Z3176,Z4383⟩,⟨⟨(R u96 Z1247 96),(R Z6996 u70 70),(R u96 Z1247 96),(R u96 Z1247 96)⟩,Z2305,Z3434,(R Z5147 u29 29)⟩,⟨⟨(R u96 Z1607 96),(R Z7156 u71 71),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u112 Z2483 112),Z3699,(R Z5748 u29 29)⟩⟩,⟨⟨⟨Z545,Z6560,Z545,Z545⟩,⟨(R u101 (R u69 Z1912 69) 101),(R Z7584 u89 89),(R u101 (R u69 Z1912 69) 101),(R u101 (R u69 Z1912 69) 101)⟩,(R u121 Z2979 121),Z4015⟩,⟨⟨Z1014,(R (R (R Z6887 u70 70) u71 71) u82 82),Z1014,Z1014⟩,⟨(R u74 Z2177 74),Z7823,(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3251,(R Z4539 u29 29)⟩,⟨⟨(R Z1409 u89 89),(R Z7022 u70 70),(R Z1409 u89 89),(R Z1409 u89 89)⟩,(R u48 Z2361 48),Z3491,(R Z5267 u29 29)⟩,⟨⟨(R u96 Z1649 96),Z7355,(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2673,Z3762,Z6014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z6028,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z1654 96),Z7361,(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R (R Z2678 u114 114) u115 115),Z3769⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z6600,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R Z1948 u37 37),Z7598,(R Z1948 u37 37),(R Z1948 u37 37)⟩,Z2999,Z4035⟩,⟨⟨(R Z1039 u82 82),(R (R Z6894 u70 70) u71 71),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨Z2189,Z7828,Z2189,Z2189⟩,(R u48 (R u32 Z3274 32) 48),Z4607⟩,⟨⟨(R u96 Z1440 96),(R Z7034 u70 70),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2377 112),Z3500,(R Z5368 u29 29)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z6270,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z7451 u77 77),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,(R (R Z2785 u114 114) u117 117),Z3827⟩,⟨⟨(R u74 Z716 74),Z6688,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u101 Z2006 101),(R Z7714 u89 89),(R u101 Z2006 101),(R u101 Z2006 101)⟩,(R Z3050 u115 115),Z4199⟩,⟨⟨(R (R Z1147 u70 70) u82 82),(R (R Z6945 u70 70) u77 77),(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,Z2233,Z3325,Z4727⟩,⟨⟨(R u32 Z1532 32),(R Z7097 u71 71),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u48 Z2410 48),Z3559,Z5498⟩⟩,⟨⟨⟨Z310,(R Z6368 u82 82),Z310,Z310⟩,⟨Z1822,(R Z7499 u82 82),Z1822,Z1822⟩,Z2840,Z3866⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6729 u70 70),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u112 Z2064 112),Z7758,(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R (R (R Z3130 u29 29) u53 53) u57 57),Z4311⟩,⟨⟨(R u32 Z1219 32),(R (R Z6983 u70 70) u89 89),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u48 Z2261 48),Z3386,(R Z5116 u29 29)⟩,⟨⟨(R u32 Z1579 32),(R Z7134 u71 71),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u112 Z2472 112),Z3645,(R Z5716 u29 29)⟩⟩,⟨⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),(R Z6516 u89 89),(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1857,(R Z7530 u82 82),Z1857,Z1857⟩,(R u121 (R u113 Z2927 113) 121),Z3884⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6841,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z2131 u73 73) u97 97),Z7787,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3202,Z4403⟩,⟨⟨Z1316,(R Z7002 u70 70),Z1316,Z1316⟩,(R u101 Z2329 101),Z3446,(R Z5236 u29 29)⟩,⟨⟨(R u32 Z1631 32),(R Z7168 u71 71),(R u32 Z1631 32),(R u32 Z1631 32)⟩,Z2628,Z3708,Z5770⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z6062 u70 70),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7378,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2749,Z3793⟩,⟨⟨(R Z588 u10 10),Z6644,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u101 Z1956 101),Z7627,(R u101 Z1956 101),(R u101 Z1956 101)⟩,Z3018,Z4055⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u29 29) u53 53),(R (R Z6899 u70 70) u71 71),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u29 29) u53 53),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u29 29) u53 53)⟩,Z2212,(R u112 (R u96 Z3300 96) 112),Z4627⟩,⟨⟨(R u96 Z1451 96),(R (R (R Z7068 u71 71) u77 77) u82 82),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2387 112),Z3506,Z5405⟩⟩,⟨⟨⟨(R Z192 u67 67),Z6282,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1770,(R Z7469 u77 77),Z1770,Z1770⟩,Z2797,Z3832⟩,⟨⟨Z736,Z6700,Z736,Z736⟩,⟨Z2020,Z7735,Z2020,Z2020⟩,Z3056,Z4223⟩,⟨⟨(R u21 Z1164 21),(R (R Z6950 u70 70) u82 82),(R u21 Z1164 21),(R u21 Z1164 21)⟩,Z2239,Z3331,Z4775⟩,⟨⟨(R u96 Z1546 96),(R (R Z7119 u71 71) u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2430 112),Z3614,(R Z5541 u29 29)⟩⟩,⟨⟨⟨Z354,(R Z6388 u82 82),Z354,Z354⟩,⟨Z1840,(R (R Z7515 u82 82) u89 89),Z1840,Z1840⟩,Z2866,Z3871⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6743 u71 71),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u112 Z2071 112),Z7762,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R u121 Z3143 121),Z4339⟩,⟨⟨(R u96 Z1235 96),(R (R Z6988 u70 70) u89 89),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u112 Z2275 112),Z3397,(R Z5140 u29 29)⟩,⟨⟨(R u96 Z1599 96),(R Z7139 u71 71),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2476 112),Z3656,(R Z5733 u29 29)⟩⟩,⟨⟨⟨Z518,(R Z6532 u89 89),Z518,Z518⟩,⟨Z1865,(R Z7547 u82 82),Z1865,Z1865⟩,(R u121 (R Z2942 u89 89) 121),Z3983⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z6849,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R Z2158 u10 10),Z7793,(R Z2158 u10 10),(R Z2158 u10 10)⟩,Z3210,(R Z4471 u29 29)⟩,⟨⟨Z1375,(R Z7008 u70 70),Z1375,Z1375⟩,(R Z2344 u77 77),Z3454,(R Z5260 u29 29)⟩,⟨⟨(R u32 Z1638 32),(R Z7310 u82 82),(R u32 Z1638 32),(R u32 Z1638 32)⟩,Z2648,Z3724,Z5785⟩⟩⟩,⟨⟨⟨⟨Z154,(R Z6130 u71 71),Z154,Z154⟩,⟨Z1723,(R (R Z7404 u77 77) u82 82),Z1723,Z1723⟩,(R (R Z2759 u50 50) u53 53),Z3813⟩,⟨⟨(R u74 Z606 74),Z6664,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z1977,(R Z7693 u89 89),Z1977,Z1977⟩,(R u121 Z3026 121),Z4107⟩,⟨⟨(R u21 Z1102 21),(R Z6931 u70 70),(R u21 Z1102 21),(R u21 Z1102 21)⟩,Z2223,Z3317,Z4643⟩,⟨⟨(R u96 Z1458 96),(R (R Z7086 u71 71) u82 82),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2401,Z3521,Z5439⟩⟩,⟨⟨⟨Z262,(R Z6330 u77 77),Z262,Z262⟩,⟨(R (R Z1791 u3 3) u51 51),(R (R Z7490 u82 82) u89 89),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,Z2821,Z3855⟩,⟨⟨Z740,(R (R Z6713 u70 70) u71 71),Z740,Z740⟩,⟨(R u48 Z2041 48),Z7739,(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3080,Z4239⟩,⟨⟨(R (R Z1195 u71 71) u85 85),(R (R Z6956 u70 70) u82 82),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,(R u48 Z2243 48),Z3339,Z4868⟩,⟨⟨(R u96 Z1556 96),(R (R Z7124 u71 71) u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u112 Z2434 112),Z3618,Z5668⟩⟩,⟨⟨⟨Z379,(R Z6398 u82 82),Z379,Z379⟩,⟨Z1846,(R (R Z7519 u82 82) u89 89),Z1846,Z1846⟩,Z2876,Z3876⟩,⟨⟨Z900,(R Z6802 u82 82),Z900,Z900⟩,⟨Z2083,Z7767,Z2083,Z2083⟩,Z3163,Z4363⟩,⟨⟨(R u96 Z1242 96),(R Z6992 u70 70),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u112 Z2287 112),Z3428,(R Z5144 u29 29)⟩,⟨⟨(R u96 Z1604 96),(R Z7152 u71 71),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u112 Z2480 112),Z3680,(R Z5745 u29 29)⟩⟩,⟨⟨⟨(R (R Z534 u3 3) u9 9),Z6542,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u101 Z1899 101),(R Z7562 u82 82),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2962,Z3999⟩,⟨⟨Z993,Z6867,Z993,Z993⟩,⟨Z2167,Z7820,Z2167,Z2167⟩,Z3235,(R Z4527 u29 29)⟩,⟨⟨Z1404,(R Z7019 u70 70),Z1404,Z1404⟩,(R u48 Z2351 48),Z3465,(R Z5264 u29 29)⟩,⟨⟨(R u96 Z1646 96),(R Z7350 u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R (R Z2652 u50 50) u51 51),Z3759,Z5951⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z6162 u71 71),Z161,Z161⟩,⟨(R Z1736 u50 50),(R Z7446 u77 77),(R Z1736 u50 50),(R Z1736 u50 50)⟩,Z2780,Z3821⟩,⟨⟨Z671,Z6676,Z671,Z671⟩,⟨(R Z1999 u37 37),(R Z7701 u89 89),(R Z1999 u37 37),(R Z1999 u37 37)⟩,Z3032,Z4135⟩,⟨⟨(R (R Z1143 u82 82) u85 85),(R (R Z6939 u70 70) u77 77),(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,Z2228,Z3321,Z4707⟩,⟨⟨(R (R Z1516 u77 77) u85 85),(R (R Z7092 u71 71) u82 82),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,(R u48 Z2405 48),Z3540,(R Z5459 u29 29)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z6352 u82 82),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R Z7495 u82 82),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,(R (R Z2834 u115 115) u117 117),Z3861⟩,⟨⟨(R Z773 u77 77),(R Z6722 u70 70),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u48 Z2048 48),Z7750,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3104,Z4255⟩,⟨⟨(R (R Z1200 u71 71) u85 85),(R Z6961 u70 70),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,(R u48 Z2254 48),Z3375,(R Z5062 u29 29)⟩,⟨⟨(R u96 Z1560 96),(R Z7130 u71 71),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u48 Z2461 48),Z3635,(R Z5712 u29 29)⟩⟩,⟨⟨⟨(R Z404 u71 71),(R Z6494 u89 89),(R Z404 u71 71),(R Z404 u71 71)⟩,⟨Z1851,(R Z7524 u82 82),Z1851,Z1851⟩,Z2891,Z3880⟩,⟨⟨(R (R Z908 u17 17) u50 50),(R Z6832 u89 89),(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z2110,Z7778,Z2110,Z2110⟩,Z3179,Z4387⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R Z6997 u70 70),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,Z2311,Z3436,(R Z5197 u29 29)⟩,⟨⟨(R u96 Z1608 96),(R Z7157 u71 71),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u112 Z2484 112),Z3701,(R Z5749 u29 29)⟩⟩,⟨⟨⟨Z548,Z6568,Z548,Z548⟩,⟨(R (R u101 (R Z1918 u97 97) 101) u117 117),Z7588,(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R u101 (R Z1918 u97 97) 101) u117 117)⟩,Z2984,Z4019⟩,⟨⟨Z1021,(R (R Z6888 u70 70) u71 71),Z1021,Z1021⟩,⟨Z2179,Z7824,Z2179,Z2179⟩,Z3258,(R Z4543 u29 29)⟩,⟨⟨(R u32 Z1419 32),(R Z7025 u70 70),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2363 48),Z3493,Z5277⟩,⟨⟨(R u96 Z1650 96),Z7357,(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2674,Z3763,Z6018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),(R (R Z6042 u70 70) u77 77),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z1655 96),Z7365,(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R Z2679 u115 115),Z3771⟩,⟨⟨(R Z563 u67 67),Z6632,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u101 Z1951 101),Z7613,(R u101 Z1951 101),(R u101 Z1951 101)⟩,Z3005,Z4039⟩,⟨⟨(R Z1041 u82 82),(R (R Z6896 u70 70) u71 71),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z2203,Z7829,Z2203,Z2203⟩,(R u48 (R u32 Z3280 32) 48),Z4611⟩,⟨⟨(R u96 Z1445 96),(R Z7035 u70 70),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2378 112),Z3501,Z5376⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z6272,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R Z7452 u77 77),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,Z2787,Z3829⟩,⟨⟨(R (R Z721 u70 70) u77 77),Z6692,(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,⟨(R u101 Z2014 101),(R Z7719 u89 89),(R u101 Z2014 101),(R u101 Z2014 101)⟩,Z3052,Z4203⟩,⟨⟨Z1148,(R (R Z6946 u70 70) u82 82),Z1148,Z1148⟩,Z2235,Z3326,Z4731⟩,⟨⟨(R u32 Z1533 32),(R Z7100 u71 71),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u48 Z2411 48),Z3560,Z5503⟩⟩,⟨⟨⟨Z320,(R Z6376 u82 82),Z320,Z320⟩,⟨Z1824,(R Z7500 u82 82),Z1824,Z1824⟩,Z2841,Z3868⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z6734 u71 71) u82 82),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u112 Z2065 112),Z7759,(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R (R (R Z3131 u29 29) u53 53) u57 57),Z4315⟩,⟨⟨(R u32 Z1221 32),(R (R Z6985 u70 70) u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2269 112),Z3388,(R Z5127 u29 29)⟩,⟨⟨(R u32 Z1580 32),(R Z7135 u71 71),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2473 112),Z3649,(R Z5720 u29 29)⟩⟩,⟨⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),(R Z6520 u89 89),(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1858,(R Z7532 u82 82),Z1858,Z1858⟩,(R u121 (R u113 Z2930 113) 121),Z3885⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6843,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z2136,Z7789,Z2136,Z2136⟩,Z3205,Z4407⟩,⟨⟨(R (R Z1355 u82 82) u89 89),(R Z7003 u70 70),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,(R u101 Z2332 101),Z3447,(R Z5247 u29 29)⟩,⟨⟨(R u32 Z1632 32),(R Z7297 u77 77),(R u32 Z1632 32),(R u32 Z1632 32)⟩,Z2645,Z3716,Z5772⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z6084 u70 70),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7379,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2750,Z3794⟩,⟨⟨Z590,Z6648,Z590,Z590⟩,⟨(R u101 Z1958 101),(R Z7688 u89 89),(R u101 Z1958 101),(R u101 Z1958 101)⟩,(R (R Z3020 u51 51) u57 57),Z4067⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u29 29) u53 53),(R (R Z6918 u70 70) u82 82),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u29 29) u53 53),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u29 29) u53 53)⟩,Z2217,(R u112 (R u96 Z3306 96) 112),Z4631⟩,⟨⟨(R u96 Z1452 96),(R (R Z7082 u71 71) u82 82),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2388 112),Z3510,Z5414⟩⟩,⟨⟨⟨Z258,Z6290,Z258,Z258⟩,⟨(R Z1786 u51 51),(R Z7470 u77 77),(R Z1786 u51 51),(R Z1786 u51 51)⟩,Z2807,Z3852⟩,⟨⟨Z737,Z6704,Z737,Z737⟩,⟨(R Z2028 u71 71),Z7736,(R Z2028 u71 71),(R Z2028 u71 71)⟩,Z3075,Z4227⟩,⟨⟨Z1167,(R (R Z6952 u70 70) u82 82),Z1167,Z1167⟩,Z2240,Z3333,(R Z4802 u29 29)⟩,⟨⟨(R u96 Z1547 96),(R (R Z7121 u71 71) u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2431 112),Z3615,(R Z5603 u29 29)⟩⟩,⟨⟨⟨Z372,(R Z6390 u82 82),Z372,Z372⟩,⟨Z1841,(R (R Z7516 u82 82) u89 89),Z1841,Z1841⟩,Z2867,Z3873⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z6795 u82 82) u89 89),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u112 Z2073 112),Z7763,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R u121 Z3144 121),Z4351⟩,⟨⟨(R u96 Z1236 96),(R (R Z6989 u70 70) u89 89),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u112 Z2279 112),Z3399,(R Z5141 u29 29)⟩,⟨⟨(R u96 Z1600 96),(R Z7140 u71 71),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2477 112),Z3658,(R Z5738 u29 29)⟩⟩,⟨⟨⟨Z519,Z6533,Z519,Z519⟩,⟨Z1866,(R Z7548 u82 82),Z1866,Z1866⟩,Z2946,Z3987⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z6863,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R Z2162 u10 10),Z7796,(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3211,(R Z4515 u29 29)⟩,⟨⟨Z1376,(R Z7016 u70 70),Z1376,Z1376⟩,Z2348,Z3455,(R Z5261 u29 29)⟩,⟨⟨(R u32 Z1642 32),(R Z7313 u82 82),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R (R Z2649 u50 50) u51 51),Z3733,Z5787⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z6144 u71 71),Z158,Z158⟩,⟨Z1727,(R (R Z7441 u77 77) u89 89),Z1727,Z1727⟩,Z2774,Z3816⟩,⟨⟨Z616,Z6668,Z616,Z616⟩,⟨Z1995,(R Z7696 u89 89),Z1995,Z1995⟩,(R u121 Z3028 121),Z4111⟩,⟨⟨(R u21 Z1105 21),(R (R (R Z6932 u70 70) u77 77) u82 82),(R u21 Z1105 21),(R u21 Z1105 21)⟩,Z2224,Z3318,Z4647⟩,⟨⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R Z7088 u71 71) u82 82),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,(R u48 Z2402 48),Z3522,Z5440⟩⟩,⟨⟨⟨Z263,(R Z6332 u77 77),Z263,Z263⟩,⟨Z1796,(R Z7491 u82 82),Z1796,Z1796⟩,Z2822,Z3857⟩,⟨⟨Z749,(R (R Z6717 u70 70) u82 82),Z749,Z749⟩,⟨(R u48 Z2044 48),Z7740,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3099,Z4243⟩,⟨⟨(R Z1196 u85 85),(R (R Z6957 u70 70) u82 82),(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u48 Z2247 48),Z3351,(R Z4910 u29 29)⟩,⟨⟨(R u96 Z1557 96),(R (R Z7125 u71 71) u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2435 112),Z3619,Z5669⟩⟩,⟨⟨⟨(R (R Z400 u70 70) u71 71),(R Z6400 u82 82),(R (R Z400 u70 70) u71 71),(R (R Z400 u70 70) u71 71)⟩,⟨Z1847,(R (R Z7520 u82 82) u89 89),Z1847,Z1847⟩,Z2879,Z3877⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z6804 u82 82),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R Z2107 u9 9) u57 57),Z7768,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,Z3165,Z4367⟩,⟨⟨(R u96 Z1244 96),(R Z6994 u70 70),(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2295,Z3430,(R Z5145 u29 29)⟩,⟨⟨(R u96 Z1605 96),(R Z7153 u71 71),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u112 Z2481 112),Z3684,(R Z5746 u29 29)⟩⟩,⟨⟨⟨(R (R Z536 u3 3) u9 9),Z6543,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u101 (R u69 Z1901 69) 101),(R Z7578 u89 89),(R u101 (R u69 Z1901 69) 101),(R u101 (R u69 Z1901 69) 101)⟩,Z2965,(R Z4007 u29 29)⟩,⟨⟨Z999,Z6868,Z999,Z999⟩,⟨(R u74 Z2171 74),Z7821,(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3236,(R Z4531 u29 29)⟩,⟨⟨Z1406,(R Z7020 u70 70),Z1406,Z1406⟩,(R u48 Z2352 48),Z3488,(R Z5265 u29 29)⟩,⟨⟨(R u96 Z1647 96),(R Z7352 u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2671,Z3760,Z5966⟩⟩⟩,⟨⟨⟨⟨(R Z164 u3 3),(R Z6166 u71 71),(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R Z1737 u50 50),(R Z7448 u77 77),(R Z1737 u50 50),(R Z1737 u50 50)⟩,(R (R Z2781 u114 114) u117 117),Z3823⟩,⟨⟨Z679,Z6680,Z679,Z679⟩,⟨Z2002,(R Z7704 u89 89),Z2002,Z2002⟩,Z3035,(R Z4147 u29 29)⟩,⟨⟨(R (R (R Z1144 u70 70) u82 82) u85 85),(R (R Z6941 u70 70) u77 77),(R (R (R Z1144 u70 70) u82 82) u85 85),(R (R (R Z1144 u70 70) u82 82) u85 85)⟩,Z2229,Z3322,Z4711⟩,⟨⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R Z7093 u71 71) u82 82),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,(R u48 Z2406 48),Z3542,(R Z5462 u29 29)⟩⟩,⟨⟨⟨(R Z272 u5 5),(R (R Z6357 u82 82) u89 89),(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z7496 u82 82),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,(R (R Z2835 u115 115) u117 117),Z3862⟩,⟨⟨(R (R Z774 u71 71) u77 77),(R Z6724 u70 70),(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,⟨(R u48 Z2050 48),Z7751,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3105,Z4259⟩,⟨⟨(R u32 Z1209 32),(R Z6964 u70 70),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u48 Z2255 48),Z3378,(R Z5077 u29 29)⟩,⟨⟨(R u96 Z1561 96),(R Z7131 u71 71),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u48 Z2462 48),Z3639,(R Z5713 u29 29)⟩⟩,⟨⟨⟨(R u74 Z498 74),(R Z6496 u89 89),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1852,(R Z7526 u82 82),Z1852,Z1852⟩,Z2892,Z3881⟩,⟨⟨Z936,(R Z6835 u89 89),Z936,Z936⟩,⟨(R u121 Z2112 121),Z7779,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3181,Z4391⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57),(R Z6998 u70 70),(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57),(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57)⟩,Z2314,Z3437,(R Z5211 u29 29)⟩,⟨⟨(R u32 Z1627 32),(R Z7158 u71 71),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u112 Z2485 112),Z3703,(R Z5750 u29 29)⟩⟩,⟨⟨⟨Z557,Z6576,Z557,Z557⟩,⟨Z1924,Z7590,Z1924,Z1924⟩,Z2985,Z4023⟩,⟨⟨Z1023,(R (R (R Z6890 u70 70) u71 71) u89 89),Z1023,Z1023⟩,⟨(R u74 Z2180 74),Z7825,(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3260,(R Z4547 u29 29)⟩,⟨⟨(R u32 Z1425 32),(R Z7028 u70 70),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2364 48),Z3495,Z5353⟩,⟨⟨(R u96 Z1651 96),Z7358,(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R (R Z2675 u114 114) u115 115),Z3764,Z6020⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19001 ok19001)
