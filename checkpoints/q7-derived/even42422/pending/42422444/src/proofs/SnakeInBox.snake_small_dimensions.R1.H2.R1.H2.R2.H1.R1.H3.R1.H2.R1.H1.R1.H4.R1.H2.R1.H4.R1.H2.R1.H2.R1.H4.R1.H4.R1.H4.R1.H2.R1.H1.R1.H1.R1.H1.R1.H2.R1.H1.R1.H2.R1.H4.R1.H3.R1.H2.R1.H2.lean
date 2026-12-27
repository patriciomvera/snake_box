import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s24366 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 1117005965339246659) (lf 286731) (lf 286731)) (node (lf 3288670225) (lf 9372026953419035902006) (lf 3288670225) (lf 3288670225)) (node (lf 121510330785989) (lf 76973733101580) (lf 121510330785989) (lf 121510330785989)) (lf 3440913)) (node (node (lf 43433863553039) (lf 6198808653873847435288) (lf 43433863553039) (lf 43433863553039)) (node (lf 1548475) (lf 141296371941384) (lf 1548475) (lf 1548475)) (node (lf 6241869853) (lf 90162503909396) (lf 6241869853) (lf 6241869853)) (lf 3195205)) (node (node (lf 48929945346069) (lf 7379535384781250838556) (lf 48929945346069) (lf 48929945346069)) (node (lf 2105521) (lf 88520753217558) (lf 2105521) (lf 2105521)) (node (lf 876619) (lf 7453367401470543560740) (lf 876619) (lf 876619)) (lf 3309943)) (node (node (lf 1315079681447600162) (lf 7379508369780556333096) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 14832738507) (lf 7453124191697502322696) (lf 14832738507) (lf 14832738507)) (lf 13946306041455445884986) (lf 963856087935901724))) (node (node (node (lf 40134926082057) (lf 1117024657037197379) (lf 40134926082057) (lf 40134926082057)) (node (lf 12550856851) (lf 9372080998813587701818) (lf 12550856851) (lf 12550856851)) (node (lf 14967038163) (lf 738668406630416398) (lf 14967038163) (lf 14967038163)) (lf 3522841)) (node (node (lf 26939175854089) (lf 7379481339386699038744) (lf 26939175854089) (lf 26939175854089)) (node (lf 12685107381) (lf 1157540562351046668) (lf 12685107381) (lf 12685107381)) (node (lf 16980353181) (lf 945863679390810132) (lf 16980353181) (lf 16980353181)) (lf 3440973)) (node (node (lf 6107389981) (lf 9298113862040845713436) (lf 6107389981) (lf 6107389981)) (node (lf 112163609419908) (lf 1157562554194542628) (lf 112163609419908) (lf 112163609419908)) (node (lf 8523702319) (lf 1125990074984349732) (lf 8523702319) (lf 8523702319)) (lf 3539325)) (node (node (lf 57727112241189) (lf 9150512894450206359592) (lf 57727112241189) (lf 57727112241189)) (node (lf 14966972619) (lf 909801896485896200) (lf 14966972619) (lf 14966972619)) (lf 16980599029) (lf 1116979577060089886))) (node (node (node (lf 900812294652502148) (lf 6641530507245635469328) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1499191) (lf 9372081013107238862932) (lf 1499191) (lf 1499191)) (node (lf 14564384921) (lf 909805195020779534) (lf 14564384921) (lf 14564384921)) (lf 3309861)) (node (node (lf 1237139) (lf 7526983236581629083676) (lf 1237139) (lf 1237139)) (node (lf 4228243487) (lf 882794047180668942) (lf 4228243487) (lf 4228243487)) (node (lf 14966972575) (lf 738672809240461334) (lf 14966972575) (lf 14966972575)) (lf 3375457)) (node (node (lf 120957017759884) (lf 6862972508620426952734) (lf 120957017759884) (lf 120957017759884)) (node (lf 14564270277) (lf 141300398473284) (lf 14564270277) (lf 14564270277)) (node (lf 139104933028053) (lf 134148204068902) (lf 139104933028053) (lf 139104933028053)) (lf 981863889644052496)) (node (node (lf 1523884) (lf 9150485876150976970798) (lf 1523884) (lf 1523884)) (node (lf 14027448521) (lf 9224317867551502254088) (lf 14027448521) (lf 14027448521)) (lf 2105597) (lf 900815587818102830))) (node (node (node (lf 9887797121271134789642) (lf 8043555114444149587984) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 3825541145) (lf 137449759055994) (lf 3825541145) (lf 3825541145)) (node (lf 138003542139091) (lf 9224281842053018107918) (lf 138003542139091) (lf 138003542139091)) (lf 3457327)) (node (node (lf 1252047977422454807) (lf 7822194192156302082076) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 466993) (lf 141300398063636) (lf 466993) (lf 466993)) (node (lf 1777873) (lf 9002920917566147346454) (lf 1777873) (lf 1777873)) (lf 3162479)) (node (node (lf 8191210140627843072142) (lf 8043681222930297585694) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13826097355) (lf 1157562557281550418) (lf 13826097355) (lf 13826097355)) (node (lf 1684415537855774774) (lf 1126007667170279492) (lf 1684415537855774774) (lf 1684415537855774774)) (lf 981868287690563608)) (node (node (lf 1433647) (lf 9298113875234985246772) (lf 1433647) (lf 1433647)) (node (lf 120410819158163) (lf 738667307118788620) (lf 120410819158163) (lf 120410819158163)) (lf 3449251) (lf 1116992771199516707)))) (node (node (node (node (lf 1196164) (lf 1135023662652096547) (lf 1196164) (lf 1196164)) (node (lf 11879702697) (lf 8043699252721969889338) (lf 11879702697) (lf 11879702697)) (node (lf 134705007206597) (lf 9002893890470824935436) (lf 134705007206597) (lf 134705007206597)) (lf 3178773)) (node (node (lf 96217938927759) (lf 9371648634557661675544) (lf 96217938927759) (lf 96217938927759)) (node (lf 16845889723) (lf 141296639574028) (lf 16845889723) (lf 16845889723)) (node (lf 8389369933) (lf 90166933094420) (lf 8389369933) (lf 8389369933)) (lf 3342661)) (node (node (lf 84628054252200188107210760) (lf 8855274910680699322396) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 614467) (lf 1125988427595989014) (lf 614467) (lf 614467)) (node (lf 16174915757) (lf 882795694837497892) (lf 16174915757) (lf 16174915757)) (lf 3449251)) (node (node (lf 99517413499013) (lf 8043600163634562908200) (lf 99517413499013) (lf 99517413499013)) (node (lf 14832738501) (lf 74769340989448) (lf 14832738501) (lf 14832738501)) (lf 139105067032763) (lf 1116978477548462108))) (node (node (node (lf 92918464454789) (lf 1144050653250650179) (lf 92918464454789) (lf 92918464454789)) (node (lf 12483723410) (lf 9150548940839411433544) (lf 12483723410) (lf 12483723410)) (node (lf 999917878962176150) (lf 1125977980355641358) (lf 999917878962176150) (lf 999917878962176150)) (lf 3293467)) (node (node (lf 82209907429036952849072140) (lf 9371765728147973521432) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685058221) (lf 88520082243596) (lf 12685058221) (lf 12685058221)) (node (lf 6376087583) (lf 111058593857556) (lf 6376087583) (lf 6376087583)) (lf 3457359)) (node (node (lf 6107389963) (lf 9298140883638609985564) (lf 6107389963) (lf 6107389963)) (node (lf 1695945) (lf 115459526115366) (lf 1695945) (lf 1695945)) (node (lf 1974385) (lf 1098986069003108390) (lf 1974385) (lf 1974385)) (lf 684626312694005776)) (node (node (lf 97318121808009) (lf 9150566937645734903848) (lf 97318121808009) (lf 97318121808009)) (node (lf 999913480378728590) (lf 1125974681820905480) (lf 999913480378728590) (lf 999913480378728590)) (lf 8523833463) (lf 783718698635870248))) (node (node (node (lf 5033271307) (lf 7822122127965194256400) (lf 5033271307) (lf 5033271307)) (node (lf 11437512784544570728486) (lf 9372026971011221946454) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 16711885001) (lf 78073244729358) (lf 16711885001) (lf 16711885001)) (lf 3227943)) (node (node (lf 46731190542357) (lf 8855148809891132719132) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819325103) (lf 1157540562485264398) (lf 12819325103) (lf 12819325103)) (node (lf 761945) (lf 909809593067290646) (lf 761945) (lf 761945)) (lf 3490145)) (node (node (lf 1302559) (lf 7822230222052832739358) (lf 1302559) (lf 1302559)) (node (lf 114912455598217) (lf 945866983227408458) (lf 114912455598217) (lf 114912455598217)) (node (lf 138555110105300) (lf 137447141720102) (lf 138555110105300) (lf 138555110105300)) (lf 1143993478645309456)) (node (node (lf 1351112876781576204) (lf 9150512897748741242926) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 16174948557) (lf 1098953083788886024) (lf 16174948557) (lf 16174948557)) (lf 3187075) (lf 981880382318559267))) (node (node (node (lf 112711552868493) (lf 7379508356586416799760) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416639145) (lf 88519813005320) (lf 12416639145) (lf 12416639145)) (node (lf 138003676356811) (lf 1098956382189453326) (lf 138003676356811) (lf 138003676356811)) (lf 3408183)) (node (node (lf 100615582834835) (lf 7379481341585722294300) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564857) (lf 10805379092) (lf 1564857) (lf 1564857)) (node (lf 1712289) (lf 945838393039405078) (lf 1712289) (lf 1712289)) (lf 3285391)) (node (node (lf 270361) (lf 8855392005370522796062) (lf 270361) (lf 270361)) (node (lf 44535388921925) (lf 141303619698804) (lf 44535388921925) (lf 44535388921925)) (node (lf 113643749955257345633878072) (lf 9002956974950468698186) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 1134990677303123992)) (node (node (lf 11142112670088899641358) (lf 9372026952319524274228) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 119860996235410) (lf 675616912469835788) (lf 119860996235410) (lf 119860996235410)) (lf 3178761) (lf 981894675969933347)))) (node (node (node (node (lf 11074117765) (lf 1117010363385823299) (lf 11074117765) (lf 11074117765)) (node (lf 11879686289) (lf 9371900854828492554298) (lf 11879686289) (lf 11879686289)) (node (lf 1098997070630109380) (lf 909804097522712588) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3162391)) (node (node (lf 95668115996815) (lf 8043492068447412797464) (lf 95668115996815) (lf 95668115996815)) (node (lf 4094124061) (lf 1157515273583230988) (lf 4094124061) (lf 4094124061)) (node (lf 14832853197) (lf 107756703236116) (lf 14832853197) (lf 14832853197)) (lf 3457353)) (node (node (lf 972865490711134344) (lf 7822320292945868685340) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1459208065542299714) (lf 90168610832420) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 16107798700) (lf 9002920925262728740900) (lf 16107798700) (lf 16107798700)) (lf 3195259)) (node (node (lf 98967590576260) (lf 7379535391378320605224) (lf 98967590576260) (lf 98967590576260)) (node (lf 5436465227) (lf 9224047651573859532808) (lf 5436465227) (lf 5436465227)) (lf 1144052860663316666) (lf 819741998096760862))) (node (node (node (lf 110512261111941) (lf 5829855753602429288464) (lf 110512261111941) (lf 110512261111941)) (node (lf 11363464596172608667668) (lf 9372062992111659581512) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 8120901717) (lf 738668406764765198) (lf 8120901717) (lf 8120901717)) (lf 3359007)) (node (node (lf 97316511015053) (lf 8043735262827291246616) (lf 97316511015053) (lf 97316511015053)) (node (lf 16980091053) (lf 1157507577135939598) (lf 16980091053) (lf 16980091053)) (node (lf 14967070935) (lf 7919697940) (lf 14967070935) (lf 14967070935)) (lf 3277139)) (node (node (lf 1270064576834289674) (lf 9372062967922403770396) (lf 1270064576834289674) (lf 1270064576834289674)) (node (lf 1646665) (lf 10805493798) (lf 1646665) (lf 1646665)) (node (lf 2007157) (lf 111057654333478) (lf 2007157) (lf 2007157)) (lf 711647910458277904)) (node (node (lf 96768365985928) (lf 9372080988917983051816) (lf 96768365985928) (lf 96768365985928)) (node (lf 5436465169) (lf 9002893888271801679880) (lf 5436465169) (lf 5436465169)) (lf 1153061709118423230) (lf 981877083783626787))) (node (node (node (lf 1155085) (lf 6862900443329807499280) (lf 1155085) (lf 1155085)) (node (lf 1515577) (lf 9298276025712291807322) (lf 1515577) (lf 1515577)) (node (lf 1794139) (lf 882783599270068238) (lf 1794139) (lf 1794139)) (lf 3375401)) (node (node (lf 1243039678521868309) (lf 6641584557038233780252) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 12819292319) (lf 1125988427059118094) (lf 12819292319) (lf 12819292319)) (node (lf 1827033) (lf 1125982378402299926) (lf 1827033) (lf 1827033)) (lf 3195235)) (node (node (lf 4228112399) (lf 7527109338470707314718) (lf 4228112399) (lf 4228112399)) (node (lf 58829979623499) (lf 141300801011786) (lf 58829979623499) (lf 58829979623499)) (node (lf 138554908508340) (lf 909834884787814468) (lf 138554908508340) (lf 138554908508340)) (lf 711652308504789016)) (node (node (lf 12684992677) (lf 9371909855430677545006) (lf 12684992677) (lf 12684992677)) (node (lf 16174948497) (lf 639588115450806284) (lf 16174948497) (lf 16174948497)) (lf 3252619) (lf 1116988373153112110))) (node (node (node (lf 918820095555379332) (lf 7822320286348798918672) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12416622745) (lf 738678858701897736) (lf 12416622745) (lf 12416622745)) (node (lf 1126021967399051474) (lf 1125977980356444174) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3375425)) (node (node (lf 118209782210711) (lf 7822230220953321111580) (lf 118209782210711) (lf 118209782210711)) (node (lf 1548473) (lf 137449758998548) (lf 1548473) (lf 1548473)) (node (lf 194620672196642) (lf 9224470997635414523926) (lf 194620672196642) (lf 194620672196642)) (lf 3482023)) (node (node (lf 1319065) (lf 9298140884738121613342) (lf 1319065) (lf 1319065)) (node (lf 100344237589254090412032012) (lf 6051162634893771505672) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140754200232120) (lf 111058594103370) (lf 140754200232120) (lf 140754200232120)) (lf 711654507528044572)) (node (node (lf 1450033) (lf 9150485880549023481910) (lf 1450033) (lf 1450033)) (node (lf 46734814781461) (lf 738667307253137420) (lf 46734814781461) (lf 46734814781461)) (lf 3178765) (lf 981896874993221667)))) (node (node (node (node (lf 1122313) (lf 1117012562409111619) (lf 1122313) (lf 1122313)) (node (lf 16174686353) (lf 9298140900131284402234) (lf 16174686353) (lf 16174686353)) (node (lf 65426781003799) (lf 945832894541742092) (lf 65426781003799) (lf 65426781003799)) (lf 3326231)) (node (node (lf 113261375897743) (lf 6862945483724127797272) (lf 113261375897743) (lf 113261375897743)) (node (lf 8389107765) (lf 882794047046451212) (lf 8389107765) (lf 8389107765)) (node (lf 16980353237) (lf 134148203528212) (lf 16980353237) (lf 16980353237)) (lf 3244363)) (node (node (lf 2080612363) (lf 9371873816738053865500) (lf 2080612363) (lf 2080612363)) (node (lf 112713432342661) (lf 90170758856740) (lf 112713432342661) (lf 112713432342661)) (node (lf 8523751503) (lf 945846089620799524) (lf 8523751503) (lf 8523751503)) (lf 3309947)) (node (node (lf 1324087979945549858) (lf 7822320299542938452008) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 12322848423588720623630) (lf 7748371176069194350600) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 14020102025499227619388) (lf 927828389891694622))) (node (node (node (lf 110512261243017) (lf 7822104113566684741648) (lf 110512261243017) (lf 110512261243017)) (node (lf 12685058213) (lf 9371909873022863589454) (lf 12685058213) (lf 12685058213)) (node (lf 8120901657) (lf 738668411193950222) (lf 8120901657) (lf 8120901657)) (lf 3178789)) (node (node (lf 7674566190327676371080) (lf 9372080980121890029592) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8523341883) (lf 1157515273717448718) (lf 8523341883) (lf 8523341883)) (node (lf 14967038159) (lf 738672804811276310) (lf 14967038159) (lf 14967038159)) (lf 3424597)) (node (node (lf 4093878285) (lf 7895963155152276619294) (lf 4093878285) (lf 4093878285)) (node (lf 12101460473106039078920) (lf 909834887673495620) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 68727329169461) (lf 115455700910118) (lf 68727329169461) (lf 68727329169461)) (lf 837748700024881168)) (node (node (lf 12550791341) (lf 9150404811357684154414) (lf 12550791341) (lf 12550791341)) (node (lf 7583965257) (lf 9002920909869565952008) (lf 7583965257) (lf 7583965257)) (lf 1056893) (lf 819749694678155308))) (node (node (node (lf 42334217805837) (lf 6420223621556246741008) (lf 42334217805837) (lf 42334217805837)) (node (lf 8120639543) (lf 9372081028500401651824) (lf 8120639543) (lf 8120639543)) (node (lf 8255135827) (lf 7748542316153569624078) (lf 8255135827) (lf 8255135827)) (lf 3457325)) (node (node (lf 30238650343447) (lf 7600815248872875294748) (lf 30238650343447) (lf 30238650343447)) (node (lf 17114325151) (lf 141298250317844) (lf 17114325151) (lf 17114325151)) (node (lf 1810649) (lf 882787998256103446) (lf 1810649) (lf 1810649)) (lf 3342691)) (node (node (lf 855771900802154638) (lf 8855274911780210950174) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 99740291233316286277107722) (lf 141301337882706) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 66528440148023) (lf 945863681806843972) (lf 66528440148023) (lf 66528440148023)) (lf 900803493190197272)) (node (node (lf 1548461) (lf 9371765743541136310324) (lf 1548461) (lf 1548461)) (node (lf 1522266157712302146) (lf 639588119879991308) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 3318163) (lf 981883680853491747))) (node (node (node (lf 1171471) (lf 9372026932528314974224) (lf 1171471) (lf 1171471)) (node (lf 16711622809) (lf 945844441561317384) (lf 16711622809) (lf 16711622809)) (node (lf 1810525) (lf 82470351585300) (lf 1810525) (lf 1810525)) (lf 3506497)) (node (node (lf 963870386419859607) (lf 6863008536317934354460) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 1515697) (lf 141297310810134) (lf 1515697) (lf 1515697)) (node (lf 66527500509225) (lf 90166933110820) (lf 66527500509225) (lf 66527500509225)) (lf 3342709)) (node (node (lf 1351717) (lf 7600842277067709333544) (lf 1351717) (lf 1351717)) (node (lf 14027432139) (lf 9002641686692668473352) (lf 14027432139) (lf 14027432139)) (node (lf 68727731871803) (lf 1126010965705277514) (lf 68727731871803) (lf 68727731871803)) (lf 837755297094647836)) (node (node (lf 7583703087) (lf 9371909859828724056118) (lf 7583703087) (lf 7583703087)) (node (lf 102762089264516544363790356) (lf 909804095509151756) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3211535) (lf 954876376337989667))))) (node (node (node (node (node (lf 548875) (lf 1144027563506122787) (lf 548875) (lf 548875)) (node (lf 7583703081) (lf 9372062982216054931510) (lf 7583703081) (lf 7583703081)) (node (lf 134705007206611) (lf 1125976880844161036) (lf 134705007206611) (lf 134705007206611)) (lf 3457297)) (node (node (lf 43433863667727) (lf 6862891440528599253016) (lf 43433863667727) (lf 43433863667727)) (node (lf 16845873339) (lf 1125988426656464904) (lf 16845873339) (lf 16845873339)) (node (lf 6241820749) (lf 882795691481792532) (lf 6241820749) (lf 6241820749)) (lf 3227973)) (node (node (lf 31337759285257) (lf 7527109337371195686940) (lf 31337759285257) (lf 31337759285257)) (node (lf 2105505) (lf 141297311350806) (lf 2105505) (lf 2105505)) (node (lf 8255266891) (lf 7748515306650433257508) (lf 8255266891) (lf 8255266891)) (lf 3342711)) (node (node (lf 99517413531813) (lf 7822230227550390878248) (lf 99517413531813) (lf 99517413531813)) (node (lf 121509793849485) (lf 9224011622776840503304) (lf 121509793849485) (lf 121509793849485)) (lf 13946297033705294348346) (lf 981870486713819164))) (node (node (node (lf 1188972293469110281) (lf 1144046255204073507) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 102266796671122) (lf 8855365006862502707272) (lf 102266796671122) (lf 102266796671122)) (node (lf 122609976631447) (lf 78067875872782) (lf 122609976631447) (lf 122609976631447)) (lf 3195163)) (node (node (lf 26939175837705) (lf 7822230218754297856024) (lf 26939175837705) (lf 26939175837705)) (node (lf 12685107373) (lf 88520082128908) (lf 12685107373) (lf 12685107373)) (node (lf 1826911) (lf 945866977925742612) (lf 1826911) (lf 1826911)) (lf 3457357)) (node (node (lf 3959676939) (lf 9371900838335818137628) (lf 3959676939) (lf 3959676939)) (node (lf 116561655931012) (lf 107762944606246) (lf 116561655931012) (lf 116561655931012)) (node (lf 8523472943) (lf 909834881834975270) (lf 8523472943) (lf 8523472943)) (lf 3359103)) (node (node (lf 57727112241161) (lf 9371873823335123632168) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893197967) (lf 945830694041731080) (lf 13893197967) (lf 13893197967)) (lf 16980549853) (lf 1134993975837745182))) (node (node (node (lf 900812294652559497) (lf 6862891436130552741904) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 34638307581975) (lf 9150566962934502342742) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564368585) (lf 945833992576614414) (lf 14564368585) (lf 14564368585)) (lf 3326245)) (node (node (lf 14161207443) (lf 7600770212876601507868) (lf 14161207443) (lf 14161207443)) (node (lf 8523341871) (lf 1157532865903755278) (lf 8523341871) (lf 8523341871)) (node (lf 17114587295) (lf 738672810179985430) (lf 17114587295) (lf 17114587295)) (lf 3408225)) (node (node (lf 120958896832669) (lf 8043564129339985739806) (lf 120958896832669) (lf 120958896832669)) (node (lf 13490495625) (lf 1126007669787672644) (lf 13490495625) (lf 13490495625)) (node (lf 139104933028021) (lf 7919697958) (lf 139104933028021) (lf 139104933028021)) (lf 981863889644314640)) (node (node (lf 1523886) (lf 7896134300734210031662) (lf 1523886) (lf 1523886)) (node (lf 16174948559) (lf 1098953083654569992) (lf 16174948559) (lf 16174948559)) (lf 2105593) (lf 918829986596020270))) (node (node (node (lf 95117487743109) (lf 7379481334988652527632) (lf 95117487743109) (lf 95117487743109)) (node (lf 8120639529) (lf 725156514947497992) (lf 8120639529) (lf 8120639529)) (node (lf 138003542139083) (lf 945833994053369870) (lf 138003542139083) (lf 138003542139083)) (lf 3506479)) (node (node (lf 1252047979033067543) (lf 8043555121041219354652) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1056825) (lf 111061479538708) (lf 1056825) (lf 1056825)) (node (lf 2105561) (lf 909809596020375574) (lf 2105561) (lf 2105561)) (lf 3211631)) (node (node (lf 1318945) (lf 8043699237328807100446) (lf 1318945) (lf 1318945)) (node (lf 14631403723) (lf 141303619682408) (lf 14631403723) (lf 14631403723)) (node (lf 2039929) (lf 9224471022924181962820) (lf 2039929) (lf 2039929)) (lf 981868287690825752)) (node (node (lf 3288719399) (lf 9371900851529957670964) (lf 3288719399) (lf 3288719399)) (node (lf 119861130461395) (lf 76968364245004) (lf 119861130461395) (lf 119861130461395)) (lf 3482023) (lf 1144014369366392867)))) (node (node (node (node (lf 9463472261) (lf 1144030862041055299) (lf 9463472261) (lf 9463472261)) (node (lf 11879702673) (lf 8043708259921224646714) (lf 11879702673) (lf 11879702673)) (node (lf 9003002018649834406084) (lf 882782500697964556) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3277077)) (node (node (lf 113810124972175) (lf 6198817661073102192664) (lf 113810124972175) (lf 113810124972175)) (node (lf 2056379) (lf 725162012774154252) (lf 2056379) (lf 2056379)) (node (lf 6241755165) (lf 1098968476816801812) (lf 6241755165) (lf 6241755165)) (lf 3375433)) (node (node (lf 84628054252200188107194376) (lf 9150422815860589019164) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 680003) (lf 1157562553255018518) (lf 680003) (lf 680003)) (node (lf 16980222125) (lf 9224254832549881741348) (lf 16980222125) (lf 16980222125)) (lf 3473785)) (node (node (lf 98967590600869) (lf 8855256902879259574312) (lf 98967590600869) (lf 98967590600869)) (node (lf 13758931085) (lf 74773770174472) (lf 13758931085) (lf 13758931085)) (lf 140204578660539) (lf 1144000075715338268))) (node (node (node (lf 110510650499205) (lf 1144052852273938467) (lf 110510650499205) (lf 110510650499205)) (node (lf 12483739794) (lf 9150566955237920948296) (lf 12483739794) (lf 12483739794)) (node (lf 1777753) (lf 7453160223793056235534) (lf 1777753) (lf 1777753)) (lf 3326235)) (node (node (lf 82209907429036952849072136) (lf 7379535382582227583000) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12685058205) (lf 1125988426924900364) (lf 12685058205) (lf 12685058205)) (node (lf 6376054815) (lf 1126010965704917012) (lf 6376054815) (lf 6376054815)) (lf 3162451)) (node (node (lf 1270046982769180682) (lf 9371927859933582409756) (lf 1270046982769180682) (lf 1270046982769180682)) (node (lf 1761481) (lf 141301337702438) (lf 1761481) (lf 1761481)) (node (lf 13577380161131920359472) (lf 107760058925094) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 702640709056036880)) (node (node (lf 101716168319113) (lf 9371927866530652176424) (lf 101716168319113) (lf 101716168319113)) (node (lf 1712209) (lf 7453367386077380771848) (lf 1712209) (lf 1712209)) (lf 115457138711704186634616894) (lf 900812289283219496))) (node (node (node (lf 122891) (lf 8043483056850111528976) (lf 122891) (lf 122891)) (node (lf 12416639127) (lf 9372081014206750490710) (lf 12416639127) (lf 12416639127)) (node (lf 14564270233) (lf 1125977980355788814) (lf 14564270233) (lf 14564270233)) (lf 3260711)) (node (node (lf 46732801155093) (lf 9150296715071022415900) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819325087) (lf 88520216346638) (lf 12819325087) (lf 12819325087)) (node (lf 761937) (lf 945838390623125526) (lf 761937) (lf 761937)) (lf 3514795)) (node (node (lf 2080563215) (lf 8043591150937750011934) (lf 2080563215) (lf 2080563215)) (node (lf 972891882211803272) (lf 945866981079924810) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 138555110105268) (lf 7748542345840383574084) (lf 138555110105268) (lf 138555110105268)) (lf 1143993478645571600)) (node (node (lf 11068316686594672459788) (lf 9371873826633658515502) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14027432081) (lf 9224470989938833129480) (lf 14027432081) (lf 14027432081)) (lf 3195139) (lf 981880382318731310))) (node (node (node (lf 95118293049477) (lf 7822230214356251344912) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416639129) (lf 141296371138568) (lf 12416639129) (lf 12416639129)) (node (lf 138003407855819) (lf 78073245270030) (lf 138003407855819) (lf 138003407855819)) (lf 3424567)) (node (node (lf 118207768879251) (lf 8043564128240474112028) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564849) (lf 17247830036) (lf 1564849) (lf 1564849)) (node (lf 9445732885817342951584) (lf 9224317875248083648534) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3408241)) (node (node (lf 270353) (lf 9371900839435329765406) (lf 270353) (lf 270353)) (node (lf 51132458688581) (lf 1157562559563251828) (lf 51132458688581) (lf 51132458688581)) (node (lf 140754200461528) (lf 945866980341727306) (lf 140754200461528) (lf 140754200461528)) (lf 1143997876691820568)) (node (node (lf 11879702671) (lf 9372080995515052818484) (lf 11879702671) (lf 11879702671)) (node (lf 119861130453138) (lf 7748308127873434304524) (lf 119861130453138) (lf 119861130453138)) (lf 3211529) (lf 1080973869248479299)))) (node (node (node (node (lf 13221601413) (lf 1144031961552699427) (lf 13221601413) (lf 13221601413)) (node (lf 16174686381) (lf 9371909862027747311674) (lf 16174686381) (lf 16174686381)) (node (lf 1098999269653364932) (lf 9002920912068589207564) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3211543)) (node (node (lf 113260302041231) (lf 6420223625954293252120) (lf 113260302041231) (lf 113260302041231)) (node (lf 8389107771) (lf 76968364351500) (lf 8389107771) (lf 8389107771)) (node (lf 16980353243) (lf 111055640772628) (lf 16980353243) (lf 16980353243)) (lf 3539273)) (node (node (lf 972878685320454294) (lf 8043681221830785957916) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1459212463588810818) (lf 882795697723179044) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 138554572898476) (lf 909817292601770020) (lf 138554572898476) (lf 138554572898476)) (lf 3219847)) (node (node (lf 30239724216359) (lf 8043618178033072422952) (lf 30239724216359) (lf 30239724216359)) (node (lf 6375989323) (lf 738665108229881864) (lf 6375989323) (lf 6375989323)) (lf 138555311210682) (lf 837756396002107422))) (node (node (node (lf 92919001391241) (lf 6420151563962208682000) (lf 92919001391241) (lf 92919001391241)) (node (lf 11363716799950966136868) (lf 9372081006510169096264) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5973385241) (lf 7231862345302922264590) (lf 5973385241) (lf 5973385241)) (lf 3408159)) (node (node (lf 114908697059469) (lf 9150539907251877609496) (lf 114908697059469) (lf 114908697059469)) (node (lf 16980091037) (lf 738668406630522894) (lf 16980091037) (lf 16980091037)) (node (lf 14967070927) (lf 137447141605396) (lf 14967070927) (lf 14967070927)) (lf 3293523)) (node (node (lf 1946329101) (lf 9372080982320913285148) (lf 1946329101) (lf 1946329101)) (node (lf 57730333745221) (lf 17247944742) (lf 57730333745221) (lf 57730333745221)) (node (lf 68727597867093) (lf 1098989367538040870) (lf 68727597867093) (lf 68727597867093)) (lf 756683906732064784)) (node (node (lf 101166412497032) (lf 8043618180232095678508) (lf 101166412497032) (lf 101166412497032)) (node (lf 5436448841) (lf 9224254817156718952456) (lf 5436448841) (lf 5436448841)) (lf 140754602934462) (lf 1080956277062393896))) (node (node (node (lf 24740957921293) (lf 7379409277394614468624) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825655861) (lf 9372063002007264231514) (lf 3825655861) (lf 3825655861)) (node (lf 6376087635) (lf 9002893891570336563214) (lf 6376087635) (lf 6376087635)) (lf 3424553)) (node (node (lf 1243039680132481045) (lf 6862945485923151052828) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 17114325175) (lf 1157562552718147598) (lf 17114325175) (lf 17114325175)) (node (lf 1827025) (lf 7453367393773962166294) (lf 1827025) (lf 1827025)) (lf 3228003)) (node (node (lf 6375596047) (lf 7600896314765679738910) (lf 6375596047) (lf 6375596047)) (node (lf 99740291233317385855918146) (lf 141300801126474) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1135043461982617780) (lf 9224281871739832057924) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 756688304778575896)) (node (node (lf 11611185293) (lf 9150666020136072118318) (lf 11611185293) (lf 11611185293)) (node (lf 8855378520966094717072) (lf 7231763265011608305676) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3260675) (lf 1135002771931029550))) (node (node (node (lf 918828891648401540) (lf 7896107262643771342864) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16711622837) (lf 88519813152776) (lf 16711622837) (lf 16711622837)) (node (lf 1126021967399051466) (lf 738672804676943892) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3408193)) (node (node (lf 819742003801809042) (lf 8043591149838238384156) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1548465) (lf 738678859641421846) (lf 1548465) (lf 1548465)) (node (lf 66528037642313) (lf 882795691481808932) (lf 66528037642313) (lf 66528037642313)) (lf 3506545)) (node (node (lf 1319057) (lf 9371927861033094037534) (lf 1319057) (lf 1319057)) (node (lf 12249052440094493458444) (lf 630578717172793352) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 2056315) (lf 1126010965705162826) (lf 2056315) (lf 2056315)) (lf 756690503801831452)) (node (node (lf 3288719405) (lf 9371846809433940754486) (lf 3288719405) (lf 3288719405)) (node (lf 64327135158293) (lf 7453223273088327909388) (lf 64327135158293) (lf 64327135158293)) (lf 3195149) (lf 981896874993221699)))) (node (node (node (node (lf 22541666230281) (lf 1135026961187029027) (lf 22541666230281) (lf 22541666230281)) (node (lf 12550856885) (lf 9371927876426256826426) (lf 12550856885) (lf 12550856885)) (node (lf 103367511432038939215151126) (lf 9224317869750525509644) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3408153)) (node (node (lf 1187857) (lf 7379454317788934766616) (lf 1187857) (lf 1187857)) (node (lf 4094009373) (lf 1157532865769537548) (lf 4094009373) (lf 4094009373)) (node (lf 14832803997) (lf 7919157268) (lf 14832803997) (lf 14832803997)) (lf 3293515)) (node (node (lf 3959676957) (lf 8043735265026314502172) (lf 3959676957) (lf 3959676957)) (node (lf 117111478853765) (lf 141298250874916) (lf 117111478853765) (lf 117111478853765)) (node (lf 8523751471) (lf 9224317882944665042980) (lf 8523751471) (lf 8523751471)) (lf 3391869)) (node (node (lf 1324087980348203042) (lf 7896107275837910876200) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 14027448523) (lf 738665113598590984) (lf 14027448523) (lf 14027448523)) (lf 114852675792889672658288700) (lf 954849988058570782))) (node (node (node (lf 756688309946753156) (lf 8043465042451602014224) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 16443220149) (lf 9150666037728258162766) (lf 16443220149) (lf 16443220149)) (node (lf 14564384981) (lf 738668412133474318) (lf 14564384981) (lf 14564384981)) (lf 3195173)) (node (node (lf 7674638256168252850316) (lf 6346391615862070296604) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4228309039) (lf 88520215805966) (lf 4228309039) (lf 4228309039)) (node (lf 17114587351) (lf 7231862349700968775702) (lf 17114587351) (lf 17114587351)) (lf 3424599)) (node (node (lf 6241361933) (lf 8043537107742221467678) (lf 6241361933) (lf 6241361933)) (node (lf 12101532535098593320968) (lf 945863684692525124) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1675407239156768852) (lf 1098993765584617510) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 900799095143686160)) (node (node (lf 12483674284) (lf 8043618181331607306286) (lf 12483674284) (lf 12483674284)) (node (lf 5436416017) (lf 909801899438981128) (lf 5436416017) (lf 5436416017)) (lf 1056889) (lf 954857684640038947))) (node (node (node (lf 9887652997286160605194) (lf 7379454313390888255504) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 3825639465) (lf 9372081032898448162936) (lf 3825639465) (lf 3825639465)) (node (lf 8255135819) (lf 909805197034340366) (lf 8255135819) (lf 8255135819)) (lf 3506477)) (node (node (lf 47830836387863) (lf 8043537106642709839900) (lf 47830836387863) (lf 47830836387863)) (node (lf 516145) (lf 10804838420) (lf 516145) (lf 516145)) (node (lf 1810641) (lf 9224254824853300346902) (lf 1810641) (lf 1810641)) (lf 3178857)) (node (node (lf 999887088878010510) (lf 9150422816960100646942) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 99740291233317385788735498) (lf 1157559258746617938) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826975031351) (lf 9224317900536851087428) (lf 69826975031351) (lf 69826975031351)) (lf 918817891968114712)) (node (node (lf 1417357) (lf 8043618184630142189620) (lf 1417357) (lf 1417357)) (node (lf 1522266157846519874) (lf 9002650696090946486284) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 3326211) (lf 1144013269854871604))) (node (node (node (lf 25839664226315) (lf 9372062961325334003728) (lf 25839664226315) (lf 25839664226315)) (node (lf 1531963) (lf 88519813693448) (lf 1531963) (lf 1531963)) (node (lf 6241869909) (lf 1098960780235292692) (lf 6241869909) (lf 6241869909)) (lf 3522881)) (node (node (lf 963870386419851410) (lf 7379517370382741323804) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1515681) (lf 882794047717539862) (lf 1515681) (lf 1515681)) (node (lf 1621357445551554600) (lf 1098968476816818212) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3211639)) (node (node (lf 10773132750418941878306) (lf 8855220874082240544808) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 114912724082829) (lf 6051171642093026263048) (lf 114912724082829) (lf 114912724082829)) (node (lf 69827243630651) (lf 115456640614482) (lf 69827243630651) (lf 69827243630651)) (lf 900805692213190684)) (node (node (lf 3288703017) (lf 8855419040162426601526) (lf 3288703017) (lf 3288703017)) (node (lf 102762974726248130400518164) (lf 945832893064986636) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3244303) (lf 963883575726948419))))) (node (node (node (node (node (lf 141841429446666) (lf 1144027563506122819) (lf 141841429446666) (lf 141841429446666)) (node (lf 7583703057) (lf 9372080996614564446262) (lf 7583703057) (lf 7583703057)) (node (lf 134704470319301) (lf 7453367388276404027404) (lf 134704470319301) (lf 134704470319301)) (lf 3490065)) (node (node (lf 9961593105863934074890) (lf 7379400274593406222360) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 1564859) (lf 725157614727577612) (lf 1564859) (lf 1564859)) (node (lf 8389369941) (lf 909817289648668692) (lf 8389369941) (lf 8389369941)) (lf 3260741)) (node (node (lf 48929945329673) (lf 7822257242551085383708) (lf 48929945329673) (lf 48929945329673)) (node (lf 9445588753034933305504) (lf 1098966829831716886) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16980517069) (lf 882795693897973796) (lf 16980517069) (lf 16980517069)) (lf 3408249)) (node (node (lf 95119098552453) (lf 7379517376979811090472) (lf 95119098552453) (lf 95119098552453)) (node (lf 13758980237) (lf 675614712372822024) (lf 13758980237) (lf 13758980237)) (lf 13946306040904549089338) (lf 981870486714081308))) (node (node (node (lf 1188989886728896521) (lf 1144046255204073539) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 12483739828) (lf 9371873840927309676616) (lf 12483739828) (lf 12483739828)) (node (lf 14430134423) (lf 909805195020632078) (lf 14430134423) (lf 14430134423)) (lf 3244315)) (node (node (lf 44531361882121) (lf 9150395792063801491480) (lf 44531361882121) (lf 44531361882121)) (node (lf 12685107357) (lf 141296640262156) (lf 12685107357) (lf 12685107357)) (node (lf 6376087631) (lf 111057654333460) (lf 6376087631) (lf 6376087631)) (lf 3490125)) (node (node (lf 6107160587) (lf 8855419025868775440412) (lf 6107160587) (lf 6107160587)) (node (lf 116561924366468) (lf 111061479538726) (lf 116561924366468) (lf 116561924366468)) (node (lf 1648386740367212590) (lf 945863679390810150) (lf 1648386740367212590) (lf 1648386740367212590)) (lf 3383707)) (node (node (lf 57727112224777) (lf 8855401018067335692328) (lf 57727112224777) (lf 57727112224777)) (node (lf 122609439694991) (lf 1098953083654029320) (lf 122609439694991) (lf 122609439694991)) (lf 9445872513900345000124) (lf 1144001175226703902))) (node (node (node (lf 1006739467) (lf 7379400270195359711248) (lf 1006739467) (lf 1006739467)) (node (lf 65424633159703) (lf 9371927891819419615318) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711885013) (lf 78072305205262) (lf 16711885013) (lf 16711885013)) (lf 3162407)) (node (node (lf 1728659) (lf 7895918118056491204636) (lf 1728659) (lf 1728659)) (node (lf 8523341855) (lf 909815644944941070) (lf 8523341855) (lf 8523341855)) (node (lf 778333) (lf 9224110709665224228886) (lf 778333) (lf 778333)) (lf 3440993)) (node (node (lf 990895282853224588) (lf 8855220868584682405918) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 14027399305) (lf 1157562556342026308) (lf 14027399305) (lf 14027399305)) (node (lf 136905641074869) (lf 134148338384934) (lf 136905641074869) (lf 136905641074869)) (lf 1080943082922860560)) (node (node (lf 1417261) (lf 8043708253324154880046) (lf 1417261) (lf 1417261)) (node (lf 14027448465) (lf 74774710386696) (lf 14027448465) (lf 14027448465)) (lf 2105585) (lf 927837185984806947))) (node (node (node (lf 112709673787525) (lf 8043564121643404345360) (lf 112709673787525) (lf 112709673787525)) (node (lf 8120639513) (lf 1157502079175065608) (lf 8120639513) (lf 8120639513)) (node (lf 122610245066955) (lf 9002956941965119864846) (lf 122610245066955) (lf 122610245066955)) (lf 3391797)) (node (node (lf 1252047979033116695) (lf 9297933718055750565916) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 96718788214909369626001440) (lf 115459526115348) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1777825) (lf 9224281846451064619030) (lf 1777825) (lf 1777825)) (lf 3244399)) (node (node (lf 270367) (lf 8043708244528061857822) (lf 270367) (lf 270367)) (node (lf 14631420107) (lf 17247944808) (lf 14631420107) (lf 14631420107)) (node (lf 66528440393833) (lf 1126007667170394180) (lf 66528440393833) (lf 66528440393833)) (lf 1080947480969371672)) (node (node (lf 4228243495) (lf 9150566944242804670516) (lf 4228243495) (lf 4228243495)) (node (lf 981902380739747986) (lf 909804095509004300) (lf 981902380739747986) (lf 981902380739747986)) (lf 3514795) (lf 1144014369366499382)))) (node (node (node (node (lf 11074084997) (lf 981902372551442467) (lf 11074084997) (lf 11074084997)) (node (lf 16174686383) (lf 8043735281518988918842) (lf 16174686383) (lf 16174686383)) (node (lf 990910679573217476) (lf 9224254819355742208012) (lf 990910679573217476) (lf 990910679573217476)) (lf 3293461)) (node (node (lf 113811198713999) (lf 6862900447727854010392) (lf 113811198713999) (lf 113811198713999)) (node (lf 4094124085) (lf 1157507577001721868) (lf 4094124085) (lf 4094124085)) (node (lf 8389369885) (lf 90167872618516) (lf 8389369885) (lf 8389369885)) (lf 3408201)) (node (node (lf 119307280507017) (lf 9297996768450533867548) (lf 119307280507017) (lf 119307280507017)) (node (lf 1613893) (lf 90162503909409) (lf 1613893) (lf 1613893)) (node (lf 16913400012) (lf 7748542328248197529636) (lf 16913400012) (lf 16913400012)) (lf 3506553)) (node (node (lf 94569275629700) (lf 9150404808059149271080) (lf 94569275629700) (lf 94569275629700)) (node (lf 8117504253868195217548) (lf 6051207670890045292552) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139654890217690) (lf 783713199668355102))) (node (node (node (lf 92919001325701) (lf 1144052852273938499) (lf 92919001325701) (lf 92919001325701)) (node (lf 1482805) (lf 9371927884122838220872) (lf 1482805) (lf 1482805)) (node (lf 5973401685) (lf 7748308128972945932302) (lf 5973401685) (lf 5973401685)) (lf 3473693)) (node (node (lf 82209907429036952849055752) (lf 8043618169236979400728) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16980091061) (lf 88520215658510) (lf 16980091061) (lf 16980091061)) (node (lf 6375989279) (lf 115455700910100) (lf 6375989279) (lf 6375989279)) (lf 3195219)) (node (node (lf 1270064574955225098) (lf 9372026939125384740892) (lf 1270064574955225098) (lf 1270064574955225098)) (node (lf 1761487) (lf 10805379110) (lf 1761487) (lf 1761487)) (node (lf 16174948529) (lf 1126007667169984550) (lf 16174948529) (lf 16174948529)) (lf 702640711203520528)) (node (node (lf 828759099802157192) (lf 9372026945722454507560) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 5436465229) (lf 7748515291257270468616) (lf 5436465229) (lf 5436465229)) (lf 140754603163870) (lf 918826688061136936))) (node (node (node (lf 5033287691) (lf 9371648630159615164432) (lf 5033287691) (lf 5033287691)) (node (lf 12819292311) (lf 9150666044325327929434) (lf 12819292311) (lf 12819292311)) (node (lf 16711884953) (lf 7453367389375915655182) (lf 16711884953) (lf 16711884953)) (lf 3309863)) (node (node (lf 46732801187861) (lf 9297870667660967264284) (lf 46732801187861) (lf 46732801187861)) (node (lf 17114325179) (lf 141296774479886) (lf 17114325179) (lf 17114325179)) (node (lf 106390194915959185433296928) (lf 1098960780235423766) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3539297)) (node (node (lf 4228112407) (lf 6863008537417445982238) (lf 4228112407) (lf 4228112407)) (node (lf 1663051) (lf 1157540566511796298) (lf 1663051) (lf 1663051)) (node (lf 1135043461982617780) (lf 909834883848290372) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 702645107102547992)) (node (node (lf 11879686309) (lf 8855401021365870575662) (lf 11879686309) (lf 11879686309)) (node (lf 16174948553) (lf 1125974681821560840) (lf 16174948553) (lf 16174948553)) (lf 3219847) (lf 1080959575597105187))) (node (node (node (lf 112711552966797) (lf 9371765723749927010320) (lf 112711552966797) (lf 112711552966797)) (node (lf 16711622839) (lf 725162012505718792) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956933029675210) (lf 1125977980356329486) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3473719)) (node (node (lf 118208171548823) (lf 9371729701549977747484) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564833) (lf 141303619682324) (lf 1564833) (lf 1564833)) (node (lf 876611) (lf 82471291781142) (lf 876611) (lf 876611)) (lf 3441009)) (node (node (lf 1319071) (lf 8855419026968287068190) (lf 1319071) (lf 1319071)) (node (lf 42336231399437) (lf 141304022384758) (lf 42336231399437) (lf 42336231399437)) (node (lf 140754200461496) (lf 9224317903835385970762) (lf 140754200461496) (lf 140754200461496)) (lf 1143997876692082712)) (node (node (lf 12819226767) (lf 8043618185729653817398) (lf 12819226767) (lf 12819226767)) (node (lf 1744981) (lf 675616916899020812) (lf 1744981) (lf 1744981)) (lf 3293449) (lf 1117002666804314179)))) (node (node (node (node (lf 13221798021) (lf 1080983764853276707) (lf 13221798021) (lf 13221798021)) (node (lf 11879653521) (lf 8855419042361449857082) (lf 11879653521) (lf 11879653521)) (node (lf 1098999269854716100) (lf 909804098462236684) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 3277079)) (node (node (lf 113261375783055) (lf 6641584554839210524696) (lf 113261375783055) (lf 113261375783055)) (node (lf 4094074925) (lf 88520081588236) (lf 4094074925) (lf 4094074925)) (node (lf 14832853149) (lf 115454224154644) (lf 14832853149) (lf 14832853149)) (lf 3162443)) (node (node (lf 7969822190145161576584) (lf 8043699236229295472668) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1459212463857246274) (lf 909817295487451172) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 16913105068) (lf 9224281854147646013476) (lf 16913105068) (lf 16913105068)) (lf 3244411)) (node (node (lf 10846928735012546469922) (lf 9371783751342576058408) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 5302214671) (lf 7231862342004387381256) (lf 5302214671) (lf 5302214671)) (lf 139654822838458) (lf 837756396606275614))) (node (node (node (lf 110511187435657) (lf 6862873421732043227152) (lf 110511187435657) (lf 110511187435657)) (node (lf 12416622757) (lf 9372081008709192351820) (lf 12416622757) (lf 12416622757)) (node (lf 8120901705) (lf 7453223274187839537166) (lf 8120901705) (lf 8120901705)) (lf 3440927)) (node (node (lf 114908697059465) (lf 9298113859841822457880) (lf 114908697059465) (lf 114908697059465)) (node (lf 4228341815) (lf 738678859104550926) (lf 4228341815) (lf 4228341815)) (node (lf 17114587355) (lf 134148338384916) (lf 17114587355) (lf 17114587355)) (lf 3342675)) (node (node (lf 4093878293) (lf 6715371534432717832222) (lf 4093878293) (lf 4093878293)) (node (lf 57729259970569) (lf 137449758998566) (lf 57729259970569) (lf 57729259970569)) (node (lf 68727597867061) (lf 111058593857574) (lf 68727597867061) (lf 68727597867061)) (lf 783705503086960656)) (node (node (lf 101166882300040) (lf 9372026947921477763116) (lf 101166882300040) (lf 101166882300040)) (node (lf 7583965261) (lf 7748542312855034740744) (lf 7583965261) (lf 7583965261)) (lf 2105473) (lf 1116985074618228776))) (node (node (node (lf 42333143965709) (lf 7895918111459421437968) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825655849) (lf 9372081016405773746266) (lf 3825655849) (lf 3825655849)) (node (lf 67626072694859) (lf 882783600209592334) (lf 67626072694859) (lf 67626072694859)) (lf 3457321)) (node (node (lf 1243039680132513813) (lf 7379454319987958022172) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 12819226783) (lf 88520752545812) (lf 12819226783) (lf 12819226783)) (node (lf 2105567) (lf 7748515298953851863062) (lf 2105567) (lf 2105567)) (lf 3260771)) (node (node (lf 6375858207) (lf 7822257243650597011486) (lf 6375858207) (lf 6375858207)) (node (lf 99739700883462732043010058) (lf 1126010968322555978) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69827109511255) (lf 945863680867319876) (lf 69827109511255) (lf 69827109511255)) (lf 783709902542848024)) (node (node (lf 1417381) (lf 9372026949020989390894) (lf 1417381) (lf 1417381)) (node (lf 1728595) (lf 7453124193896525578252) (lf 1728595) (lf 1728595)) (lf 3285391) (lf 1144009971319816227))) (node (node (node (lf 918828892453732493) (lf 8043681215233716191248) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416524441) (lf 882794046778015752) (lf 12416524441) (lf 12416524441)) (node (lf 1126020867820241098) (lf 82465922400276) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3440961)) (node (node (lf 963857191877664914) (lf 9150395794262824747036) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 1548449) (lf 1157515274254319638) (lf 1548449) (lf 1548449)) (node (lf 66528037642281) (lf 909817289648685092) (lf 66528037642281) (lf 66528037642281)) (lf 3178869)) (node (node (lf 303139) (lf 9372026940224896368670) (lf 303139) (lf 303139)) (node (lf 12249052440094493409292) (lf 7453115184498247565320) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 69827377979483) (lf 1098989367672602698) (lf 69827377979483) (lf 69827377979483)) (lf 783712101566103580)) (node (node (lf 3288719401) (lf 9371900852629469298742) (lf 3288719401) (lf 3288719401)) (node (lf 48933972254741) (lf 738667311682322444) (lf 48933972254741) (lf 48933972254741)) (lf 3244301) (lf 1117004865827602499)))) (node (node (node (node (lf 40133852274697) (lf 1144034160575987747) (lf 40133852274697) (lf 40133852274697)) (node (lf 12282405011) (lf 9372026955618059157562) (lf 12282405011) (lf 12282405011)) (node (lf 14564384979) (lf 76973733642252) (lf 14564384979) (lf 14564384979)) (lf 3424537)) (node (node (lf 9346855575561) (lf 7895963151853741735960) (lf 9346855575561) (lf 9346855575561)) (node (lf 8389107757) (lf 909815644810723340) (lf 8389107757) (lf 8389107757)) (node (lf 16980353229) (lf 137447141064724) (lf 16980353229) (lf 16980353229)) (lf 3342667)) (node (node (lf 6107160605) (lf 8855392004271011168284) (lf 6107160605) (lf 6107160605)) (node (lf 117111747289221) (lf 141298250989604) (lf 117111747289221) (lf 117111747289221)) (node (lf 7583948847) (lf 90167873175588) (lf 7583948847) (lf 7583948847)) (lf 3416479)) (node (node (lf 1384489) (lf 9371846801737359360040) (lf 1384489) (lf 1384489)) (node (lf 114912858300559) (lf 9224110701968642834440) (lf 114912858300559) (lf 114912858300559)) (lf 14020102025499227422780) (lf 981871586225446942))) (node (node (node (lf 900803498022609028) (lf 5829873768000938803216) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 16443154597) (lf 9372062995410194464846) (lf 16443154597) (lf 16443154597)) (node (lf 14564384969) (lf 9224110705267177717774) (lf 14564384969) (lf 14564384969)) (lf 3227941)) (node (node (lf 7674638256168252850312) (lf 6862900449926877265948) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4228309023) (lf 78073982926862) (lf 4228309023) (lf 4228309023)) (node (lf 14967038111) (lf 7453223278585886048278) (lf 14967038111) (lf 14967038111)) (lf 3473755)) (node (node (lf 85837127663781805736230924) (lf 6862963501421172195358) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 99135754527527676485861384) (lf 141300398358596) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1675405039931916340) (lf 115456640434214) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 927820693310300176)) (node (node (lf 12483674284) (lf 7600959373956556062766) (lf 12483674284) (lf 12483674284)) (node (lf 7583965201) (lf 9224281838754483224584) (lf 7583965201) (lf 7583965201)) (lf 1056881) (lf 981879282806915107))) (node (node (node (lf 9887797112474236461066) (lf 8043537100045640073232) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 3825639449) (lf 88519813898248) (lf 3825639449) (lf 3825639449)) (node (lf 104576584825608357357961290) (lf 9002920913168100835342) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3359023)) (node (node (lf 47832447000599) (lf 9371702679952213475356) (lf 47832447000599) (lf 47832447000599)) (node (lf 499769) (lf 17247289364) (lf 499769) (lf 499769)) (node (lf 2105565) (lf 7748542320551616135190) (lf 2105565) (lf 2105565)) (lf 3211625)) (node (node (lf 999903581619609750) (lf 9297996769550045495326) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 120410416455883) (lf 141301337997394) (lf 120410416455883) (lf 120410416455883)) (node (lf 1684415537923154006) (lf 1098986069003403332) (lf 1684415537923154006) (lf 1684415537923154006)) (lf 954846689523687448)) (node (node (lf 11879686309) (lf 7822320306140008218676) (lf 11879686309) (lf 11879686309)) (node (lf 120410953392339) (lf 639588120819515404) (lf 120410953392339) (lf 120410953392339)) (lf 3350935) (lf 954863182198259747))) (node (node (node (lf 25840603766799) (lf 9372080975723843518480) (lf 25840603766799) (lf 25840603766799)) (node (lf 8254890043) (lf 141296371826696) (lf 8254890043) (lf 8254890043)) (node (lf 6241869901) (lf 82471291109396) (lf 6241869901) (lf 6241869901)) (lf 3547567)) (node (node (lf 1253401) (lf 8043600157037493141532) (lf 1253401) (lf 1253401)) (node (lf 2105529) (lf 909815645481811990) (lf 2105529) (lf 2105529)) (node (lf 1621361843598065704) (lf 90167872634916) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3252619)) (node (node (lf 1315075283132653602) (lf 9150368779262130241576) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 13758980293) (lf 639585916427550728) (lf 13758980293) (lf 13758980293)) (node (lf 69827243499579) (lf 1126015363751673938) (lf 69827243499579) (lf 69827243499579)) (lf 900805692213452828)) (node (node (lf 3288702993) (lf 9150566945342316298294) (lf 3288702993) (lf 3288702993)) (node (lf 119311307530437) (lf 76972793577484) (lf 119311307530437) (lf 119311307530437)) (lf 3260687) (lf 981897974504865827))))) (node (node (node (node (node (lf 1204357) (lf 1117009263874179139) (lf 1204357) (lf 1204357)) (node (lf 11879702701) (lf 8043681238323460374586) (lf 11879702701) (lf 11879702701)) (node (lf 134704738771141) (lf 7748515293456293724172) (lf 134704738771141) (lf 134704738771141)) (lf 3522833)) (node (node (lf 9961593105864873598986) (lf 8043483061248158040088) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16845889723) (lf 88520081440780) (lf 16845889723) (lf 16845889723)) (node (lf 6241820701) (lf 945846087204503572) (lf 6241820701) (lf 6241820701)) (lf 3293509)) (node (node (lf 84628054252200188107210772) (lf 8043618171436002656284) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 565315) (lf 88520753332246) (lf 565315) (lf 565315)) (node (lf 16980517037) (lf 9002893903664964468772) (lf 16980517037) (lf 16980517037)) (lf 3424633)) (node (node (lf 99517145063557) (lf 7896026211044618059816) (lf 99517145063557) (lf 99517145063557)) (node (lf 14027432133) (lf 738665108095533064) (lf 14027432133) (lf 14027432133)) (lf 140204713140411) (lf 1080949679992627228))) (node (node (node (lf 1188989886728962057) (lf 1144050653250650147) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 12215287954) (lf 8855401035659521736776) (lf 12215287954) (lf 12215287954)) (node (lf 14967038103) (lf 1098956382188765198) (lf 14967038103) (lf 14967038103)) (lf 3277083)) (node (node (lf 82208726765350394861289480) (lf 9297969744653746339864) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 16980091067) (lf 1157559254048997388) (lf 16980091067) (lf 16980091067)) (node (lf 8523604059) (lf 1098989367538040852) (lf 8523604059) (lf 8523604059)) (lf 3359055)) (node (node (lf 6107389983) (lf 9150566931048665137180) (lf 6107389983) (lf 6107389983)) (node (lf 14430101705) (lf 141300800765990) (lf 14430101705) (lf 14430101705)) (node (lf 1648386739964330030) (lf 107759119400998) (lf 1648386739964330030) (lf 1648386739964330030)) (lf 3539327)) (node (node (lf 89462576903014139050622984) (lf 9150548923247225389096) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 14966972559) (lf 74774709846024) (lf 14966972559) (lf 14966972559)) (lf 2089087) (lf 1144001175226966046))) (node (node (node (lf 106507) (lf 7600761199080276983824) (lf 106507) (lf 106507)) (node (lf 11437260579666835849238) (lf 9150666042126304673878) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 14564368537) (lf 1098956382188912654) (lf 14564368537) (lf 14564368537)) (lf 3211559)) (node (node (lf 29139004497941) (lf 8043492070646436053020) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819325111) (lf 945844441963970574) (lf 12819325111) (lf 12819325111)) (node (lf 778329) (lf 882787994900414486) (lf 778329) (lf 778329)) (lf 3473761)) (node (node (lf 990895282853224588) (lf 7379508364282998194206) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 14564270217) (lf 945866977925742625) (lf 14564270217) (lf 14564270217)) (node (lf 139104664330421) (lf 1126034055449444390) (lf 139104664330421) (lf 139104664330421)) (lf 1116971880478695440)) (node (node (lf 11068316686594672459788) (lf 8855364992568851546158) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14027432137) (lf 1125974681821446152) (lf 14027432137) (lf 14027432137)) (lf 3162371) (lf 963865983540813870))) (node (node (node (lf 95118293082253) (lf 8855220860888101011472) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416639157) (lf 725157614459142152) (lf 12416639157) (lf 12416639157)) (node (lf 138003676356819) (lf 9224317870850037137422) (lf 138003676356819) (lf 138003676356819)) (lf 3359031)) (node (node (lf 87421443301523) (lf 6862972507520915324956) (lf 87421443301523) (lf 87421443301523)) (node (lf 1564861) (lf 141301337702420) (lf 1564861) (lf 1564861)) (node (lf 2105553) (lf 945838392099880982) (lf 2105553) (lf 2105553)) (lf 3260783)) (node (node (lf 270365) (lf 8043735266125826129950) (lf 270365) (lf 270365)) (node (lf 1679437) (lf 141304022384744) (lf 1679437) (lf 1679437)) (node (lf 113643749955258445950812216) (lf 945866979402203210) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 1116976278525206552)) (node (node (lf 3154436111) (lf 9371927873127721943092) (lf 3154436111) (lf 3154436111)) (node (lf 117661972979858) (lf 76972793430028) (lf 117661972979858) (lf 117661972979858)) (lf 3547567) (lf 981886979388424227)))) (node (node (node (node (lf 13221568645) (lf 1117010363385823267) (lf 13221568645) (lf 13221568645)) (node (lf 11879686313) (lf 8855392020763685584954) (lf 11879686313) (lf 11879686313)) (node (lf 1098999269854716114) (lf 7748542315054057996300) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 3326229)) (node (node (lf 113811198828687) (lf 7379409281792660979736) (lf 113811198828687) (lf 113811198828687)) (node (lf 4094124077) (lf 738678858970333196) (lf 4094124077) (lf 4094124077)) (node (lf 14832853205) (lf 1125990074983677972) (lf 14832853205) (lf 14832853205)) (lf 3424585)) (node (node (lf 828750302635278472) (lf 9371783744745506291740) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11953868503918762827842) (lf 90170758316068) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 16913399980) (lf 909817291662245924) (lf 16913399980) (lf 16913399980)) (lf 3187075)) (node (node (lf 98967322140804) (lf 9371765736944066543656) (lf 98967322140804) (lf 98967322140804)) (node (lf 1695823) (lf 7453160220494521352200) (lf 1695823) (lf 1695823)) (lf 139654890217658) (lf 783713201077731358))) (node (node (node (lf 110511187370117) (lf 5756068777307456864272) (lf 110511187370117) (lf 110511187370117)) (node (lf 64324987297813) (lf 9372026963314640552008) (lf 64324987297813) (lf 64324987297813)) (node (lf 8120901719) (lf 9224047654872394416142) (lf 8120901719) (lf 8120901719)) (lf 3490077)) (node (node (lf 79724190736521) (lf 8043699234030272217112) (lf 79724190736521) (lf 79724190736521)) (node (lf 12684992669) (lf 725162012908371982) (lf 12684992669) (lf 12684992669)) (node (lf 8523603999) (lf 134148204068884) (lf 8523603999) (lf 8523603999)) (lf 3227987)) (node (node (lf 1270064576834273290) (lf 9298275991627431346204) (lf 1270064576834273290) (lf 1270064576834273290)) (node (lf 14362984648) (lf 17247830054) (lf 14362984648) (lf 14362984648)) (node (lf 140753663295664) (lf 945866977925742630) (lf 140753663295664) (lf 140753663295664)) (lf 711647908310794256)) (node (node (lf 101166882300068) (lf 9372062974519473537064) (lf 101166882300068) (lf 101166882300068)) (node (lf 7583965263) (lf 882780300735184904) (lf 7583965263) (lf 7583965263)) (lf 140754603163838) (lf 927833887450095656))) (node (node (node (lf 614411) (lf 6198817656675055681552) (lf 614411) (lf 614411)) (node (lf 104465954168982) (lf 9372026973210245202010) (lf 104465954168982) (lf 104465954168982)) (node (lf 9150562459341049888920) (lf 7748515294555805351950) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3326247)) (node (node (lf 1243022086335823893) (lf 9371657643955939688476) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 12819292335) (lf 141296774594574) (lf 12819292335) (lf 12819292335)) (node (lf 1827037) (lf 82471291240470) (lf 1827037) (lf 1827037)) (lf 3162467)) (node (node (lf 6375596055) (lf 7379535385880762466334) (lf 6375596055) (lf 6375596055)) (node (lf 50033081294923) (lf 111061479784522) (lf 50033081294923) (lf 50033081294923)) (node (lf 136355885252788) (lf 9002920942854914785348) (lf 136355885252788) (lf 136355885252788)) (lf 702645109250031640)) (node (node (lf 1450157) (lf 9150548926545760272430) (lf 1450157) (lf 1450157)) (node (lf 14027399313) (lf 6051171644292049518604) (lf 14027399313) (lf 14027399313)) (lf 3227907) (lf 1080959575597277230))) (node (node (node (lf 774704907479523460) (lf 8043618164838932889616) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12416622761) (lf 1157507576733286408) (lf 12416622761) (lf 12416622761)) (node (lf 999920078253867210) (lf 9224470993237368012814) (lf 999920078253867210) (lf 999920078253867210)) (lf 3350935)) (node (node (lf 118209782161559) (lf 7379508363183486566428) (lf 118209782161559) (lf 118209782161559)) (node (lf 2105535) (lf 17247944724) (lf 2105535) (lf 2105535)) (node (lf 876579) (lf 1125982378402840598) (lf 876579) (lf 876579)) (lf 3457393)) (node (node (lf 1319069) (lf 9150566932148176764958) (lf 1319069) (lf 1319069)) (node (lf 12249052440094493458500) (lf 5534653800828964536328) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1153058410180837560) (lf 1098989367538286666) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 711654505380560924)) (node (node (lf 104465417232526) (lf 8855337975369133785142) (lf 104465417232526) (lf 104465417232526)) (node (lf 64327135158341) (lf 9224047653772882788364) (lf 64327135158341) (lf 64327135158341)) (lf 3326217) (lf 1144024264971190339)))) (node (node (node (node (lf 882795696314450053) (lf 1117012562409111587) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 16174686377) (lf 9150566947541339553850) (lf 16174686377) (lf 16174686377)) (node (lf 1761367) (lf 9224281840953506480140) (lf 1761367) (lf 1761367)) (lf 3293463)) (node (node (lf 927837191354318991) (lf 6715371531134182948888) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4094074909) (lf 76974471299084) (lf 4094074909) (lf 4094074909)) (node (lf 14832804045) (lf 6979633172) (lf 14832804045) (lf 14832804045)) (lf 3195211)) (node (node (lf 972878685320454280) (lf 8043708243428550230044) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 117111747322053) (lf 945846092506480676) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523751531) (lf 945846088681275428) (lf 8523751531) (lf 8523751531)) (lf 3277179)) (node (node (lf 1324083581899038754) (lf 7600959370658021179432) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 6375989263) (lf 7453223270889304653832) (lf 6375989263) (lf 6375989263)) (lf 2072701) (lf 918821190502998046))) (node (node (node (lf 110512261177481) (lf 7379382255796850196496) (lf 110512261177481) (lf 110512261177481)) (node (lf 16443187381) (lf 8855401038958056620110) (lf 16443187381) (lf 16443187381)) (node (lf 5973286937) (lf 7748371179367729233934) (lf 5973286937) (lf 5973286937)) (lf 3490079)) (node (node (lf 6493974569610265067656) (lf 9372026936926361485336) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 4228341791) (lf 738668412871671822) (lf 4228341791) (lf 4228341791)) (node (lf 14967070879) (lf 137447141720084) (lf 14967070879) (lf 14967070879)) (lf 3391829)) (node (node (lf 6241361941) (lf 7379454321087469649950) (lf 6241361941) (lf 6241361941)) (node (lf 12101532535098593321028) (lf 141304022384678) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 66528305913909) (lf 1126010965704917030) (lf 66528305913909) (lf 66528305913909)) (lf 783705504496336912)) (node (node (lf 828759099802157192) (lf 7896026214343152943150) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 5436448785) (lf 909801898499457032) (lf 5436448785) (lf 5436448785)) (lf 1056895) (lf 1144006672785104936))) (node (node (node (lf 42334217707533) (lf 8043492064049366286352) (lf 42334217707533) (lf 42334217707533)) (node (lf 3825655833) (lf 9372063014101892137072) (lf 3825655833) (lf 3825655833)) (node (lf 6107586635) (lf 9224254820455253835790) (lf 6107586635) (lf 6107586635)) (lf 3391789)) (node (node (lf 1237015) (lf 7527028272577902870556) (lf 1237015) (lf 1237015)) (node (lf 17114325167) (lf 90170758299668) (lf 17114325167) (lf 17114325167)) (node (lf 1826977) (lf 882787997316579350) (lf 1826977) (lf 1826977)) (lf 3309923)) (node (node (lf 86441664369572614550765582) (lf 8043618172535514284062) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 99740291179273090748661770) (lf 1157562556744679498) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69827109511223) (lf 9002956971651933814852) (lf 69827109511223) (lf 69827109511223)) (lf 810731500307120152)) (node (node (lf 12684992653) (lf 9372062977818008420398) (lf 12684992653) (lf 12684992653)) (node (lf 1522263958689046594) (lf 7748272099076415275020) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 3293443) (lf 1144009971319988270))) (node (node (node (lf 918828892453707908) (lf 8043708236831480463376) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16711622825) (lf 909815644542287880) (lf 16711622825) (lf 16711622825)) (node (lf 1126021967331868874) (lf 909809593067159572) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3473729)) (node (node (lf 963870386017198226) (lf 9297969746852769595420) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 2105533) (lf 88520752676886) (lf 2105533) (lf 2105533)) (node (lf 62129453998121) (lf 945846087204519972) (lf 62129453998121) (lf 62129453998121)) (lf 3309941)) (node (node (lf 319523) (lf 7379481348182792060968) (lf 319523) (lf 319523)) (node (lf 114912724082885) (lf 7748263089678137262088) (lf 114912724082885) (lf 114912724082885)) (node (lf 69827377979451) (lf 9224471026222716846154) (lf 69827377979451) (lf 69827377979451)) (lf 810733699330375708)) (node (node (lf 3288719377) (lf 8043744286519220420662) (lf 3288719377) (lf 3288719377)) (node (lf 64327135043605) (lf 738667312621846540) (lf 64327135043605) (lf 64327135043605)) (lf 3293453) (lf 1144026463994478659)))) (node (node (node (node (lf 40134926016521) (lf 1144034160575987779) (lf 40134926016521) (lf 40134926016521)) (node (lf 12550840467) (lf 9372062984415078187066) (lf 12550840467) (lf 12550840467)) (node (lf 14564384919) (lf 1125976880844701708) (lf 14564384919) (lf 14564384919)) (lf 3490073)) (node (node (lf 26939175854093) (lf 8043537104443686584344) (lf 26939175854093) (lf 26939175854093)) (node (lf 8389107741) (lf 945844441829752844) (lf 8389107741) (lf 8389107741)) (node (lf 14832738461) (lf 909834881834975252) (lf 14832738461) (lf 14832738461)) (lf 3391821)) (node (node (lf 6107144203) (lf 9150539909450900865052) (lf 6107144203) (lf 6107144203)) (node (lf 116561924391109) (lf 1125990077601628196) (lf 116561924391109) (lf 116561924391109)) (node (lf 8523702351) (lf 1125990074984235044) (lf 8523702351) (lf 8523702351)) (lf 3506557)) (node (node (lf 22542605918217) (lf 8855364989270316662824) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448463) (lf 882780298319020040) (lf 14027448463) (lf 14027448463)) (lf 14020102025498824769596) (lf 1080950779503992862))) (node (node (node (lf 900812294115631236) (lf 6198808649475800924176) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1098981675520925860) (lf 9372026969911710318676) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16711885015) (lf 882783596853903374) (lf 16711885015) (lf 16711885015)) (lf 3260709)) (node (node (lf 7674638256168252833928) (lf 7379409283991684235292) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8523341879) (lf 141296773939214) (lf 8523341879) (lf 8523341879)) (node (lf 17114587343) (lf 7748371183765775745046) (lf 17114587343) (lf 17114587343)) (lf 3318163)) (node (node (lf 103364831715468) (lf 8043555122140730982430) (lf 103364831715468) (lf 103364831715468)) (node (lf 14027399365) (lf 1157559257807093828) (lf 14027399365) (lf 14027399365)) (node (lf 1675407238955171892) (lf 1126015363751493670) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 954842291477176336)) (node (node (lf 1425580) (lf 8855337970971087274030) (lf 1425580) (lf 1425580)) (node (lf 14027448525) (lf 945830695518486536) (lf 14027448525) (lf 14027448525)) (lf 2105599) (lf 819750794189783086))) (node (node (node (lf 9887797121270329483274) (lf 9371702673355143708688) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 8120639541) (lf 88520082333708) (lf 8120639541) (lf 8120639541)) (node (lf 121510733439179) (lf 909805197973864462) (lf 121510733439179) (lf 121510733439179)) (lf 3440943)) (node (node (lf 47832447049751) (lf 6862963500321660567580) (lf 47832447049751) (lf 47832447049751)) (node (lf 499761) (lf 107762944606228) (lf 499761) (lf 499761)) (node (lf 1810593) (lf 909809595080851478) (lf 1810593) (lf 1810593)) (lf 3309929)) (node (node (lf 999903581619609742) (lf 9371783745845017919518) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 119860593524939) (lf 1126015366369067090) (lf 119860593524939) (lf 119860593524939)) (node (lf 1684412239320891446) (lf 107760059220036) (lf 1684412239320891446) (lf 1684412239320891446)) (lf 954846689523949592)) (node (node (lf 11611185293) (lf 9150539922645040398388) (lf 11611185293) (lf 11611185293)) (node (lf 118211795902611) (lf 9224011624975863758860) (lf 118211795902611) (lf 118211795902611)) (lf 3416479) (lf 981884780365135907))) (node (node (node (lf 43432789811215) (lf 5829873772398985314328) (lf 43432789811215) (lf 43432789811215)) (node (lf 8254906427) (lf 88519813808136) (lf 8254906427) (lf 8254906427)) (node (lf 8389369947) (lf 1125982378402168852) (lf 8389369947) (lf 8389369947)) (lf 3178821)) (node (node (lf 13745439023113) (lf 9371765730346996776988) (lf 13745439023113) (lf 13745439023113)) (node (lf 1450145) (lf 945844442500841494) (lf 1450145) (lf 1450145)) (node (lf 1007723) (lf 1125990074983694372) (lf 1007723) (lf 1007723)) (lf 3277175)) (node (node (lf 1315079681179164706) (lf 9371729708147047514152) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 112713566560397) (lf 7231763262812585050120) (lf 112713566560397) (lf 112713566560397)) (lf 13946306041455445885018) (lf 954848888546943004)) (node (node (lf 7583703085) (lf 9150666024534118629430) (lf 7583703085) (lf 7583703085)) (node (lf 134704738771155) (lf 1098955282677284876) (lf 134704738771155) (lf 134704738771155)) (lf 3408145) (lf 1080977167783411747))))))
set_option maxRecDepth 524288 in
private def p24366 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d6a718c29f027936962e285bf1b4a13cc7184da58b8a16fc6d28a2e9c730c0417e8e0e93f313d44fc4e378c621b0271ac4cd0c07187438486c48bc7178c30146318e4a18c237dc7130df505ee183817b0c860c4a718c4f91359267619a899c9b4b13d44ce4b5b803e29f25a6c5c10b7e170c52d85c514b2139c271834b146613cc00e8a7c954f17142e185bf14ae22dc4d68a2f09f2008453e4a058a6a3692501c40d1403031400445e78bce181a4fcc01b14f927d62e185c10a9527ce36784f093b310bc2b4470b85fa0bdc11f46918ad20cf438586f10d21263e008800891ff002c00448a98d1e1c24376486d86020bf40d781b50dd7003400446d589c60c0c17e8d8b022510c618b84148817138c18182fd022d01b62df85c3140617142e084e309ba1434036840b086210d44fa89f3062e103235bc45b16991ac610283bd0a55102e03685c50b82143428785bf09ba0c0c17b86b108161adc47f440b881616fc2e18a030b8a28042e08a050b6a138c18182fd091a0a7c2cf86870e360b8413182650bbe263c45486eb022e14ac01c83b913e51ac62df85c31406170450284e309ba14c429986d48d0f0a7c24685690b3e1c141efc71d0e3501b62e285c10a1a143c20585bf0b86280c5008a050b6a137418182f700da263c13182030d0e0f7c2b487050e0e177c2f0871b0dda14ac26583bd0b3e21b414f8069154d0f7e2df85c31406138c18182fd085e10c421a843913f227d44f988a907be045c01780088d0f17042df85c31406281417e82f70a6214d44ec8db7047d0c3e2738303060201a405f4299861e1a242ea818080db17142e0850d06ce143c0e2840b0b7e1f8c3f285c3033a01b42a4854b07da1014116818316362cf414c817a8c8719042eec6bf0d0d01b62df8b5b0b8a170428782fd05ee01b459f89d88533190c2ee831480db16fc2e18a0313e610d42e285c10a1a143c2058a050b6a14d414c825f0ad21c142ef871b0b3e123447f806d0d612d6e2df85c50b82143c719840b0b86280c5028b630a6a27640628b5a8817102c2df85c51402170c50184f313e613d44c780c5044e2d6e2e285c106020bf428781831c6206da205c5bf0b8a28042e18a0309e627cc2e08e350a1e1434205838b062e17042df8a050b86280c4fa85330d61102e2df85c51402170c50184f5131e0bf417b840b167f060c11f46218bce1882205c5bf0b86280c2e08a0513b214d45ad84e309ba102c59f89f507e22bb271ac5bf0b8a28042e18a0309ea263c2e0850f1c67170c2e0830105fa152c0c181ae9c6300c40044aef95de1594575467f89e219fc38786ce954f051c47f46b1954e16fc26e82f70606051447f813315d9174e00286b10dd2174a717c4e709c6004c005834a9c5b0094715c6450bd31c3c2f44e29845e0602713c5c50b821432712c5bf097e13aa711c20f1c1d23967118293051e2392711c8df053a2432710c2ef09aa057a70fc16f028538762598e151c21386e22183249c332a6454d83049c2f0c5c24b838c9c2b123c248832495b32b6456b83049c2719cc1724e1187820d042754e0f830606da706c5e70d99382e17281c70ce6195e38e86568d9305bc24f86b780da0512352c71d0d6d17962f286c909990dd614e848903960dd432d86cb0d491c8e39287229c130d7423746138e26184a590cd1b08ae3452332c71d0cc92a4622485708c4b1bf43124a8f95222a3c1824b1f963e2c841824e078552083c182410f82e2043a0acc16d02b1381622183c71c070c5c1a54e0195b62b741824dff82da05c4445411582e2112c08a4dfd82e204526e8c16d05960562323cdd10c8d37ee34c86ae9bf318a46fbc6bf0e3137d60438df38c9237c637e85fa9bdf07846f6c28b03851bbe17286ef0de219da6f5c6af1bd31bf438a4de783a601ba353c7250d4d37966d981968da31b442784de38c96185637486149bc3137426a830305de11c4061815c9bbf137426a80c508e137762738303060201a405d4ddb9b3a19126ecc5cf0c49291e2e285c3148d17762ee86888c47177432745f9829604c404386230e2617e26ebc42501f537562e980049ba7003c00449ff8b8a170c27b84f913fd291e27b84f9148d374638986ac8d331bf434c4dcf862a172633f85c90b8f171c00246d5881e27d22eac5dd0c8515360d083d98616170c2e084f10d9e1b542e485d50c721ac40bf83d9045a0fb42a64dcd8b8a17046d84dcb80260dfc1924dc986160f626e3cd8f0d5536de2e285c11b6d36260028d890301182638786089b8b011c099812e9b8707540c64daf82ee36ba359c6bf0d6536f66de84f09b830c2c29c8dbf89e20f646dec6d51b771ba43584db98372143a6dbc1d50a1d36d60f781c29b6713c432387130da136c61be850c9b5f079c0cd4dad8b8216fc6d5c28b0b1d36a600980089b4f14341b385d09b4b032c5764da3826603526d0c4050a91367e36a84f09b3b1c3c31c45f18e1e17c22e7c6fd0b9d366e05780949b33156c4eb4d978b86170411e854a9b2336441ad4d958d7e1a6a2e8c3590d3217446c9c5cf000936466c286989b1f1c3c33f4d8d818a08aa2e6c5cd0c8d176627886d70baf17642eb80049b1703040044d898c721c3c2e34d87826601822e6c5cd0b97172c0024d858ba21b4e36984f09b071bf43694d818e26191a6bfc1770335) (q (ReplayFast.packedGroup 6 0x17042df85b5135e23744d8897f02ce123414f81f90142167c1ef867283cb00b42e185bf09ea13dc49889d7053204cc0c98adc83c7078c495890f024e233a0f1c1e512be047450d40ed85b609fc2e185c106020bbc0e081c30a9207bc719861b09ba0bdc181814509ce0c04713838d1c2e0c7436a8041017e03b40f18da5098d0b6e2e085bf0b1d09fe26e84d508e611c40e081c31c4e0d741b381c505ee0c0c0a28531005a170c2e085bf0b6a139c271830105fa0bbc2a585490c3a08b41f683dd07c20cbc00481d503de06bc198834b005e00ac03c8019085e0b6c4988933123223744448293075e080c27a816916ce09fc2a942db85320bf418081af005a059c14884c705b60ef410280ab0bfe177c38d868685330c0417e82f705de2a6c547830702ea0a62343c5c10b7e16d418082fd05ee0bbc09d81330b3e2b64570882b105a0a62217c5c30b8216fc2da8a21143e243c509825f132a10bc13186868c6700ac05f461b87460d922b3c5c50b82143a2a9c4f504c610c6377852a85b700b42e185bf10f613d442f425f805a170c2df8a1f09ea26520f2c121023625ca0f1c02d0b8616fc518887b16b626ba076c02d0b8616fc49888dd109a27e4444402d8b8a16fc26e830305ee078c01681471259039e0078a008143096415d82e4805b00b406b85c50b7e135418182ef02ba25d4050811d149d028607380a10011039e2df85c505de135401680d7060605744ba811b01ce2872050c5bf0b8a0bbc26a802d01ae0c0c0ae8975023628740a685c10b86138c17e80ed04be28fc08980a1116e003c06c81e500da086c2a9425f8b7e171417784d501ae0c0c0ae897509c6137417e8113116e036c52483dd04430a2c23840ed805a035c2e285bf09c6137418182fd001a005408988b701b629240508a3f01470f7420640a18b7e170c2e28a5706060bf401680d709c6044c45b826509ce0c040f180bf10f2170452c829f02ce16d407680a10bbe2a24535867301460b92073c0d70b8a16fc271830305fa0884036811301b222da016c5c10b8a14342e285bf0b8229642e18a57053e00b42ef871b091a16d42cf8533147e14c407384e309ba10c2073c02d0bbe1c6c2e085bf0b8a296414f848d0b86295c2da825f01ce28fa12fc25f0ace078c2e285bf0b86295c6d282da8acf00b42ef871b0b8216fc2e28a59053e12342da85670a62167a2b3c4e309ba103c062886c84bf16fc2e285c314ae2bbc2e285bf005a177c38d85c114b20a7c24685b50b3d03b62df85c50e36170452c829f091a170c52b85b501cf14cc2cf40a18b8a16fc271830305fa032408b88b6805b16fc2e2816703c6170c52b84e709c60c0c180861b005a22dc21c82650212041c00c80c9017e28fc43c801d145e0d2c18b8e26805b138c18182fd0226078c2df85c30b8a295c2738303060200b443c8567017d00b62df85c30b8a295c0768a490142098c01689ac814316fc2e280a113d203b452485bf0b8a16d438285c314ae10bc271830305fa0bdc08b86d5001a2a9c11f85310ad100b618182fd09c6045c2df85c30b8a295c21786c30b82296424681670b6a00e40168a2f07761334255897501ce0022076c5bf0b8a19cc2e08a59053e059c2e18a570b6a03b407580ef12ea01b412c82bd05ca16fc2e281e30b86295c271830305fa045c12f88790acf159c263caeb05b704cc552425f8b8a16fc10089ad01d300b400440a18ce618cc30d85c10b7e171452c829f02ce078c2e18a570b6a139c181830104be29bc45b80e9098e10bc21a8a49145e38ec07680ef12ea01b415e82e502ae01e405d8879014217142df84e305fa0b6c100809f135a055c01c897501da37f2050c5bf0b8a170c52b80e9086a28bc2178a49098e186c53788b704be19cc31985c114b20a7c0b381e30b6a2a3407680ef12ea01b415e82e502ae080405089ad007229922b3c033006a3692074c5bf0b86171452b825f0b82296429a85b50e0a159c2b4861b14de22dc271830305fa045c0898aa7001203ac0748a490ab201b2553c02f005a3692537c25f02ce10e40638106940b137418182f7028527560b4848d018e38c24dacaef15d9195637886548c3b170c2e08da08bc31c2430e41e58b8216fc2e28a590b86295c27184dd05fa0bdc0f2421d89aa0c0c17780c102b9078e2f08d8b0b7e171471e88b703c6178400485c114b2170c52b84dd06060bdc10e89e90a6a26d457680c7028624b24dace3d03c616fc2e288b70bc200244fa821d8b8a16fc26a830305de0874036815d01b225d22f0ce3d06020bf4008800b035a38bc55341e5882a08fc51f8a0513d1078e18082ef03c607bc2df85c30b8a295c71e88b704ca10e40b4805106020bf403c81e50032002c057810910f200ec30e85e1035e18040e980a703fa26d20f2ca6f15f217142df830105fa2c0c0da8e4483c72be42df85c30b8a295c71e88b704ca05a402885c114b216d44ea81e703ca078c5588e4315ea05e40e989b5053a382a722c1a31359390e03c85bf0b86171452b8e3d116e099421c816900a20064057810910f218740fb85e10c02029a57aca6f15f217142df830105fa06b457a819f135939060b4810b015a38fe30e87090c0138f671d80c11c7a0022333c7250ccd38f6271830305fa002c08b4e3b86060bf427181128c3f1b2c30f4b5b89ee) (ReplayFast.packedGroup 6 0x2daa0a1c5c30b7e16a42ac8a5281db16fc27184d51bbe0304062842901da2b4c5678ab112ea2b22076cddf018203140a1861b01d9050e26a84e3085216fc59b8b3315f225d459540ed85ee0c0c26e8143043a377c2df830f01da2d9c2a68b6481db377c06080c505fa0bbc127822509aa138c214825f01da2db4585894516c103b617e82ef0182093c1128db701da1c2a2a6c5a903c503b606284ff038205dc0ed80ed0b522d742a68b1c84bf03140e085c30b82138c26e85670a621524719840d061a262c383825f0b52116430e45679b6e1c2a187c0c50b82170c10f854b09c61374207821d0ace06e404c8091065217142e084e709ba14340ed862f061d262e5b0845716ad26162e285c11b7117ee2e285bf0bf525ee37e86e492eb16a422c841914892516122841913ed18e6387863902f9250e2d48584926713e451d49318b0a361438a492d85fa243a48cc13300b518ce2e285c30c65243e6db81ae905717142df882b138523762e288dc91db002418184e709c613541778099012a057421283e7065e00ac18d834a91bb26945238a2690cf170c2df802d1b4a219c27b8a30919f16146f583da917313d427b89c08c67274c4bd84f9137d019618184e709ba135418082ef07460d941b08095013211c40ae8de1084a002419780650c6522de6de83da90fb17142e1887d13fe27bc27a89f091132c740068a8090fb17142e1898b131a13cc4c2487b9b66066243cc99f134213cc4cb48678b8616fc6d289ae90cb16a429346038b8616fc301482d8b8a170c4e489c709e626f2415ca390a3628da301c6031056155c2aa89b6905716fc2e1860300da15644e846e38e261b8a38dc4f3134d18765b48b5d0c3a2d02386c6d909e11c1e2be857900611bbe00983208ddb16fc3eb84f08d271464433807f12891a46291851d00591a3e0bb8de48d0f1a1c42b808310c91a1e03f8081128517ee4de8a250a36288a2e7c14b010e00142e785fa8ce70abc0a3452b8b7a080c27b852a8c5f0e3400783228c0f084405d4605896a16ca301c9b91b32273a300c3d1043202f22efc3c7092213aa2dac547093216922a9c5c104e6150c2b7414782de051a263c0c507d5114e14f859c885f10f425c83c109d5102e17c82e903dd0dc60b283ad0106133471b8156836f00146ec812a81d3099421c84cd0c06041a018c2f705fa137427183030b7e170401881b706e2102c45c841501d210bc5208147126603344f5823f001a1b52205c42f036e00c42e085bf0606138c26e82f7082a03a422943718b8216fc20583711171114e0a384c686e316fc2e084e706020c0c07480bf10fa06dc5a640e98b8216fc1b88a05126603a40044371836e002c008837081d306dc01885c10b7e138c26e84151482114c06480e888a717042df803109c606dc26e841514822bb457083ef018a2b9a0dbc1b7001206dc229803109c61374062840f064506de0078015036d114e2df85c1068606dc00a80310606138c26e82f708a6031436a840f085e050c45c84c7948203244994453868606dc1d7c015001106de2e085bf0b86296c016830105fa06dc4d884f5075d0dc601885c10b7e0c0c27184dd05fa0bdc11f811706e210544f588b915da032c52043af80622d8c58d85c10b7e0bf417b83ae885f00c42e085bf0b8626d452d43e186fe01c21dac6070cfa1a4a1d7caeb047e08bc4f54371806217042df85c314b6138c26e82fd05ee08fc20a89eb0a6e290219ec6cb0c090b8610283bd015103a636a88b8806f109420640318606137417b81430b7e17041f089eb0b86296c016830309ce138c18082fd05c200c408b834b117228cc2798aeb067a29f401080ff13622c0c0db80c3030e0022018c2e10b7e170449985c314b600b427184dd003203a4132843906e213cc27a8a33136200c401b80a110fa014410283bd1c8203245018a4086e30b8419e80c511fe0282074c01905c217042df893302ce14c42e18a5b005a16d418184e305fa22e408980e9006a00e4050887d1362014410283bd09ea098c056833d0c0a10943658a4b0e1a2762074c30305fa138c2df85c11172044c17085310b86296c01685b514660ee42798435067a030c07489b10406098c2b487070e121bb429540e98b7e170407488b8867b17042df84e309ba10341d78a4085c316fc2e083e113d624cc0b385310b86296c01685b5061a18741b88a33077213cc21a8aeb076a0064217833d05c2098c132868f136222e438480330c0221f409980ac876b00b42e085bf0b86296c2798b590606139c27184dd09aa0c0417e811714fa22e4010801d136221f40db8e39017e061c03b837f16a211bc22b8a5486e3187418685bf0b820f844f5893302ce14c42e18a5b005a16d418184e309ba135417e8343022e22e405082650872014400984c7146a01dc1da848b1c7226c427a8b590ad21c14383871d0e121a7c3628371099a0d34229846f14a9131e2e185c1062e1522217c3b909e610d434843e1845a27d21d7caeb167a0fc45ac427f891a38c413f859e85b7109407a4299801e0d0c190427f8e3e1b2c31741e589ce138c0c9c34b065d05161a18040814314c42e185c10b7e1374181830105fa0bdc0a280ed1b2e152c2a481af045a086c10f83ed00da00242b381c51c4e06e41b3831d0142079459784c7032623b2050c02d0b86))) (q (ReplayFast.packedGroup 6 0x1b2c31b40058cde0012315c66f0c55186633786188c1f19bc30745ef8cde17ba314c6bf0c51185e35f86168c1b1afc30645f78d7e17da2f6c6bf0bd9197637886a88cb31bc435146538de21982327c6f10cb118f638486ba8c731c2435c46338e1219aa317c71d0d3d189e37486268c171ba430545f58dfa17d230ec7130db917ae38985ea8c0f1c3c37a46058e1e1b6a278c6d709e1133636684cc8c071b1c26646018d8a13322fdc6c30999176e36084cc85cb19e417245c18cee0b92002c5db00090f5e18583d687b70c2c1ed40ab82d602aa0ccc177033106560bb8194832f05dc0cb415782ca055a295c3b90a5501ae03586728b7f16fc30245b58b8216d22e1c5c31521173e0b9860687c3004c1f045c5802a0c8a170c16b05c116ce2de86b08b6305d471445af84de388a2d6c3c71c2d16960088de6817f05cc05f40b982e602e205bc173016d02f60b980bc817705cc05d414182de050209fc16f027d05860b6816082bb05b40ae452f8b8a14ba08bc171022d04460b88110822705c408945718b7e16ca2b7c5c30ae115b62e1856e8ad7170c2b645678b8615aa0adc16d02b5057e0b6815e8ab316fc2d8454d8b7e16ba273c5bf0b59138e2e085a489bb05cc30044d5855e1b221ecc2e50cea0c3e384865286070b942668e0d0cf50c0627886390d9d0bf633882e485ef0b9433e867a85df13c46c186e484bf13fc432421d8e4a19720f2c1c50381066e6fb869a81db076c0e040eb83de06fa050c4ff0b5224c2032cdf51afd00b603280c510da00b2018c04b0b9d00b6018807906020bbc0f7802c80db15942af402d806201e42e285c30b7e0c0c0df806d16662d940f380a1065203b41ca8b5306c237747108693005901b6075819b1b5a01b20cdc2fd05de093c0328425038600c403c8303018a38840f2819a80db0194301832b084a02840368b6683cb0194062803100f2170c2e084e709c6137426a83a9065a0f9c301821b1b9a152c20a40eb806236b40f28b2f166e03ac2d4832910cd07960f38030833703d4004832f07ce00bc18d81e483031ba437f417b82ea06020a1c6e90e2d03b62e285c312f2272427a89c6805b00b44eb84f512fd019618082fd121e0192075c5c30b7e1a440f38b2f16662cdc2d4802d147a13d44d1406580ca00c403c82ef060207bc26e84d51b5a11c41b280eb03ce03b41ca8b5116ae2d4c2d48559061d03ae5978b3316562c9c59b84550b520c3a032c03100f20bbc18081ef037e0c0c27382fd065201940d781b503a6061405d86d500790196018807905de0c040f78065082e03ac0bb81e701422d943018241033636b43278b670cde13fc2d486d90dd903ae5978b3310ce16a46f68b3680cb00c403c82ef060207bc18184e709c6135417e81bf00ca050c0d781b503a6061405d800902f603ac1c7821c82f70c0c710414380ca0e3c018807905de0c040f7817b06561a441ca80a116a20d946d6814282f70194018807905de0c040f785c50b7e1a440bd406584be0192075c32b085203ac01e425f860224b2032c03100f20bbc18081ef0b7e0194415832b04be2cbc5b281e705ee272a12fc5fb0b8a170c12f886680cb00c403c82ef060207bc2df8329065a01945978b6503ce274417bc5a91b5a2d9a12fc25f05ee20b210ec21d0102020c42a40a18b86028217bc51b1265097e2e285c310f108762e285bf138605ee4e6851913a103b626a84dd08e217142e189c7139227144bc855909ea2d9a050c633117225f4279897680cb170c03285c311ba291c38d406591ba28a427a899a806317042df8dab01da17142e185c109ce138c26e84d506020bf417b82ef0062050c239825f01422b4c59b8b67074601940bb800906c20874127842507ce0cbc1f6831d06620d2c5a2800d0a1e05ec58f425f8062137426a80ed08e6050c2e285c30b82139c27182fd05de2b3c5b28b33074601940bb800906c20874127842507ce0cbc1f6831d06620d2c5a080190a1e22240bdc415038a06840bd822d0a95028627f803109ba135407684730286114418082ef0b52028455f81ef159a05dc0df81c3038a09ec2c28db70e2a2ae437e81a10c7a05f2050c4e309ba0bf417783a300ca00241b0821d049e10941f3832f063a38bc0508414843b17142e08db90455050e26e84d508e100c607682fd05de00c41f5832b084a0024127822b044e087412f8b3716ce2db40a18b0a84bf0fac195842505fa0bbc127832d00da2b3c4c288ec80db16a40368867165e0914581421d86020bf40c381ae8287091443e40318b8616fc018836506520e8c5698acd159e2b242d48459005a294c2798a2c806303b42e1830105fa0bdc1778031166e2d9c5b68b6116ae21b40bb850108ae0024187825f0a9a050c10d81c103122c7c0d089a907b208720a1c5c30b82152c5b5856513ca370452840318ab200c45998b5d16a605dc027830b09fe17142e08da6806316a4076855910da00c41878b58806316a427f85bf09ce13744368009061e26ac59781430062086c0e081891636067c53e800b001e0e3471340318b7e207401885c30b82152c4f38dc116c5050e2df85a9103e13fc115806d04f6050c467455988b21ada2a6c5c50b8627f44fd84f513110c3e2e185bf005a294c27a89aa84bf17142e1855b0aae290c52689a9065613dc515421d8aca) (q (ReplayFast.packedGroup 6 0xb239ac2d90986057a397c7350f321e3439747358f8a1cd4041873c8f8b01f43c687c49047074c4114a6583aa1442411c1bf0382273451f47ff83aa07023e6c82314ca1f3429187fe94cb146c28c87c48b1712d42c5855894b70b5c16681c29047200c411851d0fa9296640187a500fe1d223b7c2cf0edd1f8616b87e094af00545214a5586c20054192836311ba110c259848f078213aa516c4b11459294e134818a94a3075428a4a4f897a233a3c6c08100fe1e32526c1d5037d291e4e681ee947f00440e989b1147e291c0c84a4988aa3722521c1c1037e06340c88a4305422922523c2a1148d292e0e081bf14930b24523c2090609291624f814694870644137818c948300340d5818e947f074c00889b104de06421e6c3cd0a5d28f60e881c094770a840e04827854a01ba407c5ef0d111f8625f85708ab71f84407855b104d28e607f80268073112c01c42a383860a8c0df4a37897e156251ac2af038128ce0ba8177003609841ecc3d9034d27662c589d89463262c05d4a2f8b521582516c43d0bbd28ae2d4881c94530e3428847a38f4615dc3d24a2783b603b403a8a25854a387a511c2690f01286e50d81c2943f0b4407884bd02c1286e0df8781841e0a8c182477b88b616123b7c2c703851d360e681be8e5705cc0b6816f02e205d40bb872b000e030456d8b0f15ee169454a81330e9a1dbc07f80db029629cc3c08abb007a0c9c049472b82e605bc0bb8a1b0b4a1dec54a8a1f02e605bc0bb809d0e5628860998ada8ef7286c0b781730b4a288c0b6817102ee2b6c54a8af71576288409980f501261d34395801d064e1dea511c16f02e616940b8817715b62a54099874d01fe28860bb8a1f8dd629ca50ec13314d1286e0ba8177161d284e18a8dc71b911b760cf81970dba1912502c50f0a220ab4501c49d09c527fe1e1820d0a5d27f628a850f07930f2429749fb897a056a4fcc43b0be712e4275405f80be00942f585f293ef0b2c25b815c93eb140c22d835a93e30c246c849ef847a08924f5c0bf13d3082c0df49e7887e15ba4f2c43b07ba10a24f0c2770ad9072632b81c893b312ec169855893af0df41b049d3889a09e408b4983843202fa468c44d0225225644a8983019223424e8c46b06c5273e1c586ee939b06fc16481c08e3b124424b83e8805b00b438e4461805a11822efc02d0bbd10be016842e939700b470e4661805a19824e4c02d1c2113ae01684ea860b00b418249c78a5e08344e1c1cf037d17262e4831292530e3c1b0490d88a20d9247bc92912e1229e4f088a7019223da37bc11d121914fe29f8dc90d661bda349c6931b91190e189864302fd24fe18385d8927b12bc16283028cff19fc18a4915922a258c08d8a08917722ec49f81211279261e057803c8cff05d433f487b82ee21ea49ac1a3032d225e49a898701b6225a494ca19023624a2043c04b010d0ed621283ea86770ed419d49c19b3a05fa4bfc04f06b50bbe177825e8abb25fc2ae49bf8bba0c4a4dec1e1037d26e60a481e1013126de0bb8db31b5d09fe2d4827e916f106445b45f9809617e24afc57512bd26d61bf83609363074c008818c935f105c1ed455d8b5215724d6c1a1032d26a6117817e860305d418049a7834205f46ed8196934b0c242e849a3845a089a043c14b010d26860158092933f0e8c496499b838a05f24cbc1430b09265627f85d8931b079c0cb498b83b606fa4c4c017001126161ef85fa92ff06046cf497d8a2e13c24bcc17d12eb18ec4a2cd81033124ce0ed838c926317340cc492d870a0d82487c26d0add23b62478472811f070c1b0808f119d237600a8320919f0b540af4039807209d408b48b9880e0d04009832291132b0456184ea90fb02640498879841602fa436c0c10451219e5818b01060921961ef8e1290ab10641eb482d87da11441f4482b848a0662392c15d01311c76154820706091c6e5508a9f06091c5e1f78c98850708e41414715888e044a389c1810c951b3e20c86ce8e1f1a641ac470b84de06d2384c23d044d1c1e2288dc88dff0f2c2e746fd845e2f8a37ac26d0ad91bc606282288ddb0c44321817c8dd3068c0cc46e5880a0c9236cc6d907d11186230846709d51b766ce86ca8db710141f386d9800e0c9236bc5c906211b566fd8dc88d3f115c34f46cf848a0392366c00f06860c8a365c19f02f91b261df83208d8f09146bf46c58c6e0b92335c1810cd51b0e1b383ed06491b0613d824104551afe2b2853c8cf719ec27846bb81fe038c30a8dd485070a0c11446b989420acc0a346b787de0fcc64146b19a0e0fc464546a9834a05f2351c19d02f91a7e1ad8dfb0cdd1a6e2d883d70d271acc320467787e219da1b8c2c106e11a4600a83248cfb0c2c002467b8d660f5a33cc015032119de1eb86759b8e0c52339c343007919c6060822a8cdf115c1ed466b8ac20f6c2d384510b2909fe18588ce81d305a4074416782ce09fa0a2c00f0289114e2dc84528cc309bc7034315860e0c522b4c5bb0ad104f60b3813c8b5716dc2d540a782d6029a189c30706250c4618383108b3316e42cc417d82ea05f20bfc17502fd02b60b580ac815305ac054410b82d2042a083c169020d04260b481088b3716e42cd459f8b72167a2cec5b90b390d5e184835686b30c241ac435586120d521a9c30906a50d6e184835a8c6f) (ReplayFast.packedGroup 6 0x1344ee4abf8222110422383e295730d8c1df8364954f16842c94a5d89c60a9c11c86f09447187431d49f9878614ba4eec309072a36424dfc4c30ab126660f681eb0609264611482670455064e26884d30325260616381911446063a4a3c3bf0e3a0fac4fc83e8926f0fc46e4463f8c1618fa498cdc91bd6160a33fc3070cfd24464eb84b306c523ee2d085bf8b26163c16b85be91d30c2c6df48ab80260e2c038489b800e01c2447c17b1bb635fa444c17302de00440384885883209fa43ac03d001a06ba439c4df09d2135c272888900a2002c1a58a67066a00da438c1ef1bd921a6025886884ff13fc13f4869808e2a120c3c17302da024a03dc07b030e214e0258047106f2a143acc17302da190e1d1809280f701ec0c345c994ea2c4c36e8b22830f061c027804b1589061e0b9816d0122013c0c380471539061e17d817302de0bfc0b885a5030e002c0d7803a830f135c26f818708e50b6e0b6817101860b6a0c3c17302de169458a8b2503c229dc0cf81970c8a3674145817302de16940e081c5030d090e0b7817303b601ba0c3cb2514ee1b2c58a40a782e605b404840a389ca135c27484df11120fc4563403782e605b40b78171000e24c40c38011001600dc422883710a6029c06488710b92028c12145c982e605b44298171106e05bc42282fb05ea0bfc17680f510e6036c5798a6d15f621a43214243823a21d2053c2fb030e0bd417682ff00222b640058a69006e029c0cf8e00814f05cc17d82ff035a216a01bc1870022002c01b80a7048629a400d82fb02de0bfc44d4243830e002c01b8a69014e006c17d801105fe24c40b68243035a24da121cadf05ea0bec17f82ed15b20464183872b02e605bc2e386d71b3a0d9c121817c814f061c01b893115be05c40b7888502da223c08c811b1156029c183872b02e606e403a83670dad029e0b8816d111e05cc04888a100fa2ab203dc17309be0e14513403782e205b401b888f02de2214498818702320044005807b02e205bc44287590e56029c06685c890d3069443340a782e21d6439585c70bd23674053886914e22c3c46ac1a3163121a639585c71b3a05cc0b786d702f60d9c121c1c500e9029e013817f14e101ee0b887590e5629d458985c70bd2009c0cf8b22806f061c00580111262001c0b68171006e29d407f801b15f603d453a80ff15f6139417d816f09be0bfc0d688d50192266201bc007030e0044005886902da05c4474801b006e032418986811b02029c53680f30482251c03d8d7f14e5029e0c380070022002c474801b14e600dc00381870022002c43480c701920c4c34485d502f60a6c3408d8111d2080400d8261128e01ec0258a5d02c6029c19e82e5048635fa03dc17302da078403d88ef8122299a01bc007030e004400588e9003621a449882fb05da23ec12788fb09ca05b40b784df02e203d44c0821b11de032c01b8910930305b40b788bf1202048c4a3c3070e5605cc0b780050b8e1b5c3448d9d06ce0c4c03a80cb038a05ea47dc16f02da22fc0b880f311f6036453648e990d20bec0b782ff0c86226a434c2fb02de0bfc538801b10d2226e0d688d490d329c407f8af300360bec17f80c710d206b44c0486982e205b407982fb05fe086c0d68991023624da0c3c93105f605cc0b6816f05ea0bfc1768a99137e21a442988bf13ba24dc54380c70c86251c0c38a8e90d305cc0b7889b10d2211244dca87137e24c454c82fb05ea0bfc176889b13ba2a544348aa711d209045318195001a19145478ab19b1e367418980cb02fd27760b98171033a006c0218a62937f05c40b788691109190e06480c70c8521a64348a86913705cc0b68ab090d305cc0b889bf0086298c54a88691136068c55140a389ca137c0514869937e05cc0b8804314c624c400b800709ca05b426f80c9018e03fc54580f510d2006c4ccc037133121a6272817309be21c4434823d082926fe54a800702da05c454389bf048203cc5458245155126fe0ce817302da05c44df8837111e2774558c1e100fa024454249dd92622a6417d82f505fe0bb44ee8a63001a2a3c0ca864d0c8a17746ce8313019a05fa4eec0271c5606524dfc19d12622a6400384e505f605b417a84df05fe0bb40b880c9018e190c547800d030e298c4ee80ff081a0b6c54548e9803224c454c82fb02e605bc17f8171108a221400d88d511d207845538241035a2a540c38195150e23bc32680cb137d2a9e0b8816f110a05b445f800701e623ec06c8a8a91d305bc0b688bf02e621140488aa711d124c6007801314c60bb417f82fb05ea00545478931033e2a52498c00f0026298c5438ab101fe24c2553c07d150924c6003817102da004c54580f30482003c00a830d0e560bec17f8a95154e06b43d589309563003c00a82fb05fe05c40d6889a954f0bec0b6816f05ea0bfc1768ab1002a004c54781ad14c62a9c54a4ab185f605b40b782f505fe0bb470c8b2314ea004458981ad154f067c46a8119126d2a9600881df03212a8622c83da953712540a34a9184ca10e40848e3f01552a3613482090369287e26181608847031450f822b1ba20b2c0af84231519287e06282d1143e057c546c4b707d52a2622c8dc89503133c26d83a894fb0f5c6e3831294df0e8c1b04a6b840e0c12307c60f0d111f161e780bc8f1b128470f473d84ce)))) (q (q (ReplayFast.packedGroup 6 0x1762074c17102de02a44438173109603a400d88db026f006409ac2fb05fe06d2085c97d09f503a6074813502de02a4483816d118e0adc0b9884b09ca0bec0b180ab067a04dc493856d0216154c55388f314c20a34172413782de05cc054884b026a05b44638171110e0bec1768a9101ae036412788fc821705c40b780a9110e097408588f281d304d40b780a9120e05b4463812302e6212c47b81370912121448a891b01d22c0c2c88139029a04ec055414d82e205bc443817310961e14395801d12261b5c18b8b42827703a40b780a9120e23dc14985b902da231c15b8171110e139417d81630bfe0cf41ef82e50b320994298829682732c0c2c8816d02de04dc07480a911ee121448d8489122a231c0b9884b09ca135c27484df00f2052c03f8b09122e0ea416d837d081904de47b813701d315cc26b82ed02da05bc47b80a901d2241a09bc16f0152241c14985b9026a05b446382b702e2221c27282fb02c6167438f872105ee099412e892711e62c0c0f184af0bca10cc31e856c826b05bc054890702e6212c17f83bd076224944fc891681d315dc2ac81e2815303a409a8137163202a209bc17302da03a408d885702de16f42dc892512e21414283896300ea015452f413589ae0bb42b8817302da03a408d8857040a24940b781fd117614244b180550a0e23dc2c8857901da2aaa054c16d01d2046c1488aef02c605bc17a84df01521324219843912ce249c581893b03c60bdc2cd857312ba150427140a981d22bbc054826513da249a085c4e50aa502a60b9816d01d2046c42b829115de13940b1816f09d2384c172861f1296258409d80a9026a0c0c2458137090e2454085813912cd04d6074811b02da25840b680e902360e5c19489648153058c07482911c2604ec17b87210b82178c0b9816d0236215c26b816f05da04d405484c500a6015445d89150a1623dc2ce857312bd04ee0b9816d01d2046c42b829102de0edc1de8915124a142445d8053039104d62e083030bc604ec05440e982e222b44f68927087216ec074813502e621bc0b6895702c604f450a8205077a053c0a8814d05820af454889bb11f2006400d8a8d132504f627482ff0a5d03a6074813502e621bc0b888ad02da255c0b1816f05c6099412e892713b62c0c0f184af027a150c2a288f7141a123421980c90b3e059c38f805300aa17944d98915077a142450a413d82e222b4132892704ae23e427286f481d30bd426f853101d2286427184d705da15c42ca41398032380a074c13d124e14cc506853513b605c44568265027205cc43780e91366014c0fe8531026a139417d82f509be08fc20a8179062e072c503894b0cb504f629884e505f615b209cc53109ca0bec504829702e621bc1db80e91366014c0fe853109ca0bec17a84df0a6a14cc4ed8a0d047e10540bc830d06e903a6298817310de139417d82f5027a23dc0748201132615b44938535167e276a074c13d11ee12340b9886f02da255c26b84e901d228542848a09076e015414f85e30cb202a41b9807900fe04e214fc17310de04f447b80e9142a1424504805502e222b417d82f50c5a275457c89da81d316e40b9886f02e222b40b6895709ca0bec0b180e9052f15b4493413d826a05cc4378171115a141c2858a151412015424582970c5a04f414f80c713b50a7e17d82f515f10a5e0b9886f077a135c27485e30cb20b841b98079072a04e61a683a9141504d616e82df053604e414b8135053e26cc4ed8a190a0e285458d817310de0ef40b888ad09ca39042198439141a2b4c4934b1b9366276c0b9886f02e222b417d82ff0032006c7078992930b167c1db8984886308141de8430942f14142ba496d876e01542fd862f06e524960b6816f124a046c4b649ed89ca0bec2b74927924e285a47bc16d02de23da0dec1d5037925366d186090b8d249e0b6816f124d23e60b6816f13da253408e88f891c705b40b8800701e921860b9816f10c201544714af983aa08fa57ac38f0125271617682ff1b6921de0b9816d12ca21dc03e89c493c30e141b145b5818a1bc42da83e892e7135c176855892bf15642bcc95f0af215dc4b9495f92be255a4b7c5d712f9055631085e715e9053e0a783bd040a0c0c172813702760cf430f82e10296041a0a7c205029d03a6102843904ca0a7c074814f82aa054c0a782e5067a187c4b740e9853e12341de82050872099418184cd02a205342f382e1026603a24a5c61f067a10dc57c493b89ca05b4130825d1276252c2a289e08b37139417d816d0e4215b429885410b352c660b6816f05722c2e0f18b0389ae0bb42b8459b8b3625c257cc01d07762bd60858133015918f62a2891a8837180431e841a921705cc0b68851040a2562446c16d02de256c08e890a8def05b40b786f6910705b40b7817111060474446496f85c204cc0834927924e046c4b74aef82da05bc0b888910236221a362c0d904ae1b140ab495d82da05bc2be857711ed15d60b6816f0aea1bde37b895c936b0dfc00989b506c6272c1904aed84ce093a35bc2d703dd1ac635b86b095d708fc11245d38ba63722573c30b060e2eb2570c30b060e355256ec62502592b66223811681e303c425e815c95a709cc2a2856c959f084405f4acd80960012564c407081213aa562c37d06c52b0e0bb80048d3f013c34f49dd8a02) (q (ReplayFast.packedGroup 6 0x28940e0454585ee151236bc5d513511b16220811082c702bc00381628d4b0714341c28b0381174e22b804f0ba5058e0d9803f82c600fa307c60f062917962f289a88cf706840d28ba28cc3069407f83350392203c013463d815e366c316c09305aa057223ac3f108e918863878682893f01bc039849f1c3d187e25988ec8bff1404386437b86f613ac1cd83608be70d941b084b1092211c22f3c16f02e601ba2f2c5ed0c81178e1b084b308e1176e29e89f28ba30aa451d43fb82ca0fea2ddc2671b190e0e167802c86f70dec1c145b58b1216d2153c2a70f1916d615384e28b670d9455c85f28b57133c26884148b3b136c27084148b371a24189459984d6044a2c8c3e70b220faa05ec20b0179164624784148b170b5c2ac457d8a0213c22bdc27b01d914f66ce8d8f0c0e05fc18984f90a7915e618a84311b9115de22b83588aeb082c0f74569860e05d402785d88abb05d438685d5033e1b2c245868e8aa7031411345458c8205fa2a0c48f092e0d8a28fc1a10995141620c84fb0d6a19ba27dc04f0009133614580ec899709140cc871300d9132614586f0898b06fc0f081968953002c6c544a7851608a2246c19f0d96065c245c1c51379121e23589d1090b251c1b2448188ae013c2e844138d3a0d62208c41309b2104223fc1e1131511de22a850311d10e0e1c184ea88eb0d841b2836708a2284a229c6b5151110c6228836706c50fee2db893c876f05a436243b5861619ea1d8c4ff0ab90e5e18386d6826f09a409b437582d628ca1b9c01310e50c0e1648a3e85ef05d42eb42e586fa2442171cacf13d506ce0058986836306cc17c81b085bf030c1da42dd8962279215cc04f13e903c616880f0856f1114569429f85b226fa14bc2d9143d0a4621f86f4851b0f444c1425d818a0f9a102c27911a1078e166858a80d7126c03541cb83aa062c0c88007001a06fc546822683930cd41894167850208e4112416384ea044a0aac3c50175054e1be829882a310140a7c3e7029b001c19141398502266209bc2cf0412093c18280c1050208a433081c082530304113412788ee133c23a412387e623a2090c49309c5042e10b89f881d312d42ac40a982de05b458580e90152042c090816d02e205bc093887f04ca10e40b9883d0b76058c2be84a70572048c466847f0526167438f87210bca0bdc1db83bd03fa230446485091175048e08582b90152129c2be80e9024205b40b8816f024e21fc1328173107a16ec0b1812308fa2304282850b119222ec102828f08620bdc2798727117e16ac28c855511860c9c46241238152042c0908127026e0ae4253857d01d205b40b8816f10fe10e409485bb02c6048c45f85db0e4616ac2aa8139118904ee28085d8827305b40b787710e560c9c461851f0bb104de0b7817302da20f41db83bd11821414464412382160ae405484a70afa169c074812102da05c40b7812710fe099421c8173107a16ec27284d702c60bd400e83bb0bb6133439186210b5604242aa80d7118a10a42ca85b4821703a42dd80a902e605b40b1816f110610e413281230a622a9c09b811d090221444b981e3094e042c00e83bb029e04e42f282df03fa1c7c2cf88bb0a0e1bda085c0a902da05bc0918aa7026e04744b981e3094e05cc428848101d2220c21c85bb02c6253c085896d069e0ca44a9410b815204dc08e816d02de048c553897303c6129c08f84810a6203a44418265087216ec27482ff021614bc09cc16d02e621440b1895912160ef40a6410b82da25444a7879502e6214421c872b09ca13a400c801b0bae1b5c085834b0e0a0c5c352895501920fea085c6df04ca10e4395810b0ad104de0b78173108602a44418139003604dc469413982da05bc0918aa712e6078c05488bd095205cc421853101d2220c13284390b76058c09c813b1212054416f81fd11be14242838903130a1bda0a8c16f02c6220c0b9884302da22f4254813b12120b140a983b702a2285c481413b840a0ef40a9413982de02a423f847d0dee240c28581c0824705bc054813b023a220c09c847d08f624140aa80a9027204ec08e816f08fa240c23d890502e6210c09e89090ef20494074872b02da059c03c807d11ce048c4b781e282ab05bc0aa890282cf05cc0b78843077a081427284df01560cf437985b309e6105418b890082ab05cc0b7884309ca13a400c801d1c06240209cc17302de02a409d811d108604f448483bd040a12a4074888304ca10e42dd816302aa133446985e7026e04e40554155803608040a9c139099a179c055415182e605bc421816309960edc48185090a0a239437b82f70e42167209dc4e905fe04ec054816d02de22f4240817310a203a444182650b76058c58181e302a2054c1db83bd076225444ac89530a1214144ff88bb0dee250414d859d058621920a9c0a902da05bc0f18151094e22f424080e9110610e42dd816305ea137c2f2871f08a61bdc2ca84e282a30bd426f857309c615d20a7c01d077605360aa84cc827714bc48540e9815203a408e816d024227b44ad40e9815227b40b6816f111a049c46540a9815203a40b7890702e6212c102813d124904e60a581531c6a0422091c2ff0d6d03a60b780a902da231c0b9884b01d201f4475807905fe0bb40f740e982de02a4483816d118e048c3c2872b01d215cc4b981e30af6) (ReplayFast.packedGroup 6 0x255e26087fd0a461f2410685191029253e4c08228927b17a40cf8ab1004d24962248566922715442a4844904e615ba483c40507cd12162428362920b10ec2d948f9891e10ec25884ea90cb219419148eb80920db41ac487384ce09b42a54865864a28b41f44857896613aa411c0f701f6111c26084ea86ff0dfc19044ad8c9a36ba1dbc2bd076d0dc625683708bff0c242ff457d861215f227dc30909f50dd610083748cfb05dc33e4673801e19ca3c2c5a10b191c3e28583628e0b06844bc46f38b421522008c01110451a6e1f88c928cef168428a4675818232f232cc17702ea030465c463f83aa1a0a30ac63f1b45167e2cb81c50a29151e2808c6087bf0f7c2cf41e5860e219209ec3f10e0d04ee238836281d70f540f286831bda081c145813d07e204ec07584750cea0ca419683a107361f840f7840b0b2a163c17382ed0ede11442318225126e13ac116823f0d56150c2a386090de6113a282c7010ac1079606083d5027a04ec23a83a103ca18541b385048c2b0fc433b83150d0a36ec30a84191512334230aca891a9107961ea813b027a11d41d080c107e203ac0f2850506ce19dc18a84190d021a243428d810baa36ec5448cc5091633ba282c36311f2124c23841e587aa04ec09e84750736271c33a817712ba0fc4383898300962f7209ec13b01d6261c183813d018218540f286590a0a32c43828cb68cb3323434d8c8e83cb0c1c48986f7120e215c49e845903c9185630a8c9d0cb2326a382c4ff0f091ac66c08d9d09151a6e122895e83cb06840f280a0827b04ec0758683051637b40e281e112de259409e869b134e2f9c38289828d370c345f086b1130504f65f18c99008e04f2282c24508320494326870112ce13c209ec3ef0e0d049609285d68277141409d813d01821a6c387817702ea253a387c3f10e1e24ec36a84ff1a6e35cc4928d788e1f23a422c8ce5117e35e234dc50502760fc409e80c1060e115c49b86af0d5637a46c7831506ce23e42cb85d309de05dc0ba8cff19fa15fe2d4857e82770c1c4b6813b120a32a46428cab02ea196622c898482770c1c027865902ea04ea32ccc8d191e1bdc64085cd8832255a282c505027a0304341828b1bda07140f081db12ca0fc418386590d3633d40bb85cc8d371a6c4d388731add1a6e69a8cc91a66106434d45cd997a33d45f985cd1a2519661f88457126e1aac6c7831506da19640bb817517e1173636380470b9914164b68683051637b40e2896503c2261c183870f0a0a0fbc4758c85194a269c649470f920a1c3c32c435187e20c1c35a86890e1a24dc1a88314930f05dc0ba8c808a0b329c2828cb4930b13fc45b4983808e1c1e183870691f314542868213079a27e447c852e92ff115c4bf497d8976139a4abc24512ad14ee2cb85650a7525d61e7834a92e706fc0f589fc92e30fdc35f496f83b603b44f083850b121452421c307108525b6075813c83cb1c3413d85d503c9259e4b386c6824b1064092461785b215c2092c6170d6604924b3c5210ac1259647d81c292c308540d7495f8832242a4aec1db070a14424a1c4ff1285256e2d1850c921713fc48540eb92961d6407549018b422404553467587e20e8c537836506ce114433a49598b421542075c94b03aa0bb417f80ea8ceb19d449b495788aa28bc46083da92a703fc071413d929604f41868007129607544a9495588de02a24a9c4df09d2179c514495189fe2e7236ac4ff1a2915de22b86d50aed253e592894b19e92536312812e9297001c0ea8a42928f13fc64e49419b762a2249fc4571a6d24f627f8c7e839317740e4493b89fe140467249278182332a390c7211bd9249620c824503420f5c32381989237266c0dd457987e215e238fc0070e3d049609286ce81cb012c0a580e51ba9245e0d0899a922b09ec0f2c1e502f9230e025814b11863752489c0c118f924460608cc88c2b030463a40e58c2a0392485cd9f030228ba484c047182d241e0608c7e920b030463b480f866a068c0e4880f1471240e22d83589203163447ec2cd0ae1208e41181d30bcd23e626984e108520cba47bc5510a9209cc4f3472782ee1c9a479c31106620cba475c3070ba523460ba81a111a122b606288ac91cf031466e48e5866a0e5a46fc22f0c1f0fdc1b6860e8bb70fdc1178175060e176a069c0ff01a5234e19a8a3891a317344c643f5874e0e7c275433386660fd418946218c420c52466c175127d21ce4398c108917068424542ef89fe0bba465c04717a923263418ded038a231e0f089a68f0b0684347870d03c217543c248c5860e373a461c627026123063598700917f10641da4125824a0f6a3cac0c50f2915de0278576911b031444648bd87e6372245dc2cb02b9196622b850111d1180e32c8602904f209c24f460f8c1e368a456c0c119cd22360608cbe8c5b18b404a453d87ee14f2441c0c501822faa43fc4ff1a7d21ce1f9886e8e1f0fc41f7870e90df011c0ba822f12992196023800490af030463c4851827e0a9451a470587e21c12383cdcf000a0d9c35a870706c5210e02385d68f2b030466a4785933606fa3bcc97502fd1c9e02585d88e470684320864d091705f424589ac8e430784363471f815e00ea387c0c118f51c161f78cae8def030463946f581fa026c01e46f381fa034a376c03d00760cc40ce86ec8dbf))) (q (q (ReplayFast.packedGroup 6 0x89c1128cb9018a09ec1458cf719fe221467e406799fa28ac67f403381de1f7c0ba8177027e2c3458880330fce363415a8cf7011209bc03387b0811304fc014872b0ba22662033c17502ee00a4588822d04e208dc3b08cfb19020fcc29f8dc905261aac1ba86090e8203540448066806700a43958281051602b409c81b904a209c411b826f0f7a1d843d8803303f6199c17e829d0536206c04f8782827f03bc014813f04de1cac0e18285143504fe3ef87c9057601e40ba81770f6207d412a81e90cbe0c3c31981a7048e0584138813e82c3035c00c817502ee043c09fcc8101fe1d82077c7df005201e4395817502ee03bc11c8235047a26643e48ded057604fc0f4865f061e18cc0b087b104aa069c12382490032035c087856b0ec2205c06c816882c300a43958239046a26640c181be827f07d40f987b103061ef2077c7df005201e43958167044a0a14056813f0ec2058432f80ef0f9226640dc8275031503be395817703d203bc0f8830482c304fc3b087df044a02b414587d904a605dc319824902c209e410c881702d31e742ab829f103905863ef8225015a05dc3ec82530c66091c06b813f0ec20a140b3872b060a07340c581a9021d04fe3ef8225015a0a143ec825302ce00a403c872b02ee05a409f8999060a1f240f881cd03d21ef40c5821d052a085c17e85bd102904fe3ef8225015a1f64129802900f205d4019866d0cd2194c33280ef0f9206e43de818b052a09dc1188233102e031c29a8783054e206a077c2f902ee07a40fc81f7102a1d041e8852e815b0a2c14282bf057a20744df879c80670a140bb8219048e1e7406b80dd02ba12f44064029806605840b381610fbe00cc01480ef015a1cac0bb813f0fce27bc15a8185046a0c1416a82d70f3a20740b285b703561d8412b80d903a2091a0d5c5b702ca1f7c3f382b502ee06ac40b82590aae09240e8c66705fa046c14983bc835711342b6418582c204fc019872b1296088a09fc03301de02b4395828503720c1411a818b04ea1d84056872b050a0c1401980ef037208d40c581ab0fb21ef40bb8303016e1d0409f878300a6031c5f14161806605840b5c2811479058607782cf006602b4395830502b308d40e54033806603bc05681ee822b05d40bb824b1972106467e409f8942138a019c0ef02ea05dc14282d5059e1e74618814b0ce232e2014c17502ee00a43a081fd0f7a00cc618809f03b62fc2033c11b0f3900ce014874103fa07543de402981de02b43958177022a20540ff82030f7a1ec401481d1030606140e987d9017602dc26d84d30066362c0d5876102b60c140a3879d059e1e0c3ef80c701b231d2014c0ad02ea05dc01480b7035a16bc03382750fb21e0c3b080c7190100a60ba8177186203bc0148d8b1972052c3ce82d502b1045605683d1017603b426e80ad07a202ec0058d8b01de1cac0ba817705020a140dc8dd1060a1ef43ce81fb0f6200cc13481ab0ec21f7c06c8cb881df1f2407781f903ee205408a874081df1f240b080ad0e5605d40bb80ef0e8205ac3ce807d03d2197c1878633040a0a04142830504a208643ef826904d61ec43b0801b034d08661288177048e092406f80d9101a1d8413c88170aae207425d88fc840b1f24077874102d61e7403e817502ee06f4618416b8f9203bc3a081c302c202b4395817705020a146e8830502be035c128824b09821f7c3fe8247010219b432981e882c30b0c160881d0e6a1e7208ac0ad022903be0568ded0f9203bc40a811587a228c2077c51b0a3a20743fe8a5b146d02b607787410432205405687c905d6146c28e881d0ffa37b451b40ef815a1f2417981f102ee03bc3d8820f042e1ef440a81150f3a01f416081e90cc60cf4170805100a6015c3c18a450fe103be17580ef02d6058414b8957103905ae05687c902ea05dc3ce807d186202b43e4817703e21e7403e82c103d208740b582f3039a1ef455e82050fbe095432882fc840b1ef405687c902ee07c43ce807d058207a410e816b157a081410d87d9052a096c17e4205815a06ea077c0ad0f920bcc0f8817502ee081461881cd0f7a04543ce8abd01dd081605687c900fa04543ce40ef8ca203ba08ac0ad0f920bac39a815f103a130429187fc81df035c0b5817700fa0b040f482610cc608743b0863705fa055c12a84ab0fbe03bc40640ad85d6081c0568115103a1a0c2ac41c799fa16a467f411585d602b4103820b0e8208243d8820d102a16f40af879d058a1ef40e380d7022a1d8406c83750fbe0a54147865b0fb10456103820b0e8208243d8820d102a16f40b587bd05f20bcc0f88651022a0f641318205102d0f660ba817707b1045600c801f022a1fa20e3c4af058a1d040b587bd05e607c40ba81770ca2195c3ec825b05fa170431886550c9e055c0d3809d038d195e17987bd03e21d0416282610ec2194417c86570f06387c09f84d9093e002c08b4657858a05ac0ba8053038e195c709825502361f7c32dc21b0fcd194614e829b077b206c3c6878284c305d40bb801b04c20dd40d38295051e19443ec87e70cce086c12387de815b1344267820b0e82083440a83bd04121ec410382f905e602b470f874102ea05dc2d2806f001625745c940ad89a2133c3de87b105f20bcc0f88175028e1e0c029829b038e196c19e80ad0032257600d81170ec1) (ReplayFast.packedGroup 6 0x1cac28781bf041a2734182406780ce34fc22d8d2e80cf116449f4063818a0fa2019c0c5090900a62a08904800300a4019828b00ce000404180ad14a20004019828505021cac0748305039a0a2c01481211496018a074c00100ce00cc1458029046a03a4249847103aa294c2a940e9800200a4019828b00ce020c52880ad89220d7423940838002019c019828b050a0a04014872b013e020c18282350aa609a405681b9031502b65268000810702b40198001039a00a41458281010502b63a680008113124423940838412083403181210a1d018e11e818a8003019c019828b050a00a40ba8177000230c40af806303c602b43d2880314b2020c2ba87d480c705dc0ba8cfd005200cc0f1838f050a019c000815f18620a2c67f827b09de02b43d2858502961c4432c86e304be078403e8749078a018c0df400182ee05d4019828b19fe09ec277800103c202241c78cfd015a097c06ac58502861b9a044c0290066019c145809f018a05d40bb8001005200cc0f182810e562664044828b19fe09ec2778cfd015a1e9407485850aa61c44120824b04d61bec65c876b01b628ba04fc09f024d0006044817702ea00cc1458cff04f6000427780d519ea0264056838f0b0a066c1ad40d581120e8c04c408982ee05d4019828b19fe09ec2778001029204c43148719015a1612033c161006600a425984b5096e12c4044811505160a1439581bf00ce00cc01484b3096a12dc2588089022a03542a9828b02ea05dc125826b197202b40774161811200cc01484b3096a12dc2588115018a134c0dc809902ea05dc618872f00c7002403185ce81ab00cc01484b3096a12c40448115050a0a0410d80d503721cac0ba81770f9a084c1828273046e058467d40d581aa06fa0b0ccfd0ab6159467c40d5805212c401981610112031425b84b50966045417c828b050a07bc05680d482c300cc01484b3096a12dc2588089022a0a2c142872b037e019e09c8066822b0314268828505021cac0b08235047a0c142c881cd002a04540c64161850a0a04395855303aa062c1348305022b082410b87cc811302240ac8033051600a42598089022a12c425b84d10946133c14282810e5605dc18281f1039a06fc52b8a4b081a082c0c5823d043e387c07d80d30242044c3dd879b0efe20243ae873f0fba1fe414d85b900fe0eda08ac28505021cac10d811504d21e04525411583aa062a044c033051600a409384b1096e12cc13d872b02ea05dc67f8cf70112026409c8cfd02ea05dc442827f0cb232e408a80fa811300cc01484b306c212dc25a84d305160a140ba81771862019c39781bf00d2173a033c17502ee30c40f7820d0416019c04480ad1005022603f80ad0e91019e3d287990a321e7a01dcd8d15da1bc2019c0670ae600a40e1808900761ffc0ba81771862061465c8033018a33dc093814b01d60704679820703de0b5c0b0849305ca11c2019c1c3007600ca0c2c1c300760304019c03303de0b3c11540338066070a033c7ff02ea05dc0338cfe82d300b4341406782ee070c3ff817502d233ec03382d70b42163a0b4c1c30ffe14c403382e705d20b3c5754067838600ec03341618f461e4a09fc1d90381034e0698d251a520fcc64840d381a61c5c64a40d387ee0fc469d403b8112070c014813f02ce058405681770052070c044813f018a05d467b8c810cb205842d380d3000e1cac00086830b1e08940e282b1048226641358269022a0f6c35686af0c2617d407180ff172600ec38f809b0309058606980290386022409f80c1018a07b40ba817702c21a0c1128167190233dc0b483db022a093a0b4c1c503c21cac0ba800102ee13bc35686af0dc61bec2fa8527071e024c04d81691332075c0c2c91917e105a6120817502ee04542b08cfc82cf1cac4a5416181a600a40e18089027e1cac4a580c50182001c0ba81770cb233dc0758cf3044a385423884d1096a12c42cc80ef8f4a1dac06d881281a700a40e18089027e03140f681e10e5605d40bb84ef01de320467b80eb19e605840698127038200b411b8cfb07e6372435686e30a4e0e3c4eb40d382c205dc01481c3011204fc062817501de33dc6408659045a03040f681e10e5613bc341802d046e33ec1f98dc90a7e1ab435585970dc618242c785271b46034c25a838f17e218f45c9416182ee070c07781750052022409f80c519ee320411681ed0e56169c05686830b1e00b42cb823719f60fcc29f413f845203bc09f80ad01d104fe0f6872b0d061cf411540e983da03a406a40ef8e5628f411a899881ab1e94395817502ee17444cc826704e21f8c3b580d91972092c13880f2815b05d40bb81c68113070c014808905aa1cac0568999096e03540ae824b04550356060815c815b0b5425b815d01821744114409f88e212441b0408983860b54033c1ef0067081c0e0402980521ffc019821b039600a6014828b050a05d40bb8088805300cc0ba817700520b3c1698ded00cd00a60148033015a07ac04f8269035d027e0bb81750052035411486f119ee03ac6798c810cb202b4019872b01de027c4cc826b0ec203fc0a28b92813f05d40bb82af013d03be0ba81770d06022206ac0ad00661cac133802d038102b60ba81771bda02260448cfc813f075c3c1813317e102260bb817519fe15345154033806603bc0ba81770252)) (q (ReplayFast.packedGroup 6 0x8416d801e804300dc17f82fb003208840d681fb00422c3c0b98adb0472007406387330206151211cc03703f6135c0b684df02e2222c08e811b113e226414582db08e108860108019006e05cc0b785a5152a288409a81fa8043006401b80c102da05c416d80f30482007c09a81fb004200744458753023213c20fdc17302de05c441f801d1101008616d801f02da05c406080f30482006417d817305fe00840da884e8043135c0b984df0232047408d81990c9a081439c82210e85007e01b84d702e605b40b784df02e2007c010882f1062047408d883b044220d208fc28b1389040e03d817302de20fc08f885c806f03040b68171006e0b6c07a8417020616ec4348ac7157619f435a856d154211445688105851602a2081c03700f221a40b8816d018203d420b82db02062b942b6845108b202a41458af0820700dc03c886902da05c406080f3048203d420b82db05f60bd417f82ed02061c6c54a80010ada19346bf845903c237b45554103847205b40b880c101e603d416d84d702e605bc26f809d02661cb441e882f108a0a4c0818105064e17a42f88847004a016c02e83ad03f60d9c1b0846f0152212c47e821b08fa2134250829507f5028e0258000806f05c40b680c101ea01440048037064e061c00980f30482105c16d817302de169411c82fb05ea0bfc17680a3155a380457282430b6d028e0518ac116762c8c589824380960c2c2c240a3860e028c58b8ab507e20f5c02584ee81470c1c12180a307e2012c594893d0525090e18383130d121a146dd83d7165216bc56342398472090c471800b0026105c5348a7505b616f453c45c188a2156a11cc0c109ae0bec0b9816d05ea137c0b882db01ea105c6c585bb10d208e4339800d0b8202a423881c30452171e47d823e8b83135c26f828b08e2170459d8a9f04320d9c1b68363169117062e084590ad917065788b430b7b0fc453e423994f215b42288459047202a22ddc16d02e2030407a832d030d16de0b9816f150e169456b45af80962b0a2d3c17302de002c038459b8a0225fa2c2c19f09e108ce2c282331659164e4bb8859003a224a2c2c19f11a915f66d18609052515d6102864c8adb0c2c27783da8ab73714312828e8ab305cc0b8803c8aaf0df4190431d863a0fa2293c0851be6065a27dc2fb02de0bfc0b8819f035a2252278c945052d12b610284ac89df001435a44a182e605bc04e81331081126647a80c911491206002859a88ef0c1c1848b3888270014209443584920d5a1ecca7701fe2b8a1dec4d709be0bb4054803b08dd0ede010801f1065092634c828e846305cc0b7889a83f305cc0b6868710ed06be1b381d5035e03040e281f905fe0bec0d680eb060e05bc0b880c514f22c5c5728b2915fe03fc0cf86cb1bfe2204320811905ed07e6075800703f2031458b41af849207540e2836702da05c411881af01520d940dc83b7065a03d21dbc27b060e05cc0b6800900160244434817510d20bec17a82ff05da2ad45798ad7151e052c09981b6876b0c1c1fb82e082eb0c1c0b9817104320a4c1988d9d0d46010a000c00102e90ec60008706827b000409e41e5800207921cbc00112150496000812487070004421435180020d421bac00108ed0cf600088e48677000445f430f800217fa186c001116d039600080e4860700042be42fd80022b32177c0011b110b860008dce85a3000424042c38002174a160c00109f5048e0008122857f00042ec42bd8002277215dc00111d10ad600089f0855f00041da42ab80020bba153c00107610a7600089a481430004050429b80021aea14bc0010b950a4e00085c6851f00046c9427f80023752131c0010e1909860008d9e84b700044f9425980021b4a12ac00109e107fe00086d0800b00040024031800200c20dbc001036d06be0ea823106ce05cc0b881af0086000419881fe835f0bec17f81ae84a700044ca42518002230a124c30d048f13a426f89328463076c118423985162a0a118c1d5046108ce0d281a3161d08c61868988843b0d9c10cc001072d081600085d68407000446241ff80f60e5a0fec45104f602a20fcc17302e21bb20fbc36d0c4107d60ec811281f3111c07c41f3802a03a43c0819083e312d426341e984e2154a0ecc441088e0f9a0ebc215017d074621d849909d5073616782c90455071e16880f702b506f615684e2815710d400f84f9067602aa0ddc3cb071906ae163824e835302ec2e7820b0375069e0e681a90319066e11e894e830b0aac0a3417788060fa20bac30b0bad05a61338683070637b20b3c5a1154e163c25a848f08dd035612f85a901a9058637481a31c56234a09fc3f7101d020e24784b509d500ce019845708b2354a019cd5b08b6352a000c72b000200cc145808302d237b44cc813f02ea058411a8167045105d6019868300021144145870f0b2505a604180330002114414585950e5605d40b4822505a6070453581c282d300cc6f6817500660004228828b0b2a1cac16b816882eb00cc17482f910e105860ba817719ea115c67b413f80660a2c2dd84c8822b2c8422d84591a19020e140813e8067020c00084510e5605d40bb8cff08b6116467a803319ed03a600a818e8107056404187ff050203a427180ef847a072a074c00108a205dc24e849906c6018c03340ad859e06f2041c1d502d6) (ReplayFast.packedGroup 6 0xc020bac08506ce13a417f852f0a2101e603c801f02ea08641f681af15fe0c2c54581b7032a08b425341b780f206bc0db4219810a0d9c18f808506ce0ca41b041b7810a0d9c09dc4d709be04ea0d7c01f018e2c140428367080a1b6c195831e80f3007c1618079010a0d9c00f817515162bec0d78329052105d609a808506ce007c0b9816f1112169c03a83e115e629b40e28afb060e0bdc32086a9160104d600f804b009e04d45574085803e08645458047003e0b14557808503ce2bda042c01f058a2abc10c8a8b036e2bf40b9817106a60a3c6f8817506fa19cc536809d125202120bac01f04320b1457d817509ca13a41a5829187f613c20bac17302e205d4148803c86a7007c557817305fe0bb40b8830715f619cc53681ef013a1cda162c01f036e04d20bac01f036e2bf40ba82c38eb22aba0bac01f058629b456a800f15f6080c0ba83f115fd05d600f82c314da0034579800f15f6080c1f682c504f607040e28174858b007c00382c314da2b5410c8a8b001e2bec18385c107d10b0e00f82191516027400c807905f605cc17a82ff05da2bdc43381b503de079c0d188588433007c0db8afd02e605bc1f08afb02ae1d64557804b09420862038c17302de01c20abc00b02ae169a148c331043109961848004836f007c1328aaf036e2c2422d850102e605b40498091071e07841a986970dc6097c5834265803e06dc0268b09043f116c280829c836f007c1a682db0aea2abc0c1c50106120e5421a40c7803e0bec0b9816f05ea14c406381831516169411f4183803e060c5578759036d06560238194836f007c56a80c7045a2bf40db860f15f506de06384d709be06dc062821f12a906de29882fb018e0bd41d7823e835f007c1b6836115f9060e0c18045018e14c400f82fb02e605bc17a823f15aa06dc1f683f715f61a441b381330e5a06bc02e41b7818e060c1168045003e2b540b9816f032a04cc396405b80b606be2fa828e8307007c04e8a6d0a6213940b984df02e2060c3398414832b007c2be8ad48307007c04e8a6d02e605c4339801f013a29b456a804502de2bec18383f703060014344831500aa015c4704183803e2b541fb83070a620bec06382f5047e05cc0b8818300860cc4240410986da2a2c074c1db00e9031e00f80c715f603a40848ad5008e0ed2084c01f0a62031c08480e915aa139426f84150b0a05bc02a805711e2238411781d515e5042600f80c715f60fdc56a40e9803e2a2c56a810915e608bc074407180e2055e0d785e681d3007c063853115aa139426f8415003e2a9457981db15ee179c00584fb14d9031e00f817302de031c4558a8a818f011c00f819515aa03a45578157018e0fb42be4195803e0b0c57f8ad5045e2bcc06283ae82af007c18481358eb22bf2074c01f05862bfc56a817302de05c403c813502ae08bc57986f10aa603a400a8191021209ec120819d038a2a2c09981950b5e1cb20cac133003e081414981b70c9a17c402d807d032a2bda0abc079026a031c1f6801f15aa05bc0ab8a8b1b4604cc305877704fd055e00f810915e6007c0b7817307c22bf4184801300f204d417781c50bcd04260b781730b49031e00f82c315fe2b5408480c6826b007c557817302de01142ba83e115150426298816f0de2154c12e80630522042409a8537019a14e4497413582de05c445385330931042617a84df0b12138a063c01f15aa05bc0638171114605b44a485b70b0a0b0c57f85310de2154c12e806313b20a444f189df095e0b14132843902ae18d42f081090032006c09a8894818f007c1618aff15aa14c40b784df02e208bc57986f10aa6097403182910b7616f406388b30a6a22d22dec91f0a6a24822ddc58914b916de00f85b705862bfc57e806308a20af22dbc01f02e605bc1f08a8b003e05c40b98ad50b0a16be04e85b68587007c56a853109ca05cc26f817107aa0fcc20782c30b0a16bc2dbc67314d916be03c830b003e05cc0b7809d15160f840098575052601bc6ce81c50b621694579458582e605bc0b8886b1092031c41c42c3803e2b541f98aaf0eb20c2c00f82c315f915d600f8aaf009a2bf22acc01f1582094457d411f85b6047a278c17302e2010c00f82fb05ea0bfc1768a6d15ee219c5458aaf0942068c04e885a8943007c17d82f505fe0bb45368867066a2bea1fdc2fb02e60bfc0b8887503690f5e28083bd8612013c15f42db8eb2007c14583bc852b0c2402481fb840a1c8a092c0151b85040e145822a806f0a2c6c640218616049200fcd8b0042007c0fd8103006e0a2c3388241018208a411686831bda07140c481e1111e29c201bc28b018208a401b833105f60bd42ac800d0487171c6f641fb806e0cc4185830703f6156400782db167507ee185801f05b629e2081c10302e205b406080f48207105c010801f006e0cc4060817302da05c40798241020629fc2ac8043001606740fd8aa8847336744d4410382da05c406080f30482007c01b83310472192c0c08a2f150615640058103155508e60b68171018203cc1208021003e00dc1988173033236bc6bf819d03c2010c4774221808e08120fdc1990207011c2ba4021803e00dc19880c102e605b40b88a7301e6156402180f50482002c006800f033a2cc420b8a95161e2c8c0238307040a1904380817d038a1a0c5178b34803f))))) (q (q (q (ReplayFast.packedGroup 6 0xbee64081a319110bd60d08b8885db0e2c19242e186120afa0e3c1c702bd0b6e31c86a085a30b3c01642c58966064a161c6c7029637d215cc4b3091e0ff409881570d9101e6099807880e303d407d844700e10a4625b84bd098d09ae27f89b684cb0864004425387ce187c1f54249880a066e12483e6803f007c0cd4249803e21920e8c01f03a100a600f8028848f007c2d94233803e12120b4c01f02d1020e00f80828463007c47c41f3803e07ca10ec01f1045086600f894a83fb007c1fa41f9803e121a0eec01f06f504de00f8136836f007c56441af803e26d209cc01f027106b600f8998831b007c5254187803e1e020b9c01f14a900b600f802c82e3007c230416f803e177a0b6c01f085d055e00f89ca8277007c7124135803e2722098c01f09d504ae00f8304824b0134002411f86ee0d8208cc01f065e23e41b24109803e0df418f8341067e0b9456284eb0926143428a82130799041636789b90d8d03a60348ace81bf077410b818c81b30c1c18a80a99b1e096a04bc0bb0b9e27a2042c457053901ee07a807184d6045a02dc01f0186003c1a18425065e016c19182df0e3a0efc1fe885680b70ca4190401f80e2007c17d817102e619cc17f81b50249007e0b8807102e619cc00f84e509ae0bec17f807b085206b404b80a9010a016a04bc4d7003e1394214817100e205cc33982fb05fe0bb412781ad012e02a61198a7b14e20684539409780b605b40b88896810b021406f80dd1bfd021602d816d02e2227406c893880f701ec062807109ae0bec17a84df010a08fc483840507d20cb44eb8472810b007c17d82ed049e154a03dc10509ca0bec038856f003e0bd4176803b049e16242a98da1047d01d6003831c80e3021403883850eb2025c03d830701522a8c565807502662ba2054c07b00e20d9c04b833d010a0e143ac83070152298c5338a1d00e902a6054833102e605c41fd8042815301c404b821d00f5029e30580ce812f02140548853010b047c26f84d708e6025c03183ed010a01c403d830706ce013c170408580e201ec26f84e9071a05cc0b785a5010a016c5718a77162a19845a7409789ae137c239808500f6016c2728171081a025c5aa8ae316920f6422c83f11161025e0388367009e0b0434e809716be140c481409780f60b04183807106ce0b44281835115e1021627484df00e20e340ab807b80f602140388047070a2a62042c04f167101ee042838f00f62ce40c38395158101ee042838f121a01ea042c07100b605b40b784e909be029c54c838d012e1d64560814b0109025e26f84e900e2029c1c687591582029c04b8a98814f029c0548b38814f01c41b3805b0612099434e83570a06262c5a181e105b600c4560407b80e20d9c0958ac101d211dc59c8187071e029c03d8108814f016c0538a9902562b0403880e9048e179c0058a7515be03fc0c3838f16720d9c0b6816f02e22244443811905821a741aa40e9814e03a2095c0a7153202a415e8b38814f016c26f84e900e201441c687591582052c0b6816f014e02160428770814f137c274807100a20e343ac80a715810426124835481d32a64054c38500e1029e025809780ea02160998ade80eb016c13f8627029604ac0fe807880e3047c0b9816f010a025c054807101d20c1c02d817302da2aac54e845b04a22a14160869d15ea0ae2038c071012e02a402d836308a20c1c0428251106d01c604b805b06c6114409d80c5060e02140b9816f00ea169403882510212071403d82ef045a08a40dc80a706e62b2a054c0470152021404b816d09ae137c239830700b605c409881b7026a06bc5af845703f106be28181ae836f021404b80a909ae137c2398131060e2d5410c81b71691086602d816d02e211640fcc56d12c6036c457413180b60c1c0b9817106da2d541478625036e2d2422c856d025e04c402a80db107506de1498609003e0bec17680c500c60fb45718da3045a093c11341af88b6104a0cac307000904d603183ed040502a63ac805b00a221a404b8307010a0d8c22882510269025e042805b02e605b40b78b43032a2a6404b80a90eb22b040a587970ee2015439840a9808e094a04bc0471686135c0b9816d09be11dc59c847308b6140c0548559000a0a3c34e862506b60d64097838f00b2025c0dc8860832b2d0c04284d702e605b40b784df00ea065423b8b3908e6116c0548559037202420cac05b02e605bc56f85a714ea03fc03a81c50b4a0d8c22881950ab2029c0f085c8832b016c0b681710ea21d640a58ac082eb10642b641358ab62ab2084c7591569031e0a585a90f4d021626b84df04f602a423981c305fe0bb43ac81ee80f3052c56e828e80b7007c042836700b608c45458007026a031457f830b01d62bec19283ed040a09fc0ca864d1b7608b45448b09051637b411281e1048235fc57b405b803e04240ba8aaf010a0d9c063832500262a2c0078a6d013a2b540d781c500f22bf418481350266016a063c1af003e04240ba8aaf018e2c1403c8afd09ae13a426f840515fe11bc22b80a903720ea40fc41af803e031c582807915fa02140b9816f06ce01d454586771612116c184813515aa070413d855a8213007c03c8afd010a0d9c0b9816f02122bea0bac01f00f22bf40ba81c505b62c242818af706120bec17a82ff05da075457988670342) (q (ReplayFast.packedGroup 6 0x3162118c109023e08c456243f5896212e41af418586a604c2065c80b019603243ed81850f150f262d481330f150dde2b28376855b04cc3ba40e381c60fd42af4267855a0c943488007047e018c13384c304550a7e1e4843b087a0c7c1be8323001e273c220843f09a21364184830b083a107c6518bb51ad6337407f8767053e13c4250846b1ad113c63b18141023a1d3a14fc43f08820c2c1e4843d08760c8c18f837d06121074651841f19ba003c5da80ff0ece35ac3a884f11ad209cc6b6829f0aa316a43b644f186120c2c235c5651acd0f2623583c906160c1c20e841f1ab210ec21f84d109b211c4278815d11760b540e144f186160c1c1398d570f4215946aa446b86160c1c20e841f0612352c66a8d5906ca186c1c78c4f058634921e4c30b060e107420f83091a9633541e4861b08d50f261858307083a107c1848d4b19aa0f241d1846b8296313a1e4c30b060e107420f8cd51ab210ec21f843d09a2136420b830b060e34940a483091a9611c40a58273189e355c3218a6f0132082c6aa83c90aca132c41084f70fd911862b28788833710846b5418787da08b406680cb0a9e15444e986b9110106065ff830903022fec28082550d6616145f14181861203140c0801503362f8c1f6818706e6140c2308c02830303141848bf108c2300c28185c704c217540c0846b07da097420b806d0482089c11683bb09e22dca235c6fd06e511862308c0108d617d42f384c88beb1014139446197fa031423084c903f2179c6004187845a08bc2a986f117e200540c345e797f211345ff822d06122fc4062850104c6096c2ea860707761afc5b983ed09e3003c0cd444d802a09920f9c1450ce607cc4b0440f89e2113420781a51a4d15c623285708ac30e041bc81308623091418886c689d7091441583118e261582054c30701520c42207c19f08990e761be84eb158a0c9470a839d081d03e621d80f88bbf0a1409545d981820dea2ebc0c503f1174e114822b04ce07aa2e8c30b0612352a2d3c541088604c20f5c1eb03da00b42d345cf80560b8a2e5c04b17a106660d081988b9307844e14199860e096c1318d9d0c4605fc0cc822d0482154a2e3c50304c5170e1cd85c2807708a4115803b04ce0b9c11f45c386f20d82140c281138604aa2bac3090ae917060d082450ef116f61f883d88b7709044d1817e891b1904326848c84df115c5094177828212540bb406980d21bfa134c26904de154a05cc3cb017116de0608cba80bb001c2fb860d00ba1bd406845b588b22a246f585588b67116415d40e18296012c07f80e085ef012c17b45af8a060afa092c125061d169e15081c08b3f011413f41fb8612013c0fd459393521754187458986120814181458588ae22f22bec007104d15de1b385768aeb013410243b78346263200dc593076e218c00d88a08ae3117c098454b8a961544222890e8ab712545124193860a0c5c0c9433d80920db419e43bb834a05fa0b3c16704e50b0e02582c2843f013c10f411987460462055c3bb0155156627f857e8a7f013c4814539880a1b6206fc01501bd0dfe009837e834f00340d3418f8922063a182c4430609130e24985b486a3130c30b41df939e0e2c0ef89b106a21442272c01509ca237229ac0070783026404983c10a6a21e2295c1ed03850f061e0887c8773082c5234337877213dc29588a9066d14de35c851487c30f441f0453587960c8226fc17107d50b2e63c81a318e9057e25b82cb02bd04ee1df818f02761e1217dca5b0ae10bd65b7813317090b5e0998bd885130bd426f82fa84e7256434185a10a9209cc14442a9842614ba083c42d020d0a2615481cf02560a242c781c305ae00b227dc491096204c2186c30b061912ce24884b31c1113c62268baf03422e7a231c4b308c60e6c0984169806e05a426444ef88ae0af211dc237047604aa161c1e7058513ae1be8e1b0aad035627f80d4885f10bc2cf86930b6113a61b38085809e0212272cdc306a2299213ac275021d137e0cf81a5192d11365ca8d05034633ca17acb8b05ea2e1a13cc44d04f215ba26bccfb174a06946a044af872a0ad2083c0c9020d0d3e46d834f11b1128624886f308d91266024829c890f08bc35f81a10dae1be2170c04905c10e7e1cf8485867e0cba240c445056e243c1134477896612dc04c446f8616096a230c40507d1047e1cd811e873b0b940db839d13ad10e62108435880204c21b9c3730d7d10be1f9822f0a7d104e023855a87830f041e7809280eb101418f8075064502361e2808c81c30a5c30980e087f717a430843f58c321c0a1f0c3cb0a210b1e062801e80f3011403c425789fe0952083c25701ba041a0c7c4b3077e04c20c3c2c70322063c134818687b3115c6e4804f061613ba1dac42707420cba0fac1f5088e16640f4437b85160b4611482d10455055e0038156817b09b42e1408d811a02f2168c26703860b440e0422381820934142822286ef288c27e43738c0e096a1adc42519c50d660e289a71a5d00a6263802900c50c5610587c485b30b6418a42d3850e1654169822a86af12cc1d44355809e011c5f2435388020f8c193831e803f007c3844351842e0f320c9c3a703250d2e25b815e863b21b4127431589860572182c497078e04c2150c2a1059204aa0abc9d7158a055c2ab4301878a075a17fc99704c1) (ReplayFast.packedGroup 6 0x274627861b09223564570828d068e00d42b084b508d2356c0658ca0851b1144183830b066213b43218095096e0784098834708922b9c0d189350c8a19243028de909fa15946ab82730a92356c2cb857e813b0c1c1be830b00d2301c1338381013a2eb41a385611ab20d9425a84691ab632840a083c8813b0c1c1be830b1a4a301c1338331013a35541db81a31c59099e034824780360cba118c37d092e01a400d832f08861032071c30b19ce318c5df8c1901c632b2108c61b096e0f02100c40507c5022e045803c83d31d943b6851b0ea9032e2d480ca80d30d74034801b098d075e2b2876681c7027421e40cb81961db2034c3a10ac2038c2b983a307420c2c183838f06fa313c69281e7070a301c57081d7175a0d1c6ac85a900d2139c3eb40698b522b842b9858b13fe01a43f787b709ee20920ebc003013a068c293419b8e8a1cec279874681c70df4071418d813a067c293411d90521f4428d882081c70d7400d84c701c5040662b81e71a59038e071810109b2135436f410186ba0c1c1d1830b189e356c69281e702020a2c2ca410186a21f843c787cb023a1dd2071c3a10ac103260d18d2e80ff047c2b8835e80d316a418583071a4a067462781e7131a1f5c324820903de25ec17382e905aa097c0c687a7071e01fc1b080690e95031e0078349016a00f205fc8f7093a124c29c40ab92a60fec51c40a58bda28e46514081860e1744009800f0875016602c88210fda13dc3da405980b21eac27987b280b313e427a87ea8083079c69240398c5a02fc43c82eb0e49006e14f80390156006c14f803906c2118c1b1401b853e00e4040803900360a7c183830b015602946ac830b00360c1c6ab8d5b00b20102055c38106f213ec12340a587ea0d841b1839b08e2271c4ad408188421584035c36106c60e6c2b840418082006c1838d5e8083006c183830b1aaa010400d8307084a335a020c04100362b82020c0d7007225f400d829f060e10842b08a6f13f635840638c508073105c00d8307061217442128cd31aa200e40208d4f060e0c246a6856501c609146914041860e006c2e88421084a010413982dd12010106183801b0ba200e41848d51084a0a7c6a9804112fa1542020c59903d2044a01cc01b060e0c242e88d5100720104201827312fa354c2d48063193e202c24a80c90f15010600d83070612353418383090036353c07e801b060e0c24020403981fa006c18383090072353c6a680419a460cac00d8307061217446a8842519a6105c28f84cb1a0206740d18bab001a010202cc29f12fa16a42b28567105100e614f830700361744210813107560cac1848d51084a334c20b803905ba327c07f81011202354c4be85a9103e1fbc19c868b0d1a1a9c31780590fee11f41b7405987560c2418383bf079620143a58d23094a0e64040831080730c1c00d85d1061235442128cd304e6354c0628c9f12fa03fc2d48bab11fe032a00dc29f06120c2c20b823100360e241c5838709f604c425184b9097612f40cd8421084e303c66e80591ad201ac1a185ad1ace24945da85651002206441487a10072201c291847b0fa2117443c86bd0e8e1974052807f073101ae18583091a5e09146b385650a3e132c0718d0d033a068c07e801500822ed202cc30906160a7c00d8387071204c42108231084e33740cd84bb09f6105c3c28d6d065634bc1228d670b521fbc3f284eb121e13e441440398b5220a200dc231053e0a64196801b063e0cfc01c8425084204c402c85a311ed016623c86c5063e0c24183830b124a01646538ca9194a159440087f5100e1d9c1d6843306de0b6c1fc4059863e2494362832500260cc4348830900b202ac0358309034a35bc66f822f01fe1d7c3b387570a66099c3b440ab86122eec5dc8bb70aca201c3b380c90f1212540314059861201645cb8bbb177202ac5db405986120164035cd111a1e32f4689856501fe1d9a02cc30900b201ac6708cdf01570ddc4d4406b861203fc51c875b0ea617ac0eb863b0e5205f44d4805718250166184835b1aea179451c403980360c7c1988691053208c4184830b176a359c6518d0d034a00e46b489a90c76187427e85651ad500e6118830b06120a645da801b063e359c3488d0d034a0c940098c0f067e09cc6b68039096211b424a8d6b12fa16a43fb87b70f16075c02a874a807308c41858309003609cc6b68299176a0c7c6b386911a1a06945a58b47065a0c1c6b5897d0b521fdc40287b7103e202c1d6803908fa12943b6836f0866180a00dc01b06560c8200dc3ed065a0a64118829f0612001c009831b002a06c41468425084210041ee8405157e04c42b3806b003602ac167805903c2080410887330e7613e43a3421187c2084405b80991176070a167c3070e5a1dcc3a7877d07a210dc19b878680b30c2410082cf00b204cc64942cf82663212100c133194901660d089a700b21eb2055cbe517e630445fc8c15090e304a00dc29f0ace10840988425157e06c404d83d30a5a18b44fd82cf01360c24055801b00aa1fcc08e879680372dd45ea8bf903ce006a035c06b0a6d02ae3b9877d0f121dc43ba820100fa02aa167c1ef059e0b246c6428d83620c241858c0f1a1a359c69781a10f5a1eac24087b509e61ecc14687330876015c4638094887b03fc394443b86120c2c6078bb5013a))) (q (ReplayFast.packedGroup 6 0xc1b184510bb2056c66a85f90296021c13d87970bfa03b40d48627180e1cc402a812c80f7007400d830b060e01ac1b08363071e0e6c1d084630b4e1114223807b119e271c03f8c4f1a4a2b846ac8059058604dc07c8cd480ff01ac00e829906fe022c074808d00e20164071407b80d600741b0854107360e8402085a70f820d8c23184450fa201fc0d7807b15c101fe020830b00f630640a082ad195901ee02084f309f21f3c08587a880d7007453789d1003a0d8c03d80db00fe0074035808307fe130c0e040db80fe00741b1806b03860ffc261407b80820374185801d00fe1f4c03d839b07420cb43e387c3091216e426384230ae21e3c2d3842b088a111c0b284ab09ce1f043e8875501b61f5a06ec01d06c2007404189ff0a2501fe00e836100fe0e6c2b8841d04b9036e2aa80db0766106a058c3c313ad020e0dc80ca80fb101436d816d063d01de009807680c336c4562813b0a21010602081e1003a020c0308109023e01ec1b181c3074206dc26140618106018400e8041053201f406e81e106120c2c6b38d2f176a068c3d9851d0a36070c3d787b7059a161c51b408380fa0074286406180fa0074286801b098e0074020801b0532014c03e8101067e051c19284010262017c08880610db600d40f0830902e20ae404184b70242130c0de815d023a07a417382f1063a1fec058809c828f1b6c003831b09be0f8c288850d02770ac40904101803a010400d86db03c201f4045850d07d6130c0e140fb861234c46528d0f176e337c0cf828c81bb010400e829901b900d6029803481d30a640b981b081bb06c402080c9803a139203ec07d048e27e410989bc80fb17241e6404181920074183830b14de037403e85a9020227440208c4e80fb00740648a6f00f9037662a81e71a5501f606481e1138600741b0898b02aa070c1b1815f03c60a8c18387f70f4e1d2c03e8bd300aa2a6c3c540c980360c1c18481e11a46079c6268309060e0c2c6a584c704ba05a4247847708e502e60618dd68117001c190407f803a0d8a03dc01d06c1018636d892480bf030c03884b705bd014e1fe8341063d00d608f807f0ae20e840c2402580f603ea00ec0dd00360c2401a830b003a018462c8053004a003c1a18323065e2a046978d6b03ce017c6bf86c704823374060821c80bf00d4184830b00c2006c012805306860cbc06e801d075212fc2688d2f18b2079c1ab838f001e0c8c1f68d6b1502359c32286490c0e25ec12f8d6d0276163429d8d68804b014c1c58309006a0c2c0308bb51ace014c00e80b90876017c01282170a12022c0d8405f806a0c24185806101910096074819d00c200d4184830b06622ed400e843b004a17b4326800306ce303c02f81c5098a34ba074c01d0172018401a843b0e8a0c241858d6700a61cec0cd84f70e6606c413b80150b8a06d415b820f03210326064873281bb0e1c02940618036018204ecce319be1594670406180c20efc01a809c80c30cbc03080528163037406d8790814b0d5c16f405380a60efc00d8035060e0c241858d4b013b0074034c357098d014e01a8309060e0c2c6a580c5060e00d4184801b065e014c1858d4b053e0f9c1c688ff1c09014e00d8068803b006c00e80a5074e02741848307006a014c00e8d231aa2353412e80a506120c1c01a8053074e00741df83ed092e0e3409883ff088a111c64f8d4f036615942438bab0ece340407f898f0186334a029c01b003a014c030c31704b9014e052801b003a053c1fe818f098d007605283bf006a0c24183830b0ba20e9c1338d671ad6007402981310162171436680611a1a06c4294867b00b2274c3a940b1860e1744184830b036e111422381d71ad10186184830b1ace0c1c2e885c50d9a34340d8867b138e1eca029c307006a0e242e8401d806a0c1c2e88389006a0c2418583070ba202941df82671ace34bc07e8061176a068c1d38ca3026200740db88b90b8a303c0a081b102661dca00ec0fd00a600d4184830b04ce0c1c2e8801b1ad200740a6844f01ee09b42b5401d806a0c2418583070ba202941df82671ace35ac2b28d2f01fa01845da81a319460fb422284870fda1ed4686801d0e8e0c0407480b101171c2c33c4061806a0c2418583070ba202941df8267074e328c6b58d670d9a06cc24b81b7181e04c40a08d69026611142304053806a0c2c1848267060e174405283bf003635ac6b383a719ba014c00786cd092e06dc0988d69088e11142b2808b10221d9c06d87a080a70c2401a830b060e1744697838b006a0c241858d67176a068c6518cdd01fe35ac12286e90c9a17b401185f7060e17441b38003181e0e24029806104ea071435c814705e627f213ac74f04ea1dca029c3070ba20c24185805312f211346864267806a029418385d106820e240fe40a5806a0c24183830b04ce17446b3824706620d0c5da8d2f034635ac1678cdd1056029432642cf84ce00d418385d1048e0c646c5429f8922125c1f2428d81fe1d4a133c035018a006c12e832f0b5a23fc0c942318b521f5a0aec5230a3a2092087c111021e1344174815c819703141684069878e0cba01ac06900360cbc0348365003600d4232809d860a097201ac069125a099c1e38231060e0c2c1be80691a4a0274627861b09223564570828d05c601a41be8307061634941188267078e) (q (ReplayFast.packedGroup 6 0xcc404d8091012a022c08784b3113d07ee0d18155009e038c326882b1a31008e07f802282ab084c1bd81fb02aa23240628d671bda013c0f080e30c9a1b1c6bd41fb82aa084c1bd88ad03f6097a13fc975084218b2138c345065d0556138804f02a909de20c882b0c8e19ba13ac457009e001c28082bb0d860a72138c8c906f6084c0608cdf1bda078407c8d7084d701242c4423f88ae08fc14e4267810a1b0c1ec4163977623fc60a403d807a058a131c457009e0ad2130c3d907da09541924105883219bc34f86ad071e184c6c0810484bf030447340058092001212dc0e309190016002869d06da23ac416820284b30fc415d4257809a011460240f9804203e212ac50109d101c616f842508ce0f9c01b807115b20ba41a5419b833620aa128c2df084a119c0868590848f11440b640e5882e03920d9c1a10365090e120820e80e70c540394231853208c4366423f86ce0a62118c3ed0aed088e12081028443013c02588ca82df0d1c0b740af808e012c5e7403d815e00f20aac0010c9a0a2c3418ded038a07846bf824102aa089210ec3b9037d07fe02581fe821b107c0868036810709ec04141a7834e372210bc4d1006d05561168154838f10640e3421385161a0c6f68213040e29bc0f7840b05ce1dbc121822484270a2c3418ded0a1616fa107c04b00f905461fb8150840b011c0eb41ff83362632072c24501c907a602581d681070684041822a83c709ec05041d781c61c8a0e3c2450d8e192c6dd866a81ef105c07b876f0496021c18e81c1005a070a07bc22b01ee04a41388086811b021c04686f0837b0f6c6dd811083730284085827b1b3a246a0dac455057902ce059862c8367079c02940838482020a0d4c03d007d069e6dd8120833b363c085419b81c619320cac0890d62042a001c0030b8d06460018372831f000c17b40e1800603820c6c0030b3d06260018544824b000c09241858006104a0c0c00304ad05ee00182fe82e7000c1354079800601e20b8c003044105b6001825082cb000c1cb415f80062342072c00301c90576001872682b7000c17e415580060bba0a8c00310dd053e00182aa8297000c15340a1800602820a3c00315850506001829a8277000c14b413780060a4a09ac003051d0486001827e823b000c131411180060982085c00304b50406001825881f7000c12a4089800607fa002c003000900c6001803080eb101403a8151063e12c404440f98c9a1b1a079c00304c617540cf85bb01a903a6001855c81c7000c10240df86da1264416867e81bb091404140db8342020a06ac19f010503260798a4f01ed02f611482270a9609ec2cb8580816f106412289531bc620aa046c1eb0385021e09c82850501020e001887a81030a2c0b3407f834e04aa034c8f707d209cc034407d800612b2035c5ab11d901a6249847280cb000c2d7403d888e110c01e405997fa2fe40c08c00807f00fc01e40558a06115424c405380061a3a020c41d03f900de0e380f4804b1e1425f8900803b000c15f401b809e0652001c06b018a00dc0e28309060e0154001806b008200742768d231aa235340128d7f0c8a1924303897b00a614942d48d5300360f9c1f686770a2a14ec6a74053806e071400e85290a2100de184830700aa000c6918041004a01ac01b87bf0f7206e46c6403780d605a4183800300aa0c246a9806b0036131c12e80c5008200946bf864912f613b412988ed096a0cbc05e8d511a9a16a43eb8525026e0192012c309060e0154001806b004a10946a8824519a500961208309060e0154001806b1aa2091466980b904ba00dc263829111d9000e00d8025090a0074272801d00d601fc02a82990006014c08886db0ace01a407d8059018a097418d800880cb019428c880109ea1eba032c0650f6d01a600e806b0db614bc17582f305f2037c127823f0aa50096035801d004a136c1a9849300d20aa428a4069803a01ac00d8053004a1004192831f09b6051a012c01b003a01ac03e805303fa0154001856700d20074035805300aa01fc14c8111067e0f0c46e805901f5000e00e805500d601fc14c805300820c240018425004a1b6c2b38081071e1304041813103fa04d41e188dd00b21bbc5db8c5b1a6230440c68d0e810701ac212840104b902060618425065e0b7c19f84b7086a0f9a012c4250186009203fc0c9003a0a640d8406b80aa007418385d100d60a6427281b080d701ac18380550ba20c241858041003a02045da84e51a1a359c0d287a900fe144410381db087602dc399407f861201541858081176a007418385d11ace139468681a500d61374399807f1a5d020618380550ba2007414c407f810210ec02a8041003a0c241858073038a074c4d38d0c80d7015418385d100360e7c4e3805506120c2c020801d1ace299428883591a19015600e8a6f00a9019627a882880ab019402a806b003a0d841b183a108e21504084407b97462efc0d08b9880cb0c2c183806b1a4a01ac183830b189e01546ad801d06c20e841b18451071e01040328cd50f2a00246ac807b04be0354370827b1b3a070410381ef04460714183830b031208b40bd8d0280cb0c2c183806b00ca09146ac4065803a0d841c780410006052c032407b860e0c2c6ad80411ab2139c1184055803a0d8403d8109060e01ac185801d189e0e841cd838f0082) (ReplayFast.packedGroup 6 0xdec20b81731a16340465d82c1048a1c0c5174173882e02cc062837b0007000c6698cdb1276116c2d481650d8205ea001c24503ba013c160819b000605be0d08d60816700e40594161898e09740a7c28f11d902ce062837b1a46095469640ab848a02aa020c037083a108402080b30261049601b841d04fd040e122816481eb011c0cd40e7809e066a029c1a300a5039606f8c0081ab140436a40c38a0213fc69b40bf89fe34b2052c5a91a6d01d601b80e7007202fc03a800706520cac37282011c2a11cc25b838b0a6902862d4877a807300dc1d1861b06c2119431683cb0ae210741978347125a00e2035c45b02f500ee1b6821e806f00ec2118035018a00dc035842505be03d412e80ef08be040a035c06b007600dc06180cb005209ec2ad8451014a035427f8451014200740238bdc81ab30a40c28bde818700dc035803b018a032c01486eb04f6156c22880a502da030c228816d04be05b4025813503fe189409782f503460b2c0c28bec818731fc0c28bee814b074c10e85a480fb051c08e4071808e0072036c32f08ca05ba035c03b006e08640fc403b806e03141d7803b006e04940358071185501ae092803b006e05a462f8c251882316c62680c5048a05845c0800d11fe0b1c5ea806b18ba079420b806c807700ec2268036807705a401d8037024a35e427f8011182a011400e403b82d201f401d8037127601c607780a4807701f4092803700e2031408e810b0c46181c01d8241044e1c2411680a519c2337c4b88c76807736bc01d40ad801a0b1a03ec03702d200ec0e5823d01ca01aa038c037007604940e5823d014a0354669406d8e0601b201dc12500fa00dc01d80ad01860944038403b824a012c01b8d230b4209cc1f6829f040500de01b8035024a00ec1588c61006e317c61a8c5b1882068427f811d0c4620ac61580c300b603cc5c0403b806e00d40a781250076344a070cb970107068c0ff403b8106053c01b81251a1e00ec68a82bd03b232f40d1805b172d00ee092814f006e0a7410a80e1051600ea070c0c501ce241c6428b97082e03820a7c037006a020c092814f02aa35e46b881a103b1053e09280370106055402f8155029e337c49d81b2829f031405f803b04f6039412384c6817f101448380bf083a108419582a70261020e01b8035024a05a403ec2b91a6d00d61be8034806f053c01b8c3b006e053c0b4807d18aa31c427f819918d501f601b814f189100de03e814f006e084c0418c3c806f01f4041814f02d205cc06280cb006e0a146178c6d048a083c2e0417380fa053c0b48c4b0107032c0418028829f01f40f8814f02e600dc6614173819600a413d8246829f01f41198243018a079c0b9814f04820e3c115808306c9090e0f8807d0466084c06a8037198908ce0f8807d0bae0ae467f41f180fa07c40658029006e09ec2288233009605b4156423382da333a0f8c16900fa032c014803704f61144050802908a2032c13d81f102da07a4677420f8e0a08b40e28227037e093c17c81ee83e305b466840b992fa07c4273403780fa031401b8008810709ec22880a080fb01f4041812519ea30d421182430171020e03e82df08a20314092820f18be0ac46208c6118b6028427f8082841f01f421180b90482109412e83ed018a0494107816904a60cbc19883130d0217746c081811b5e34da107cd2302aa05cc6a941dd82ca354a03ec12500fa30d46898cbd19ea0356122820e80fb049403e8c5f009634d40af8d7080fb0314092807d189a30ac1588c4118c2091427f80d5119a2e0447f822080fb04940b482b90096339403e8d36806f001c01b41d983ce13fc02940378466119422f8007084a00dc0ec857103ba005c1cd8270857b09140b942b989fe0ade0ad811c856331040aa8c34842b32f40aa8cc8828b136c2ce847300c500ee062803a80d7131c035825c817702ec17c82150e2a0512132c00d04c9040e0ec8414815b03142648103051608d4056824e814b0314212825d0b22167422180a5065d06760ce8312824b05a409282ab07790ab60af8cec85570d34155407d848a01f20e4c1c901f50aae2818546854f0e1c18f405f884a097416f88ed00b6017a002c0c500090a7e1b38a50853b030c02d8070821b1344086405f884a017a05fc405017d01861be8060853708bc29e41d1899e074214bc3cf0b9d0a4e1fe843883eb03140fa428f89620b12146c37d0a290a06281853e82ab05e40aa427787e610ba12fc0a1199d0956027825483a3124c0e880628283097c0b28cef178e0504659425f99da32c40a08bc484ab038c0c041fb8206090403e410f86f6022e0aa808b0426343433a8d131bde03e201ec0070079022e0458155021e095407581fb0b6d095608780eb02aa095422b804f02ea342212ac10f011607ee12a8298821f0554446804f01c619340aa87211a31022e0aa808b021e30845c385750c9a0eda087c08b02aa043c5cc84ef16f5043e0aa81fb111a03ac2db8155021d07ee0d1815503f602dc2778c3a8117022c1448155190e055437b82771919022e0458155173203045c68457009e05d45cd408b82aa022c12f888d01d616da12fc1a302aa097c07580b71a11097e68188d30bd6013c09d408b82aa022c087c2751119022e0fd80ff01ae068c0d88457009e038c09b864d0bd224d451c802303c2)))) (q (q (ReplayFast.packedGroup 6 0x9e0068cf500f20004006828b005a32e467a804f08ae045a006c21300030004036807d001a03541318395021d003603e806d009e045406a800d000208fc06a804f04c60f642b68135026e04ec042838f07260e441ca842d082e18942f48d8109062adc6108ab316f630e4197860103461ba449a83310bc228e41b88027020e04b203ec06d022a035400680011a2a30d407a807d172e0d0c0078d13015632f4254832317e60fb44a0818c80fb07fc0d18d0e80db01b4000807d09fe323c61e8d0b07e2012c1d8407d80da000400e804b187a3084619845904b101b6000811f00da0d0c00781af0012362c04b81a9029901b60ab800d000236a4057801d00da13fc4a8808318790036006800100f313bc618403989a61384214839e801b00040068cff1862037c0ad8452805713fc2d9400d800233fc27f800d056e30d2006c00119fe003422c81af18622fc465c80791901003606081af08b20b446408bf104f60612000c02b01aa045400083bd01e9000601c802b022a049c06a807d015a027402780e50462099c15a8001026a15b4009838f0c9a189420b832f052e025404981e10292065c006812c813b02b40608da91ba606c4428802d04f60a142a6809d0b5226ac14481b1135624ac006c133001900b606081c3038208ac11481ed049600b2056c0ad198a041469040ad809e030407b856c80fb00ac68a807d197a344c055c24508320484550407d818236a4056807c807300ac08a80d5015633d467f80e704f600e2055c02b022a33fc67a804f0156045c65c40ab81ae0304055827b0ba6070a015c0f30746036408c861b0be60cbc04f84b70c86026401581e1001203ac2db80f91a1100e667980df08aa292407686af00722fc2073ccfd01be039a055cc81197233f40608da9128602ac5f8411782ea33f2017c44b005e045a090c8c1145d039e0738a8882330e8c6798cf708ea3202087cc35186616f4610410390a204cc46d40f5990a096468040f38746186c53785f3013e0cbc0c9828f1b960c6410840e78d5e37a44a140e598e6173464640df99020fc467940d986861b3408f811881730ba405c40c783b603b4512807681770f1417140b985f2092c05240b583b60e144c583b9144d01ce009838b139e076c039898a81670b9c17981ef054502b60238bf2815737e46e240a58476089a04ecc8d030a2fda032c06501d90236023812080eb0e140ed851480db13fc68f406988620362032c38513c2076c031c4c30a29017e13d84510309016e0238133019600a409a827b08a2253202ccd9d08dd01060268182807f003c1a18407007e0f2c05d40398d3223aa01bc3f106e900d608781551a2d001622b804f095d000e01b8003084a097400283a314de00d40c9832e800b00e4001842504ba131c0b480048073000c212805b00c900d60018425006e0e8c30d806d14dd001602f814e8007031400180351b5200141bd8a0100ea00541eb80391a2635e45dd8d3509fe03ca01cc0390186035427f80b480730074023805917e603cc5ba400d97ea068c5b84005806e000c366834308020ff40fa81fd018e0a4c197400380c6003401c8005000601a41eb804080d30f5c6a84063801a00e40028003018a01a44c7806280d303141bd8cfd0186326c6958d430bb63512006ca01007203141bd8005000623fc006808d00d20f5c6898d751952054460a408d99fa030c69a80e51a5501065dd8d7119c635d409f8ca8800b00e40028065140203bc00b804109b602ca031cd2b1a8634d45d3833d1801001601c8003018a00dc00c88ff015a0194210806300d200140b18d13040a35c2002c04f0a02038c00286410c9a30742458bf680d334246058d51052a357a031c0c506f634ac69a8c9b1802030c6a4804f06da116c14081f70d2a0fb42f880631b0e11cc0e285a312e5000e001803900ca107421080c506f603bc0a2813103a21c7452840038072000c032c037140203141bd84c704ba123c1298473065e0a444d0828e800700e400180c506f6105c052806900ca0234062837b007203541de4065807203141bd8065013a040c49d80f3171d02766b98bbd19ca068419a80ab195501960278065018a027449d80f3172102760278245033606840a04069807203141bd80a5082e000c03480d5077a023668a8103197901a6062803711fe105c01c837b00d202d408181650296090404e808d046e089a05acd7319ca305c0d080f480d3013c0328037018a23fc210803906f602d463f8cef17de068446f836d026633c40bb808d065a09a4034862d11ae100c0dd40b5809e066c0d08501000a307a052c039018a0dec0528cf504aa33fa052c039000602d4062837b01ce06c405c80df1a6202945d081a51339039e193812481bf00e4062837b0006030c2b440b5807203141bd88ff016a33d467f803b17e102d60628037082e00e41bd80b51a6e34c40b2814b048215941138d33046e023205ac0c506f600e406188ff009e02d422d821f01f6040408580df056a0dac1b485dd1bd22ff45f18a93152e0e4c19980a10ab20a6c2fd827d07bd02d6062803706f623fc210841d193a300c46f8d47065a18b405a81310167074420188f6800702cc062837b02e6058420780c5082e000c68080e7197505ce01b8a01018a0dec0b984c704ba094c476832f052226820b9c0b3018a) (q (ReplayFast.packedGroup 6 0x2df400a800103620eec0d28035030d01e60028003188609cc1f68457057501b6002810a80d3000c62183d90006310c1f98c22809b001407d40378006310c61183f1000a000c0348c42803b00140744019825621cc052400d98d2001400e801903be003200cc00500320b845ed40198032317200ecc47032a000200cc01918de02746234019801a15cc030400d800a314c0018c6501f61774359800d0006311c04e8c6f18a6319401b8c26801b31742bc8c2680170074002c50100da0034026800b003201e44b7837b051605a43418ded10a2055c0e7808f14b60b640f7800505f501e603680e100da01d40068947017e037c0238003013d01b6036800d018501b6036804d001a33240058c9301fe133410c8bf9094e0234099822d014d01b6026800d1992002c64980ff19ea13345fc808d0266182c06780d1045e0392006c50109fe01b404b8155001a32aa036c06d09fe01e404b800b031e123203cc09702aa00346144077859202c2036c097009a002c00c899f0746186c2e1887d13ee070c0e081e1038a024a006c099000201b4006800302aa002c24685dd0d6601dc2bc84ff009a03bc66d4077809a13fc675406d82aa000c006800b033e12342f68a39066201dc35985dd00f2006403a808500da15e404a4077958a0b941be84710a820c7a006c5010006055400684ff0016067c0aa804d19ca02dc6bc405b87da09cc069404d809a02ec03b404d8a02013404c80bb0002055427f8cab1aa635cc0aa800b066a24f43228137126a11fc02d404d8176176406180bb009a17641c5805b013201e406a404d809a0c9400980070d2202ec1bd80c301e6035202dc04f008e016a026c0bb009a01de2ec80c2809b0264026809907da02ec001800d01aa0f6403b840900f202ec02380c700b501de03b807881e7140402d804700f101de04c8077008e013c05d8c17181e0d545f98c1308b209da06bc1c31386177a05dcd8b0bb201d4005801901c2026400b409f827a21fa049c6dd001501e612d800a80c7034c0d3405b89fe305a005c099001500fe03181c0801703cc02d84ff0126012c00180010016057c6be400b80b613fc03c807501e6002c01f80010176024c025805b09fe00040f480f300f204f46594093800613fc03c800b01e62e0c633807502a62f7c62b8047027a30a202dc079001603cc03a80d709fe2ea40a98d2d012634fc02d8946812713fc09e8c9c80b703cc03a805b01bd01e628080f30186002c03c800109fe012c0eb8d72801703cc005809300060032049c00b09fe04140798093001223fc0018058812703cc0018bc08017002c1ea810501e601d400480598746186c04f85f3065e12dc14b80928017041407980c301aa03cc28084ff00b2374c6a980091956002c60b810705d20be407c80a502a235da07cc4ff0a02092c6bc80f91275041e04381c303d608a2082c0c501820414083800701e613fc000810f1a7e0e7403a8d5b18360e0c3918d7c821f13fc00380f301d6043c08a80f902a6336a08ac39d017d043e0a98d6481f3091420c80f900421484282410781e6003406180eb0a0213fc0778d52820b04140798058820b0214079c0f301ef0264109408f8b1e16542d0850b0a0e11a40698411011e03dc28b891d12d2046c50740f7924625ac08d8a1081eb186c35b859481e70264026850119ea0a2c26681690d06324c5fc81671a5e071469985b1045e0fcc30a404d82aa000201fc0f3007e025c07780f5009a06cc6b940f5807e013c63040f381de007201fc06101de025c0d7803f01d202140ae8b8281df140407980ef01c232aa079c501012e068400f81531ae503be07785010006025c0798d73177a35b46bc80b703ae33940608da9121103ce079832913ad03ce28080e1012e35cc4e7890903ad03be1a1800f0a0203bc2ab8d7881df0d0c00785010aae273c60b80471b16066c672401f8342067c5e34015802a086400f40e78bc60d8a072c3ed04e634ca05ac9af065d01d6032899f016a168c03a40e1823e018417281b70211037e27f8c0281af011c2e540bb82aa358404a81d6815f0f5464f80330246353a04ec155012f0264000403f823e0a64366834301b2025c01f40998c7e026203fc09d018202bc141807e815f0a1c1268670813303bc0ea81bf03820a140578099031602c610481ee813308d404c8a04815f05ac0ea81bf02b206b2056c1e50239027611a8a40813308341504097876a06da048c0990176024204ac04b008e2f4a036c04b00d9022e11381ab0451021600180f28073000c01c408389fe06e203ec5630a9d018608f89c700c101a603482ba80ef004c1c580ed03b60c9403b851509360a94271402d9b6202c40164079855613fc630406d808e2f5a02cc4ff0a022ef201ac01305d900b614682a91b61009e02c83ba801b140427f8d6c800b134c1d2887c8003000c0008cf7006a000468d800504aa3432002c0011a3613fc00282b7186d001653783a301e60d9c2f980d9065e340c19880a8800301f40008027005a01e4036800d009e115c0028c21186603ac1f888ff03ee2f3a03cc07900fb1404006407980da08c4006c001001a009c01682b11a1e012c04581fa80db00040068027005a01b4027813b000a360461c8b7b0116088c374406d85620384687402d851600b41bd81c30116078468e81c71981) (ReplayFast.packedGroup 6 0x3614280030132086c12780090082005c2a780690819001600880f7000602cc01d81c5039e00fc06b82e9001a00142d1850b01cd00360368d9d0b620184006403f839e00fc0f7407d809605b40c281d717d900ee03e803b002202640008155196632c40148de908b2250c02ec27b00b901f6001803b1959017e04c800100a70074008403b81360042013c459004d005603f82e905f20bc4029823700fa001413d826d0b2e153c1f6805e8023005400840198076021a002c005003101fe002810680fb0014052406b800a374a034c0050219019600280c880c70014034405d800a0b4201fc005039900f60028226805b00141144015802a000c03a802d17f5008601f8362802b0084026803d00290086010800506f6038202dc00511fd007e0aa801e80a700144c84045800a36a2004c00500110106002854304f215bc4f38217011500f61d1861b14de11441b38035006e0cc46dd80b48043000c6928021000a0dec22c8d2c802b028c00a4025800a0dea010c0051a560dec0498d2c80230f5c012400f847201b2003c9c100d900160038157001e0304008808102aa00140758cd919b616a422c803c800f001407580810022055400780c10042115c0038cd919b616a401ec06d00ca367413d81c1122e335a003c007004209840024021810200440aa800f018200140758ce319ca334c22c8cdf0342020c02281e107da014c3668b8e800b0314040801102aa003c060807100c230b40028085028e013c66e4005801e03140608081002205540308c2d19d633a40c085dd0b52008466e821f000a0d9c13d829919aa0db407688828043020406080c5001e00440aa80d914de0e8c66a83670be623ca008c00f0182031449380eb198e001c008826112210046060800f018a249c0758cc7035e00b45f4400f8132000400880750042003c062800b011a011c60c4021802201d4062800f192a086467b801117f6055c692802102a20d9c69d836100fa145428681cf13f10086062800f17f600440ab8d2502e2011c101805b00d5004610c8021004a013c00780c519ee32540608d3d0022349469c806306860a64366836707da010400a803d17f604cc02e804c80c719ec0718641030205f43528d3e80430314007800107ae35ac6b3824500fd003e04e86831bda081c145802101d6003c0ab8d2b01ea1144031400f8042003c04e80eb04ea025204ec02101d6027c04e8d2c813f0084075845907ae00940ab80631a55008604c800102aa0284010809f000e02341308d7280430264000809f014e06bc04680210016011c60e40a7811a027c0038261015635c2050c157013f027c0758099000202ac0468d5e813f026400080eb02aa3594010c02100990276003826102ae009204dc08d012d0256695837b08ae03040318cc68127078c168408f812a002a040c219000101f61b3836d004a16842d180e68077030405c401180e2175401d8d3f0d0607142d88081002100ee0148de9004a00ec03e857b17f501ae0c08d3e800b0014035408d800a0652044c005015d014e002805280ff001406d407d800a028203cc005037901be00280dc80d3001405e4067800a11ba032c00502f5018e002830c80c300140ae405f800a24c2028c0050245011600282ba806f00140884029800a0402013c0050b0500460018d3b004e009422b8011009e018a008c01117fe00a40608da88053000c69d8027004a115c0278ccd02ea3512008c0031932001401380251a76115c014801100a2013c0998d4502ea333406084d703620ad424c838f06f62144093834e805300140138025000608c469d4011889a00445ff8027004a34a41b680031a5234ec069826e804f009c01b837b0052351a01bcd3b01d6055c694402980ca2ffc02380271a7615cc22c806100c5009e0328bff0052032c02f8c98804b003c0334023800a02b2007c037004a348c64981791a62009c1178d330046003c5fc8ba1036206940c3813300da182406880ff1992244402280b9020d009e0028d31004a348c0348d33001e009c5d04069800a34c464983f300f1009601b8069004a2e82034c0050112187408e85d51a620cd403481a503920eec27e8d3307da08b403e4037806e33d2011c0051b5234c44888c930026003c5d081df023a33d42f785d5034a0eec3548023045a071404d849f00de15f4159854b0449003e03f88ff000a2fe4007807f049234bc1a182990d9a125c1f68407055e105c19781fd008901fe00280030d9a34bc69a83ed0676244203cc1911a6901a629880051a660fbc0344071800a0472012cd35004a324a033c0031a5d00de01b8d30808b0054022800a804b00140018d2f1a6203ec35985dd021601c469183f1126e0abc189885508a2019c20b833119920cbc03f802519ea0a6c6994071800634bc366807107da21544884071800a34bc07d860d0d660a64366838b07da2fe415d88551b4604cc2288067199208b406882d3025208a407e824b03e501a60e48d30806f000c697803704ca2e8201bc037089a348a01bc005066a1a6c0ce4035800a02a200acc23006a31040018c43002a16f461f4015802a003401a8069188100d60168bd1035e00dc61f402d800a01c200ac02d002a3102016c0031886042401683ed0b2e168462485b5189500560018c4300f2312c6118c45061e0dd42ea83ed0d9a))) (q (q (ReplayFast.packedGroup 4 0x15402b885e805f00440178455003a014400a8bc2805f00940298bc680370044012801d00e200dc5db8bbd177617540a181a10b5226a40bf801b177100ae0358073000a08840054023800a000c004801300d6004401d80990002009409381b10046013c0158bc116ee01ec22d81028057096c00840238006359c1028c0e80430a14295400d80be003200dc22d00c5003604b800500360084006826b0b7a01c42ea862300b600442458be6801b016c012800b008e0d540068c168043016c1eb80030046303a00dc003004201c4002801b17690086002804d0d66009401d893708b2115c5de40178b522f22006c3f10055001604c8001000a01d407b800300b20022002c0b301ee00140df81c1050a07bc106800d0042280c287400d81ee038403a8099001a005c004400d802201d407b80e1000a07040df828503de0be4106850f0b46003401e822d0a22082c03b827b007600240178035068e010c07e8031009a01b43068d9d019e05fc0d082d68063000c00880f7000a06fc0e0828503de083428785a3007601d413d807705f2082c28880e1001a0024017803509a211c41b2838f03c2012c01881d701c60604677403586ce03dc070856102260e8402183650662114401a807d002100d602680350c5237145e9402f80ca01a401783b50ac1) (ReplayFast.packedGroup 3 0x240088025001a35840d0830f00a6001c3158bb3045a016c0168c0d04f600cc6e2400f80060034004802506061acc01983da8017017c004800d001e31345d5805b04ae002a007c05f00120094006800f00b6023a007cb7f036a2eca004c023001201ac022802b073e00e420b8013007a08b40078099000a00940008017009e242200bc011003e0622009c0f1049602440f581390059003e22c80788013008c0158009002601ac04c803b000a0b8c0008011013206c400d802f0342003c0298011034200945e680070b2601bc1168bcb17220064016400f80220094010854d08aa019c007801d002a36745bc801702fa)) (q (ReplayFast.packedGroup 2 0x222000c009002200940068099000200ec007822f00a2001c22a816e801f00ec0068009002202640008025001e105c0098d5d1ac60134038805306ea068422a86290baa2ec4003805b019a30240248915025d004e01d80990002004c1ba83ed005237a40268d950b360e3c19789130b2e017401340138006) (ReplayFast.packedGroup 1 0xc0048001013200346818053175a001402d8d4b04d6301a000c00500160004001800d001200946a98033002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24366 : (runProg 6 (evenMask 217) (s24366,get4 s24366 0) p24366).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4225 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4485 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 44] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h13 h50 h51 h55 h57 h67 h69 h74 h77 h85 h89 h99 h115 h117 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u116 := (R u115 (R u113 (R u99 Z2604 99) 113) 115)
  have u123 := (R u115 (R u113 (R u99 Z2615 99) 113) 115)
  have u83 := (R u115 (R u113 (R u99 Z2617 99) 113) 115)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s24366 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z4639,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u32 Z1218 32),Z5704,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2167,(R (R Z6969 u83 83) u123 123),Z2167,Z2167⟩,Z3394⟩,⟨⟨Z310,Z4905,Z310,Z310⟩,⟨(R u89 (R u85 Z1497 85) 89),(R Z6024 u123 123),(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R u48 Z2352 48),(R (R Z7202 u74 74) u83 83),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3633⟩,⟨⟨Z569,Z5138,Z569,Z569⟩,⟨(R u96 Z1656 96),(R Z6270 u116 116),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u55 (R u49 Z2693 49) 55),Z7523,(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩,Z3856⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5342,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u118 Z1958 118),Z6740,(R u118 Z1958 118),(R u118 Z1958 118)⟩,(R Z3127 u57 57),Z4165⟩⟩,⟨⟨⟨Z161,Z4711,Z161,Z161⟩,⟨(R u89 Z1292 89),Z5752,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R u99 Z2226 99),(R Z7039 u74 74),(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3439⟩,⟨⟨Z359,Z4969,Z359,Z359⟩,⟨(R u96 Z1546 96),Z6076,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2390 112),(R Z7250 u74 74),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3674⟩,⟨⟨(R u13 Z628 13),Z5176,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨(R (R Z1761 u97 97) u114 114),Z6400,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨(R u55 Z2802 55),(R Z7566 u123 123),(R u55 Z2802 55),(R u55 Z2802 55)⟩,Z3879⟩,⟨⟨Z993,Z5394,Z993,Z993⟩,⟨(R u99 Z2014 99),(R Z6810 u83 83),(R u99 Z2014 99),(R u99 Z2014 99)⟩,(R u118 Z3189 118),Z4243⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4755,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1360,Z5852,Z1360,Z1360⟩,⟨(R u112 Z2275 112),(R Z7099 u83 83),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3495⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z5064,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u32 Z1580 32),Z6130,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2436 112),(R Z7314 u116 116),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3758⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z5224,(R (R Z719 u74 74) u77 77),(R (R Z719 u74 74) u77 77)⟩,⟨(R u99 Z1846 99),(R Z6564 u123 123),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2984,(R (R Z7620 u83 83) u116 116),Z2984,Z2984⟩,Z4029⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5548,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R u112 Z2061 112),Z6868,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R u112 (R u96 Z3306 96) 112),Z4383⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4808,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u32 Z1430 32),Z5951,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2327,Z7151,Z2327,Z2327⟩,Z3540⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5095,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1636 32),(R Z6196 u74 74),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2481 112),Z7374,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3818⟩,⟨⟨Z775,Z5272,Z775,Z775⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z6652,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7758 u116 116),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,Z4101⟩,⟨⟨Z1148,Z5636,Z1148,Z1148⟩,⟨Z2116,(R Z6903 u74 74),Z2116,Z2116⟩,Z3333,Z4501⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z4665,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨(R u96 Z1232 96),Z5720,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2179,Z6998,Z2179,Z2179⟩,Z3412⟩,⟨⟨Z334,Z4920,Z334,Z334⟩,⟨(R u85 Z1507 85),(R Z6036 u74 74),(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2362 48),(R (R Z7209 u74 74) u116 116),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3641⟩,⟨⟨Z590,Z5144,Z590,Z590⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6290,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u118 Z2776 118),(R Z7529 u123 123),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3861⟩,⟨⟨Z926,Z5358,Z926,Z926⟩,⟨(R u118 Z1967 118),(R (R Z6751 u74 74) u83 83),(R u118 Z1967 118),(R u118 Z1967 118)⟩,Z3141,Z4179⟩⟩,⟨⟨⟨Z179,Z4727,Z179,Z179⟩,⟨(R (R u89 (R Z1305 u81 81) 89) u121 121),Z5776,(R (R u89 (R Z1305 u81 81) 89) u121 121),(R (R u89 (R Z1305 u81 81) 89) u121 121)⟩,⟨(R Z2238 u123 123),(R Z7052 u74 74),(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3447⟩,⟨⟨Z377,Z5001,Z377,Z377⟩,⟨(R u96 Z1556 96),(R Z6094 u123 123),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2405 48),(R (R Z7270 u74 74) u123 123),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3684⟩,⟨⟨(R u13 Z638 13),Z5185,(R u13 Z638 13),(R u13 Z638 13)⟩,⟨(R u115 (R u99 Z1797 99) 115),(R Z6422 u83 83),(R u115 (R u99 Z1797 99) 115),(R u115 (R u99 Z1797 99) 115)⟩,⟨Z2840,(R Z7594 u83 83),Z2840,Z2840⟩,Z3975⟩,⟨⟨Z1027,Z5409,Z1027,Z1027⟩,⟨(R Z2027 u119 119),(R Z6817 u83 83),(R Z2027 u119 119),(R Z2027 u119 119)⟩,(R u55 Z3222 55),Z4259⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4761,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1382 u25 25),Z5859,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨(R u112 Z2285 112),(R (R Z7105 u83 83) u123 123),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3501⟩,⟨⟨Z472,Z5069,Z472,Z472⟩,⟨(R u96 Z1600 96),Z6144,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2461 48),(R Z7324 u83 83),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3762⟩,⟨⟨Z724,Z5240,Z724,Z724⟩,⟨Z1857,Z6602,Z1857,Z1857⟩,⟨(R (R Z2993 u114 114) u121 121),(R (R Z7632 u83 83) u123 123),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,Z4045⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z5563,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R u112 Z2070 112),(R Z6881 u123 123),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3318,Z4401⟩⟩,⟨⟨⟨Z289,Z4828,Z289,Z289⟩,⟨(R u96 Z1444 96),(R Z5962 u74 74),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2335,(R Z7160 u116 116),Z2335,Z2335⟩,Z3574⟩,⟨⟨Z541,Z5105,Z541,Z541⟩,⟨(R u96 Z1644 96),(R (R Z6210 u74 74) u116 116),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2485 112),(R Z7381 u123 123),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3823⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5294,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1925,(R Z6704 u123 123),Z1925,Z1925⟩,⟨Z3078,Z7800,Z3078,Z3078⟩,Z4115⟩,⟨⟨(R Z1169 u21 21),Z5649,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R (R Z2134 u97 97) u121 121),(R Z6919 u83 83),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,Z3351,Z4569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4683,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z1241 96),Z5737,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2186 u74 74),(R Z7010 u116 116),(R Z2186 u74 74),(R Z2186 u74 74)⟩,Z3422⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4932,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1522 32),Z6048,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2376 112),(R (R Z7217 u74 74) u83 83),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3656⟩,⟨⟨(R Z613 u74 74),Z5150,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R (R Z1735 u2 2) u50 50),(R Z6351 u83 83),(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),Z7543,(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩,Z3867⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5363,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨(R u55 Z1980 55),Z6778,(R u55 Z1980 55),(R u55 Z1980 55)⟩,(R Z3155 u117 117),Z4207⟩⟩,⟨⟨⟨Z183,Z4734,Z183,Z183⟩,⟨(R Z1328 u25 25),Z5787,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R u48 Z2254 48),(R Z7082 u83 83),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3460⟩,⟨⟨Z382,Z5037,Z382,Z382⟩,⟨(R u96 Z1560 96),Z6108,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2428 112),(R (R (R Z7281 u74 74) u116 116) u123 123),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3703⟩,⟨⟨(R u13 (R Z644 u9 9) 13),Z5191,(R u13 (R Z644 u9 9) 13),(R u13 (R Z644 u9 9) 13)⟩,⟨Z1818,(R (R Z6442 u83 83) u123 123),Z1818,Z1818⟩,⟨Z2946,(R (R Z7606 u83 83) u116 116),Z2946,Z2946⟩,Z3983⟩,⟨⟨(R (R Z1038 u83 83) u116 116),Z5417,(R (R Z1038 u83 83) u116 116),(R (R Z1038 u83 83) u116 116)⟩,⟨(R u48 Z2039 48),Z6845,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z3260 u123 123),Z4293⟩⟩,⟨⟨⟨Z247,Z4773,Z247,Z247⟩,⟨Z1413,Z5866,Z1413,Z1413⟩,⟨Z2295,(R Z7131 u116 116),Z2295,Z2295⟩,Z3508⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z5075,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u96 Z1604 96),Z6166,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2473 112),(R Z7331 u83 83),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3767⟩,⟨⟨(R u13 Z738 13),Z5259,(R u13 Z738 13),(R u13 Z738 13)⟩,⟨Z1879,(R Z6608 u116 116),Z1879,Z1879⟩,⟨(R (R Z2997 u114 114) u121 121),(R Z7746 u123 123),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,Z4055⟩,⟨⟨(R u85 Z1126 85),Z5576,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u112 Z2076 112),(R Z6888 u83 83),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3322,Z4411⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4861,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u96 Z1451 96),Z5974,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2344 u77 77),(R Z7172 u123 123),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3614⟩,⟨⟨Z557,Z5120,Z557,Z557⟩,⟨(R u96 Z1648 96),(R Z6230 u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z7396,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57)⟩,Z3830⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5305,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1946,Z6717,Z1946,Z1946⟩,⟨(R (R Z3103 u116 116) u123 123),(R (R Z7806 u116 116) u123 123),(R (R Z3103 u116 116) u123 123),(R (R Z3103 u116 116) u123 123)⟩,Z4123⟩,⟨⟨Z1201,Z5669,Z1201,Z1201⟩,⟨Z2145,(R Z6946 u83 83),Z2145,Z2145⟩,Z3372,Z4601⟩⟩⟩,⟨⟨⟨⟨Z141,Z4699,Z141,Z141⟩,⟨(R u96 Z1247 96),Z5745,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2205,(R Z7016 u116 116),Z2205,Z2205⟩,Z3430⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4941,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1532 32),Z6062,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2386 112),(R (R Z7224 u74 74) u83 83),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3665⟩,⟨⟨(R u13 Z620 13),Z5171,(R u13 Z620 13),(R u13 Z620 13)⟩,⟨Z1751,(R Z6378 u116 116),Z1751,Z1751⟩,⟨(R u55 Z2795 55),(R Z7550 u123 123),(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z3871⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5375,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R Z1999 u35 35),Z6799,(R Z1999 u35 35),(R Z1999 u35 35)⟩,(R Z3180 u54 54),Z4221⟩⟩,⟨⟨⟨Z187,Z4744,Z187,Z187⟩,⟨(R u89 Z1338 89),Z5827,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u48 Z2261 48),(R Z7089 u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3488⟩,⟨⟨Z401,Z5056,Z401,Z401⟩,⟨(R u32 Z1576 32),Z6116,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2432 112),(R Z7307 u83 83),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3710⟩,⟨⟨(R u13 Z679 13),Z5202,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨(R Z1840 u35 35),Z6538,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨Z2965,(R (R Z7612 u83 83) u116 116),Z2965,Z2965⟩,Z4007⟩,⟨⟨(R u85 Z1070 85),Z5529,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u48 Z2047 48),Z6860,(R u48 Z2047 48),(R u48 Z2047 48)⟩,(R u48 (R u32 Z3280 32) 48),Z4323⟩⟩,⟨⟨⟨Z267,Z4785,Z267,Z267⟩,⟨(R u32 Z1420 32),Z5871,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u13 Z2314 13),Z7145,(R u13 Z2314 13),(R u13 Z2314 13)⟩,Z3531⟩,⟨⟨Z518,Z5080,Z518,Z518⟩,⟨(R u96 Z1608 96),(R Z6180 u74 74),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2477 112),(R Z7360 u123 123),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3774⟩,⟨⟨(R Z771 u77 77),Z5264,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1896,(R Z6632 u116 116),Z1896,Z1896⟩,⟨Z3009,(R Z7752 u123 123),Z3009,Z3009⟩,Z4083⟩,⟨⟨(R u118 (R u85 Z1130 85) 118),Z5597,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z6895 u116 116),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,Z3326,Z4449⟩⟩,⟨⟨⟨Z300,Z4900,Z300,Z300⟩,⟨(R u96 Z1458 96),Z6002,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2348,(R (R Z7182 u74 74) u116 116),Z2348,Z2348⟩,Z3618⟩,⟨⟨(R Z563 u67 67),Z5127,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1652 96),(R Z6244 u83 83),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2648,(R (R Z7495 u83 83) u116 116),Z2648,Z2648⟩,Z3849⟩,⟨⟨Z883,Z5332,Z883,Z883⟩,⟨(R u118 Z1953 118),Z6728,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z3115,(R Z7817 u123 123),Z3115,Z3115⟩,Z4147⟩,⟨⟨(R u32 Z1210 32),Z5697,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2158,(R Z6963 u83 83),Z2158,Z2158⟩,Z3384,Z4621⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4645,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u32 Z1219 32),Z5706,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2168,(R Z6970 u83 83),Z2168,Z2168⟩,Z3395⟩,⟨⟨Z320,Z4910,Z320,Z320⟩,⟨(R u89 Z1499 89),Z6026,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2359 48),(R Z7205 u74 74),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3635⟩,⟨⟨Z579,Z5139,Z579,Z579⟩,⟨(R u96 Z1657 96),(R Z6272 u116 116),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u49 Z2698 49),Z7524,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3857⟩,⟨⟨Z920,Z5345,Z920,Z920⟩,⟨Z1959,Z6747,Z1959,Z1959⟩,(R Z3130 u57 57),Z4169⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4717,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u89 (R Z1301 u81 81) 89),Z5764,(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,⟨Z2228,(R (R Z7040 u74 74) u83 83),Z2228,Z2228⟩,Z3443⟩,⟨⟨Z365,Z4984,Z365,Z365⟩,⟨(R u96 Z1547 96),(R Z6078 u116 116),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2401,(R Z7265 u74 74),Z2401,Z2401⟩,Z3675⟩,⟨⟨(R u13 Z632 13),Z5177,(R u13 Z632 13),(R u13 Z632 13)⟩,⟨(R (R Z1762 u97 97) u114 114),(R Z6410 u83 83),(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R u55 Z2807 55),(R Z7589 u83 83),(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z3880⟩,⟨⟨Z999,Z5396,Z999,Z999⟩,⟨(R u99 Z2016 99),(R Z6811 u83 83),(R u99 Z2016 99),(R u99 Z2016 99)⟩,(R u118 Z3201 118),Z4245⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4757,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1377,Z5854,Z1377,Z1377⟩,⟨(R u112 Z2279 112),(R Z7100 u83 83),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3496⟩,⟨⟨(R u65 Z447 65),Z5065,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1581 32),Z6132,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2437 112),(R Z7318 u123 123),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3759⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5230,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R u99 Z1848 99),Z6566,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2985,(R (R (R Z7621 u83 83) u116 116) u123 123),Z2985,Z2985⟩,Z4031⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5560,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R u112 Z2064 112),(R Z6871 u116 116),(R u112 Z2064 112),(R u112 Z2064 112)⟩,(R u112 (R u96 Z3309 96) 112),Z4387⟩⟩,⟨⟨⟨Z285,Z4816,Z285,Z285⟩,⟨(R u32 Z1431 32),Z5954,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2329,(R Z7152 u116 116),Z2329,Z2329⟩,Z3542⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5097,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1638 32),(R Z6202 u74 74),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2482 112),(R Z7375 u123 123),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3820⟩,⟨⟨Z777,Z5280,Z777,Z777⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),(R Z6664 u116 116),(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨Z3052,Z7767,Z3052,Z3052⟩,Z4103⟩,⟨⟨(R u55 Z1155 55),Z5637,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R (R Z2130 u97 97) u121 121),(R (R Z6904 u74 74) u83 83),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3335,Z4509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4671,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z1235 96),Z5727,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2183,(R Z6999 u123 123),Z2183,Z2183⟩,Z3417⟩,⟨⟨Z335,Z4921,Z335,Z335⟩,⟨(R u89 (R u85 Z1510 85) 89),Z6038,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨(R u48 Z2363 48),(R Z7212 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3652⟩,⟨⟨Z591,Z5145,Z591,Z591⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6292,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u118 Z2780 118),Z7530,(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3862⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5359,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u118 Z1969 118),(R (R Z6758 u74 74) u116 116),(R u118 Z1969 118),(R u118 Z1969 118)⟩,Z3147,Z4187⟩⟩,⟨⟨⟨Z180,Z4729,Z180,Z180⟩,⟨(R (R u89 (R Z1306 u81 81) 89) u121 121),Z5780,(R (R u89 (R Z1306 u81 81) 89) u121 121),(R (R u89 (R Z1306 u81 81) 89) u121 121)⟩,⟨Z2242,Z7060,Z2242,Z2242⟩,Z3449⟩,⟨⟨Z378,Z5002,Z378,Z378⟩,⟨(R u96 Z1557 96),Z6098,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2408 48),(R Z7271 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3697⟩,⟨⟨(R u13 (R Z639 u9 9) 13),Z5186,(R u13 (R Z639 u9 9) 13),(R u13 (R Z639 u9 9) 13)⟩,⟨(R u115 (R u99 Z1799 99) 115),(R Z6424 u83 83),(R u115 (R u99 Z1799 99) 115),(R u115 (R u99 Z1799 99) 115)⟩,⟨(R Z2866 u54 54),(R (R Z7595 u83 83) u123 123),(R Z2866 u54 54),(R Z2866 u54 54)⟩,Z3977⟩,⟨⟨Z1029,Z5411,Z1029,Z1029⟩,⟨Z2030,Z6840,Z2030,Z2030⟩,Z3234,Z4275⟩⟩,⟨⟨⟨(R u13 (R u1 Z205 1) 13),Z4763,(R u13 (R u1 Z205 1) 13),(R u13 (R u1 Z205 1) 13)⟩,⟨(R u89 Z1389 89),Z5862,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨(R u112 Z2286 112),(R Z7106 u83 83),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3503⟩,⟨⟨Z475,Z5070,Z475,Z475⟩,⟨(R u96 Z1601 96),(R Z6146 u116 116),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2462 48),(R Z7325 u83 83),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3763⟩,⟨⟨(R u13 Z735 13),Z5242,(R u13 Z735 13),(R u13 Z735 13)⟩,⟨(R Z1870 u116 116),Z6603,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R Z2994 u114 114) u121 121),Z7741,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,Z4047⟩,⟨⟨(R Z1121 u54 54),Z5565,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u112 Z2071 112),Z6882,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3319,Z4403⟩⟩,⟨⟨⟨Z290,Z4831,Z290,Z290⟩,⟨(R u96 Z1445 96),(R Z5964 u74 74),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2338,(R (R Z7161 u116 116) u123 123),Z2338,Z2338⟩,Z3575⟩,⟨⟨Z542,Z5110,Z542,Z542⟩,⟨(R u96 Z1645 96),(R (R Z6212 u74 74) u116 116),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2487 112),Z7382,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3827⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5297,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1929,Z6708,Z1929,Z1929⟩,⟨(R (R Z3099 u116 116) u123 123),(R Z7801 u123 123),(R (R Z3099 u116 116) u123 123),(R (R Z3099 u116 116) u123 123)⟩,Z4117⟩,⟨⟨(R u85 Z1177 85),Z5652,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R Z2135 u97 97) u121 121),Z6925,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3352,Z4575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4689,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z1242 96),Z5742,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2187 u74 74),Z7013,(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3424⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4938,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1523 32),(R Z6049 u83 83),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2377 112),(R (R Z7219 u74 74) u83 83),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3660⟩,⟨⟨(R Z614 u74 74),Z5152,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R (R Z1736 u2 2) u50 50),Z6362,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R Z7544 u123 123),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,Z3868⟩,⟨⟨Z941,Z5368,Z941,Z941⟩,⟨(R u55 Z1991 55),(R Z6793 u83 83),(R u55 Z1991 55),(R u55 Z1991 55)⟩,(R (R Z3156 u117 117) u121 121),Z4209⟩⟩,⟨⟨⟨Z184,Z4737,Z184,Z184⟩,⟨(R Z1329 u25 25),Z5788,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u48 Z2255 48),Z7085,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3462⟩,⟨⟨Z383,Z5039,Z383,Z383⟩,⟨(R u96 Z1561 96),Z6113,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2429 112),(R (R Z7282 u74 74) u116 116),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3704⟩,⟨⟨(R u13 Z676 13),Z5192,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨Z1832,(R (R Z6444 u83 83) u123 123),Z1832,Z1832⟩,⟨Z2958,(R Z7609 u83 83),Z2958,Z2958⟩,Z3987⟩,⟨⟨(R (R Z1039 u83 83) u116 116),Z5459,(R (R Z1039 u83 83) u116 116),(R (R Z1039 u83 83) u116 116)⟩,⟨(R u48 Z2041 48),Z6847,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R (R Z3262 u119 119) u123 123),Z4299⟩⟩,⟨⟨⟨Z261,Z4774,Z261,Z261⟩,⟨(R u32 Z1414 32),Z5867,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u13 Z2308 13),Z7134,(R u13 Z2308 13),(R u13 Z2308 13)⟩,Z3510⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z5077,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u96 Z1605 96),Z6168,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2474 112),Z7354,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3769⟩,⟨⟨(R u13 Z739 13),Z5260,(R u13 Z739 13),(R u13 Z739 13)⟩,⟨Z1892,(R Z6624 u123 123),Z1892,Z1892⟩,⟨(R Z2998 u114 114),Z7747,(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4059⟩,⟨⟨(R u85 Z1127 85),Z5581,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z2079,Z6891,Z2079,Z2079⟩,Z3323,Z4415⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4862,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u96 Z1452 96),(R Z5978 u83 83),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2345 u77 77),(R Z7174 u74 74),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3615⟩,⟨⟨(R Z559 u67 67),Z5122,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1649 96),Z6238,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2645,(R Z7491 u83 83),Z2645,Z2645⟩,Z3831⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5306,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1948 u54 54),(R Z6718 u83 83),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z3105,(R Z7807 u116 116),Z3105,Z3105⟩,Z4127⟩,⟨⟨(R u32 Z1203 32),Z5671,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2146,Z6951,Z2146,Z2146⟩,Z3373,Z4603⟩⟩⟩,⟨⟨⟨⟨Z158,Z4701,Z158,Z158⟩,⟨(R u89 Z1281 89),Z5746,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2212,Z7021,Z2212,Z2212⟩,Z3433⟩,⟨⟨Z353,Z4942,Z353,Z353⟩,⟨(R u32 Z1533 32),Z6064,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2387 112),(R (R (R Z7225 u74 74) u83 83) u123 123),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3668⟩,⟨⟨(R u13 Z621 13),Z5173,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨Z1753,(R Z6380 u116 116),Z1753,Z1753⟩,⟨(R u55 Z2796 55),Z7551,(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z3874⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5376,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R u99 Z2004 99),(R Z6804 u123 123),(R u99 Z2004 99),(R u99 Z2004 99)⟩,Z3181,Z4225⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4746,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u89 Z1340 89),Z5832,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u112 Z2269 112),(R Z7093 u123 123),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3489⟩,⟨⟨Z403,Z5058,Z403,Z403⟩,⟨(R u32 Z1577 32),(R Z6118 u83 83),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2433 112),Z7310,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3719⟩,⟨⟨(R u13 Z680 13),Z5203,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨(R Z1843 u35 35),Z6542,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7615 u83 83),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z4011⟩,⟨⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5537,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u48 Z2048 48),(R Z6861 u123 123),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R u48 (R u32 Z3283 32) 48),Z4341⟩⟩,⟨⟨⟨(R Z268 u2 2),Z4789,(R Z268 u2 2),(R Z268 u2 2)⟩,⟨(R u32 Z1424 32),Z5872,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u13 Z2315 13),(R Z7146 u116 116),(R u13 Z2315 13),(R u13 Z2315 13)⟩,Z3533⟩,⟨⟨Z519,Z5083,Z519,Z519⟩,⟨(R u32 Z1629 32),(R (R Z6182 u74 74) u83 83),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2478 112),Z7361,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3793⟩,⟨⟨(R Z772 u77 77),Z5265,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1897,Z6644,Z1897,Z1897⟩,⟨Z3018,Z7753,Z3018,Z3018⟩,Z4087⟩,⟨⟨(R u118 (R u85 Z1131 85) 118),Z5603,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R (R Z2109 u9 9) u57 57),Z6898,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,Z3327,Z4467⟩⟩,⟨⟨⟨Z303,Z4902,Z303,Z303⟩,⟨Z1466,(R Z6006 u116 116),Z1466,Z1466⟩,⟨(R u48 Z2349 48),(R Z7185 u74 74),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3619⟩,⟨⟨(R Z564 u67 67),Z5128,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1653 96),Z6254,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7498 u83 83),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3852⟩,⟨⟨(R Z904 u2 2),Z5336,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨Z1954,Z6734,Z1954,Z1954⟩,⟨Z3120,(R (R Z7821 u116 116) u123 123),Z3120,Z3120⟩,Z4149⟩,⟨⟨(R u32 Z1212 32),Z5698,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2162,(R Z6964 u83 83),Z2162,Z2162⟩,Z3385,Z4627⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z4647,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨(R u32 Z1221 32),Z5707,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2170,Z6993,Z2170,Z2170⟩,Z3397⟩,⟨⟨(R Z323 u3 3),Z4911,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u89 (R u85 Z1503 85) 89),Z6030,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R u48 Z2360 48),(R Z7207 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3637⟩,⟨⟨Z580,Z5141,Z580,Z580⟩,⟨(R u96 Z1658 96),Z6282,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u118 Z2774 118),(R Z7525 u116 116),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3859⟩,⟨⟨Z921,Z5353,Z921,Z921⟩,⟨(R u118 Z1960 118),(R Z6748 u74 74),(R u118 Z1960 118),(R u118 Z1960 118)⟩,(R Z3131 u57 57),Z4171⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4719,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5767,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u99 Z2230 99),(R Z7045 u74 74),(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3445⟩,⟨⟨Z366,Z4988,Z366,Z366⟩,⟨(R u96 Z1548 96),(R Z6080 u116 116),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2403 48),(R (R Z7266 u74 74) u116 116),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3677⟩,⟨⟨(R u13 Z633 13),Z5183,(R u13 Z633 13),(R u13 Z633 13)⟩,⟨(R (R Z1763 u97 97) u114 114),(R Z6418 u83 83),(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R u55 (R Z2809 u51 51) 55),(R Z7590 u83 83),(R u55 (R Z2809 u51 51) 55),(R u55 (R Z2809 u51 51) 55)⟩,Z3881⟩,⟨⟨Z1005,Z5404,Z1005,Z1005⟩,⟨Z2018,(R Z6815 u83 83),Z2018,Z2018⟩,Z3207,Z4249⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4758,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1380,Z5856,Z1380,Z1380⟩,⟨(R u112 Z2280 112),(R (R Z7101 u83 83) u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3498⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z5067,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u32 Z1582 32),Z6138,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2456 48),Z7319,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3760⟩,⟨⟨(R Z721 u77 77),Z5231,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u99 Z1851 99),Z6568,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2988,(R (R Z7630 u83 83) u123 123),Z2988,Z2988⟩,Z4035⟩,⟨⟨Z1095,Z5561,Z1095,Z1095⟩,⟨(R u112 Z2065 112),(R (R Z6872 u116 116) u123 123),(R u112 Z2065 112),(R u112 Z2065 112)⟩,(R u112 (R u96 Z3310 96) 112),Z4389⟩⟩,⟨⟨⟨Z286,Z4821,Z286,Z286⟩,⟨(R u32 Z1432 32),Z5956,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2332,Z7155,Z2332,Z2332⟩,Z3564⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5100,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1642 32),(R Z6206 u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2483 112),Z7376,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3821⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5287,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R Z6668 u116 116) u123 123),(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨Z3054,(R Z7768 u123 123),Z3054,Z3054⟩,Z4107⟩,⟨⟨(R u55 Z1166 55),Z5644,(R u55 Z1166 55),(R u55 Z1166 55)⟩,⟨(R Z2131 u97 97),(R Z6909 u74 74),(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3337,Z4511⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4673,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u96 Z1236 96),Z5733,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2184 u74 74),Z7000,(R Z2184 u74 74),(R Z2184 u74 74)⟩,Z3418⟩,⟨⟨Z336,Z4926,Z336,Z336⟩,⟨(R u32 Z1520 32),Z6040,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2364 48),(R (R Z7213 u74 74) u123 123),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3653⟩,⟨⟨Z600,Z5146,Z600,Z600⟩,⟨Z1712,(R Z6349 u83 83),Z1712,Z1712⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),Z7539,(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩,Z3863⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5360,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1972,Z6765,Z1972,Z1972⟩,(R (R Z3152 u117 117) u121 121),Z4197⟩⟩,⟨⟨⟨Z181,Z4731,Z181,Z181⟩,⟨Z1307,Z5782,Z1307,Z1307⟩,⟨(R u48 Z2243 48),Z7061,(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3455⟩,⟨⟨Z379,Z5007,Z379,Z379⟩,⟨(R u96 Z1558 96),(R Z6102 u74 74),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2410 48),(R (R Z7272 u74 74) u116 116),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3699⟩,⟨⟨(R u13 (R Z640 u9 9) 13),Z5189,(R u13 (R Z640 u9 9) 13),(R u13 (R Z640 u9 9) 13)⟩,⟨(R u115 (R u99 Z1808 99) 115),(R (R Z6426 u83 83) u116 116),(R u115 (R u99 Z1808 99) 115),(R u115 (R u99 Z1808 99) 115)⟩,⟨(R u118 Z2882 118),(R Z7596 u83 83),(R u118 Z2882 118),(R u118 Z2882 118)⟩,Z3979⟩,⟨⟨(R Z1036 u83 83),Z5414,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R u48 Z2032 48),Z6841,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R (R Z3258 u119 119) u123 123),Z4279⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4767,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u89 Z1398 89),Z5863,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u112 Z2287 112),Z7129,(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3505⟩,⟨⟨Z478,Z5071,Z478,Z478⟩,⟨(R u96 Z1602 96),(R Z6148 u116 116),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2471 48),(R Z7329 u83 83),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3764⟩,⟨⟨(R u13 Z736 13),Z5247,(R u13 Z736 13),(R u13 Z736 13)⟩,⟨Z1871,Z6604,Z1871,Z1871⟩,⟨(R Z2995 u121 121),(R Z7742 u116 116),(R Z2995 u121 121),(R Z2995 u121 121)⟩,Z4049⟩,⟨⟨(R u85 Z1122 85),Z5573,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u112 Z2073 112),(R Z6883 u123 123),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3320,Z4405⟩⟩,⟨⟨⟨Z293,Z4848,Z293,Z293⟩,⟨(R u96 Z1446 96),Z5966,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2342,(R Z7162 u116 116),Z2342,Z2342⟩,Z3577⟩,⟨⟨Z545,Z5114,Z545,Z545⟩,⟨(R u96 Z1646 96),(R Z6224 u74 74),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u49 Z2500 49),(R (R Z7386 u116 116) u123 123),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3828⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5303,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1931,(R Z6712 u123 123),Z1931,Z1931⟩,⟨(R (R Z3100 u116 116) u123 123),Z7802,(R (R Z3100 u116 116) u123 123),(R (R Z3100 u116 116) u123 123)⟩,Z4119⟩,⟨⟨(R u85 Z1188 85),Z5658,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2136,(R Z6926 u116 116),Z2136,Z2136⟩,Z3357,Z4579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4693,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z1244 96),Z5743,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2188 u74 74),(R Z7014 u123 123),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3427⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4939,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1530 32),(R Z6050 u83 83),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2378 112),(R (R Z7220 u74 74) u83 83),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3661⟩,⟨⟨Z616,Z5160,Z616,Z616⟩,⟨(R (R Z1737 u2 2) u50 50),Z6370,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),Z7545,(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩,Z3869⟩,⟨⟨(R Z958 u51 51),Z5372,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨(R u55 Z1993 55),Z6796,(R u55 Z1993 55),(R u55 Z1993 55)⟩,(R (R Z3157 u117 117) u121 121),Z4211⟩⟩,⟨⟨⟨Z185,Z4740,Z185,Z185⟩,⟨(R u89 Z1335 89),Z5816,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u48 Z2259 48),Z7087,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3463⟩,⟨⟨Z386,Z5040,Z386,Z386⟩,⟨(R u32 Z1573 32),Z6114,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2430 112),(R (R Z7290 u74 74) u123 123),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3706⟩,⟨⟨(R u13 Z677 13),Z5196,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨Z1834,(R Z6446 u83 83),Z1834,Z1834⟩,⟨Z2959,(R (R Z7610 u83 83) u123 123),Z2959,Z2959⟩,Z3993⟩,⟨⟨(R (R Z1040 u83 83) u116 116),Z5505,(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨(R u48 Z2044 48),Z6856,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3264,Z4303⟩⟩,⟨⟨⟨Z262,Z4778,Z262,Z262⟩,⟨(R u32 Z1418 32),Z5868,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2312,(R Z7135 u123 123),Z2312,Z2312⟩,Z3512⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5078,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u96 Z1606 96),(R Z6170 u74 74),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2475 112),Z7355,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3771⟩,⟨⟨(R u13 Z740 13),Z5261,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨Z1893,Z6626,Z1893,Z1893⟩,⟨Z3005,(R Z7748 u116 116),Z3005,Z3005⟩,Z4067⟩,⟨⟨(R u118 (R u85 Z1128 85) 118),Z5583,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨Z2083,Z6893,Z2083,Z2083⟩,Z3324,Z4417⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4863,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1456 96),Z5990,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2346 u77 77),(R (R Z7175 u74 74) u83 83),(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3616⟩,⟨⟨(R Z560 u67 67),Z5124,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1650 96),Z6240,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2646,(R Z7493 u83 83),Z2646,Z2646⟩,Z3842⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5309,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1950 u54 54),Z6723,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z3108,(R Z7815 u123 123),Z3108,Z3108⟩,Z4135⟩,⟨⟨(R u32 Z1206 32),Z5692,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2151,(R Z6953 u116 116),Z2151,Z2151⟩,Z3375,Z4611⟩⟩⟩,⟨⟨⟨⟨Z159,Z4705,Z159,Z159⟩,⟨(R u89 Z1283 89),Z5749,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨(R u99 Z2217 99),(R (R Z7025 u116 116) u123 123),(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3434⟩,⟨⟨Z354,Z4946,Z354,Z354⟩,⟨(R u32 Z1534 32),Z6070,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2388 112),(R (R Z7226 u74 74) u83 83),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3670⟩,⟨⟨(R u13 Z622 13),Z5174,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨Z1756,(R Z6396 u123 123),Z1756,Z1756⟩,⟨(R u55 Z2797 55),(R (R Z7555 u116 116) u123 123),(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z3875⟩,⟨⟨Z989,Z5381,Z989,Z989⟩,⟨Z2007,Z6805,Z2007,Z2007⟩,(R Z3182 u54 54),Z4233⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4751,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u89 Z1342 89),Z5836,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u112 Z2273 112),Z7094,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3491⟩,⟨⟨Z404,Z5062,Z404,Z404⟩,⟨(R u32 Z1578 32),(R Z6119 u83 83),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2434 112),Z7312,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3738⟩,⟨⟨Z697,Z5211,Z697,Z697⟩,⟨Z1844,(R Z6548 u116 116),Z1844,Z1844⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7616 u83 83) u123 123),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4017⟩,⟨⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5543,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u48 Z2050 48),Z6862,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u48 (R u32 Z3284 32) 48),Z4349⟩⟩,⟨⟨⟨(R Z269 u2 2),Z4794,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u32 Z1425 32),Z5875,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2316,Z7149,Z2316,Z2316⟩,Z3536⟩,⟨⟨Z522,Z5087,Z522,Z522⟩,⟨(R u32 Z1632 32),(R (R Z6184 u74 74) u83 83),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2479 112),Z7370,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3794⟩,⟨⟨(R Z773 u77 77),Z5266,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1899,(R Z6648 u123 123),Z1899,Z1899⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7756 u116 116),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,Z4093⟩,⟨⟨(R u118 Z1134 118),Z5610,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2110,(R Z6899 u123 123),Z2110,Z2110⟩,Z3328,Z4485⟩⟩,⟨⟨⟨Z308,Z4903,Z308,Z308⟩,⟨(R u13 Z1476 13),(R Z6008 u116 116),(R u13 Z1476 13),(R u13 Z1476 13)⟩,⟨(R u48 Z2350 48),(R (R Z7186 u74 74) u123 123),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3620⟩,⟨⟨Z565,Z5133,Z565,Z565⟩,⟨(R u96 Z1654 96),Z6262,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z7499 u83 83) u123 123),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3854⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5337,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u118 Z1956 118),(R Z6735 u83 83),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z3121,(R Z7822 u116 116),Z3121,Z3121⟩,Z4151⟩,⟨⟨(R u32 Z1215 32),Z5699,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2164,(R (R Z6965 u83 83) u116 116),Z2164,Z2164⟩,Z3386,Z4629⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4663,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u96 Z1229 96),Z5712,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2176,Z6994,Z2176,Z2176⟩,Z3399⟩,⟨⟨(R Z326 u3 3),Z4916,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u89 Z1505 89),(R Z6034 u74 74),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2361 48),(R Z7208 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3639⟩,⟨⟨Z588,Z5143,Z588,Z588⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6286 u123 123),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u118 Z2775 118),Z7528,(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3860⟩,⟨⟨Z923,Z5357,Z923,Z923⟩,⟨(R u118 Z1962 118),(R Z6750 u74 74),(R u118 Z1962 118),(R u118 Z1962 118)⟩,Z3135,Z4175⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4725,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R (R u89 (R Z1304 u81 81) 89) u121 121),Z5775,(R (R u89 (R Z1304 u81 81) 89) u121 121),(R (R u89 (R Z1304 u81 81) 89) u121 121)⟩,⟨(R u99 Z2233 99),(R Z7050 u74 74),(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3446⟩,⟨⟨Z374,Z4989,Z374,Z374⟩,⟨(R u96 Z1549 96),Z6092,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2404 48),(R Z7269 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3680⟩,⟨⟨(R u13 Z634 13),Z5184,(R u13 Z634 13),(R u13 Z634 13)⟩,⟨(R u99 Z1796 99),(R Z6420 u83 83),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u55 (R Z2813 u51 51) 55),(R (R Z7591 u83 83) u116 116),(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩,Z3886⟩,⟨⟨Z1010,Z5405,Z1010,Z1010⟩,⟨(R u99 Z2021 99),(R (R Z6816 u83 83) u123 123),(R u99 Z2021 99),(R u99 Z2021 99)⟩,Z3211,Z4251⟩⟩,⟨⟨⟨(R u13 (R u1 Z199 1) 13),Z4760,(R u13 (R u1 Z199 1) 13),(R u13 (R u1 Z199 1) 13)⟩,⟨(R Z1381 u25 25),Z5857,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u112 Z2281 112),(R Z7104 u83 83),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3500⟩,⟨⟨Z471,Z5068,Z471,Z471⟩,⟨(R u96 Z1599 96),Z6142,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2457 48),(R Z7322 u83 83),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3761⟩,⟨⟨(R Z723 u74 74),Z5237,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u99 Z1853 99),Z6601,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2991,(R Z7631 u83 83),Z2991,Z2991⟩,Z4039⟩,⟨⟨(R Z1116 u21 21),Z5562,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u112 Z2067 112),(R Z6873 u116 116),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3317,Z4399⟩⟩,⟨⟨⟨Z287,Z4822,Z287,Z287⟩,⟨(R u96 Z1440 96),Z5958,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2333,Z7157,Z2333,Z2333⟩,Z3572⟩,⟨⟨Z539,Z5104,Z539,Z539⟩,⟨(R u96 Z1643 96),(R Z6208 u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2484 112),(R Z7377 u116 116),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3822⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5293,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1924,(R Z6672 u116 116),Z1924,Z1924⟩,⟨Z3075,(R Z7797 u116 116),Z3075,Z3075⟩,Z4111⟩,⟨⟨(R u55 Z1167 55),Z5646,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R (R Z2133 u97 97) u121 121),(R (R Z6911 u74 74) u116 116),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3339,Z4533⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4681,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 Z1238 96),Z5734,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2185 u74 74),Z7009,(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3420⟩,⟨⟨Z346,Z4927,Z346,Z346⟩,⟨(R u32 Z1521 32),Z6046,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2375 112),(R Z7214 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3654⟩,⟨⟨(R Z612 u74 74),Z5147,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R Z1733 u50 50),(R Z6350 u83 83),(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),(R Z7540 u116 116),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩,Z3866⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5362,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1977,Z6771,Z1977,Z1977⟩,(R (R Z3153 u117 117) u121 121),Z4199⟩⟩,⟨⟨⟨Z182,Z4733,Z182,Z182⟩,⟨Z1327,Z5785,Z1327,Z1327⟩,⟨(R u48 Z2248 48),Z7067,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3456⟩,⟨⟨Z380,Z5024,Z380,Z380⟩,⟨(R u96 Z1559 96),Z6106,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2411 48),(R (R Z7280 u74 74) u116 116),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3701⟩,⟨⟨(R u13 (R Z643 u9 9) 13),Z5190,(R u13 (R Z643 u9 9) 13),(R u13 (R Z643 u9 9) 13)⟩,⟨(R u99 (R (R Z1813 u67 67) u97 97) 99),(R (R Z6428 u83 83) u116 116),(R u99 (R (R Z1813 u67 67) u97 97) 99),(R u99 (R (R Z1813 u67 67) u97 97) 99)⟩,⟨(R (R Z2891 u116 116) u119 119),(R Z7605 u83 83),(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩,Z3981⟩,⟨⟨(R (R Z1037 u83 83) u116 116),Z5416,(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,⟨(R u48 Z2038 48),(R Z6842 u116 116),(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R (R Z3259 u119 119) u123 123),Z4283⟩⟩,⟨⟨⟨(R u13 (R u1 Z212 1) 13),Z4768,(R u13 (R u1 Z212 1) 13),(R u13 (R u1 Z212 1) 13)⟩,⟨(R (R Z1411 u83 83) u123 123),Z5865,(R (R Z1411 u83 83) u123 123),(R (R Z1411 u83 83) u123 123)⟩,⟨Z2292,Z7130,Z2292,Z2292⟩,Z3506⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z5072,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u96 Z1603 96),(R Z6164 u123 123),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2472 112),(R (R Z7330 u83 83) u123 123),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3765⟩,⟨⟨(R u13 Z737 13),Z5258,(R u13 Z737 13),(R u13 Z737 13)⟩,⟨Z1873,(R Z6606 u116 116),Z1873,Z1873⟩,⟨(R (R Z2996 u114 114) u121 121),Z7745,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,Z4051⟩,⟨⟨(R u118 (R u85 Z1125 85) 118),Z5574,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R u112 Z2074 112),Z6887,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3321,Z4407⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4854,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u96 Z1450 96),Z5968,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2343 u77 77),Z7171,(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3613⟩,⟨⟨Z548,Z5117,Z548,Z548⟩,⟨(R u96 Z1647 96),(R (R Z6228 u74 74) u123 123),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u49 Z2501 49),(R Z7387 u116 116),(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3829⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5304,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1945 u54 54),Z6715,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R Z3101 u123 123),(R Z7805 u116 116),(R Z3101 u123 123),(R Z3101 u123 123)⟩,Z4121⟩,⟨⟨(R (R Z1199 u83 83) u119 119),Z5668,(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,⟨Z2144,Z6931,Z2144,Z2144⟩,Z3359,Z4587⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z4697,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u96 Z1245 96),Z5744,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2189,Z7015,Z2189,Z2189⟩,Z3428⟩,⟨⟨(R Z350 u69 69),Z4940,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u32 Z1531 32),(R Z6051 u83 83),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2385 112),(R (R (R Z7221 u74 74) u83 83) u116 116),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3663⟩,⟨⟨(R Z617 u74 74),Z5167,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1749,Z6374,Z1749,Z1749⟩,⟨(R u55 Z2789 55),(R Z7546 u116 116),(R u55 Z2789 55),(R u55 Z2789 55)⟩,Z3870⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5374,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R u55 Z1997 55),Z6798,(R u55 Z1997 55),(R u55 Z1997 55)⟩,Z3158,Z4219⟩⟩,⟨⟨⟨Z186,Z4741,Z186,Z186⟩,⟨(R u89 Z1337 89),Z5824,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u48 Z2260 48),Z7088,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3465⟩,⟨⟨Z400,Z5053,Z400,Z400⟩,⟨(R u32 Z1575 32),Z6115,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2431 112),(R (R Z7292 u74 74) u123 123),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3708⟩,⟨⟨(R u13 Z678 13),Z5198,(R u13 Z678 13),(R u13 Z678 13)⟩,⟨(R Z1839 u35 35),(R Z6448 u83 83),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨Z2962,(R Z7611 u83 83),Z2962,Z2962⟩,Z3995⟩,⟨⟨(R Z1041 u116 116),Z5526,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u48 Z2045 48),(R Z6857 u116 116),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u48 (R u32 Z3274 32) 48),Z4311⟩⟩,⟨⟨⟨Z263,Z4779,Z263,Z263⟩,⟨(R u32 Z1419 32),Z5870,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u13 Z2313 13),Z7136,(R u13 Z2313 13),(R u13 Z2313 13)⟩,Z3528⟩,⟨⟨Z512,Z5079,Z512,Z512⟩,⟨(R u96 Z1607 96),(R Z6178 u74 74),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2476 112),(R Z7356 u116 116),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3773⟩,⟨⟨Z749,Z5263,Z749,Z749⟩,⟨Z1894,Z6628,Z1894,Z1894⟩,⟨Z3006,Z7751,Z3006,Z3006⟩,Z4071⟩,⟨⟨(R u85 Z1129 85),Z5585,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R Z2107 u9 9) u57 57),Z6894,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,Z3325,Z4419⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4878,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u96 Z1457 96),Z5998,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R Z2347 u77 77),(R Z7180 u74 74),(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3617⟩,⟨⟨(R Z562 u67 67),Z5125,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1651 96),(R Z6242 u83 83),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2647,(R Z7494 u83 83),Z2647,Z2647⟩,Z3848⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5330,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1951,Z6724,Z1951,Z1951⟩,⟨Z3109,Z7816,Z3109,Z3109⟩,Z4139⟩,⟨⟨(R u32 Z1209 32),Z5693,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2156,(R Z6957 u123 123),Z2156,Z2156⟩,Z3378,Z4619⟩⟩⟩,⟨⟨⟨⟨Z160,Z4707,Z160,Z160⟩,⟨(R u89 Z1286 89),Z5751,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R u99 Z2224 99),(R Z7026 u116 116),(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z3437⟩,⟨⟨Z356,Z4947,Z356,Z356⟩,⟨(R u32 Z1535 32),Z6074,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2389 112),(R Z7249 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3672⟩,⟨⟨(R u13 Z627 13),Z5175,(R u13 Z627 13),(R u13 Z627 13)⟩,⟨(R (R Z1759 u97 97) u114 114),Z6398,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u55 Z2801 55),(R Z7556 u116 116),(R u55 Z2801 55),(R u55 Z2801 55)⟩,Z3878⟩,⟨⟨Z992,Z5393,Z992,Z992⟩,⟨(R u99 Z2010 99),(R Z6808 u83 83),(R u99 Z2010 99),(R u99 Z2010 99)⟩,(R Z3184 u54 54),Z4237⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4752,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R Z1359 u74 74),Z5849,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u112 Z2274 112),(R Z7097 u83 83),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3493⟩,⟨⟨Z405,Z5063,Z405,Z405⟩,⟨(R u32 Z1579 32),(R Z6120 u83 83),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2435 112),Z7313,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3756⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z5217,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨(R u99 Z1845 99),Z6560,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7617 u83 83),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4021⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5547,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u112 Z2058 112),(R Z6863 u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R u112 (R u96 Z3300 96) 112),Z4375⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4798,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u32 Z1426 32),Z5879,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2326,(R Z7150 u123 123),Z2326,Z2326⟩,Z3539⟩,⟨⟨Z531,Z5091,Z531,Z531⟩,⟨(R u32 Z1633 32),(R Z6194 u74 74),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2480 112),(R Z7371 u116 116),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3799⟩,⟨⟨(R Z774 u77 77),Z5267,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R (R Z1919 u69 69) u97 97),Z6650,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7757 u116 116) u123 123),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,Z4095⟩,⟨⟨(R u118 Z1140 118),Z5635,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2113,Z6900,Z2113,Z2113⟩,Z3331,Z4493⟩⟩,⟨⟨⟨Z309,Z4904,Z309,Z309⟩,⟨(R u13 Z1482 13),(R Z6022 u123 123),(R u13 Z1482 13),(R u13 Z1482 13)⟩,⟨(R u48 Z2351 48),(R Z7187 u74 74),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3632⟩,⟨⟨Z567,Z5137,Z567,Z567⟩,⟨(R u96 Z1655 96),Z6266,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u55 (R u49 Z2692 49) 55),(R Z7500 u83 83),(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩,Z3855⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5339,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1957,Z6738,Z1957,Z1957⟩,(R Z3126 u57 57),Z4161⟩,⟨⟨(R u32 Z1216 32),Z5702,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2165,(R Z6968 u83 83),Z2165,Z2165⟩,Z3393,Z4633⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24366 ok24366)
