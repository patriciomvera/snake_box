import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s20931 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 127554154201124) (lf 1204363) (lf 1204363)) (node (lf 1564833) (lf 82466727837718) (lf 1564833) (lf 1564833)) (lf 2105567) (lf 102265521373208)) (node (node (lf 14295441555) (lf 9076437670186895654920) (lf 14295441555) (lf 14295441555)) (node (lf 130306155323589) (lf 945863679390810138) (lf 130306155323589) (lf 130306155323589)) (lf 9445818464107209818288) (lf 112162669617228)) (node (node (lf 270367) (lf 7305586270103599759372) (lf 270367) (lf 270367)) (node (lf 12544308438262711230546) (lf 1071972167417741348) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 1135045111048913082) (lf 102265051398172)) (node (node (lf 93696104730989123407757334) (lf 1044913185855062030) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2040025) (lf 1126030756914511922) (lf 2040025) (lf 2040025)) (lf 3359031) (lf 1135020364251758670))) (node (node (node (lf 10268844169) (lf 107756703334433) (lf 10268844169) (lf 10268844169)) (node (lf 1613893) (lf 1125982378402398230) (lf 1613893) (lf 1613893)) (lf 1990819) (lf 1134996726765027356)) (node (node (lf 47282624118807) (lf 1098953083653931016) (lf 47282624118807) (lf 47282624118807)) (node (lf 7449862223) (lf 1108000964973576218) (lf 7449862223) (lf 7449862223)) (lf 68177774944308) (lf 981897979403911246)) (node (node (lf 57727112241189) (lf 945832893064970252) (lf 57727112241189) (lf 57727112241189)) (node (lf 48934106587207) (lf 137447141163046) (lf 48934106587207) (lf 48934106587207)) (lf 139105067245757) (lf 819747499614322728)) (node (node (lf 3825541145) (lf 882783596853903374) (lf 3825541145) (lf 3825541145)) (node (lf 122060556427474) (lf 9003083092232709718120) (lf 122060556427474) (lf 122060556427474)) (lf 3490145) (lf 1157554856002420748))) (node (node (node (lf 918820095555379338) (lf 1157554860700041298) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 13356277897) (lf 9224480004834669281302) (lf 13356277897) (lf 13356277897)) (lf 68727060930637) (lf 819747502097350696)) (node (node (lf 14563877015) (lf 1044909887320277000) (lf 14563877015) (lf 14563877015)) (node (lf 5436465229) (lf 3355754532) (lf 5436465229) (lf 5436465229)) (lf 65978684325942) (lf 131952335110256)) (node (node (lf 892989) (lf 945832893065084940) (lf 892989) (lf 892989)) (node (lf 119311441649815) (lf 1126015363751493670) (lf 119311441649815) (lf 119311441649815)) (lf 2105585) (lf 963870384271835190)) (node (node (lf 137451705696443) (lf 9002893891570336563214) (lf 137451705696443) (lf 137451705696443)) (lf 14832853205) (lf 3391869) (lf 1157554856673509398))) (node (node (node (lf 113260302033034) (lf 1157562559697469558) (lf 113260302033034) (lf 113260302033034)) (node (lf 1044953874094915720) (lf 127550328455194) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 8523735119) (lf 981891933230809140)) (node (node (lf 17044242358287) (lf 8707809033486695284744) (lf 17044242358287) (lf 17044242358287)) (node (lf 1728595) (lf 135247849472036) (lf 1728595) (lf 1728595)) (lf 136905775554777) (lf 819738703521300504)) (node (node (lf 1482805) (lf 8781713105571002810380) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061472918) (lf 945864778902454322) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3522841) (lf 1117012566838542426)) (node (node (lf 516151) (lf 82466727739414) (lf 516151) (lf 516151)) (lf 8523603999) (lf 756694357259911184) (lf 141303082745882)))) (node (node (node (node (lf 1597587) (lf 141303216980004) (lf 1597587) (lf 1597587)) (node (lf 1548449) (lf 1044917583901671446) (lf 1548449) (lf 1548449)) (lf 2105565) (lf 963877532842246168)) (node (node (lf 14295474329) (lf 7231799291609604079624) (lf 14295474329) (lf 14295474329)) (node (lf 130305886822541) (lf 1098986069003108378) (lf 130305886822541) (lf 130305886822541)) (lf 16846332147) (lf 119859251011674)) (node (node (lf 1319071) (lf 76969169600524) (lf 1319071) (lf 1319071)) (node (lf 121510330785989) (lf 1099008059235991588) (lf 121510330785989) (lf 121510330785989)) (lf 1130536563082215610) (lf 7896017198347805163550)) (node (node (lf 1107989974287310998) (lf 1125977980355690510) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 6241869907) (lf 9224317900536851087428) (lf 6241869907) (lf 6241869907)) (lf 3473729) (lf 134151224172660))) (node (node (node (lf 9597722763) (lf 141303216980018) (lf 9597722763) (lf 9597722763)) (node (lf 116561924366530) (lf 9076680872263355498518) (lf 116561924366530) (lf 116561924366530)) (lf 8053981289) (lf 107214867251230)) (node (node (lf 100615985488019) (lf 74770146426888) (lf 100615985488019) (lf 100615985488019)) (node (lf 131405666967695) (lf 1108013059601661978) (lf 131405666967695) (lf 131405666967695)) (lf 139104933028021) (lf 981901280086278228)) (node (node (lf 10920940896786378440712) (lf 1098955282677268492) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 65426915254295) (lf 1098986069003108390) (lf 65426915254295) (lf 65426915254295)) (lf 69827243729007) (lf 927833890671411240)) (node (node (lf 12416639145) (lf 1071934784022036494) (lf 12416639145) (lf 12416639145)) (node (lf 137453853434066) (lf 9224480053213180903534) (lf 137453853434066) (lf 137453853434066)) (lf 3408241) (lf 1157562552583929868))) (node (node (node (lf 1171471) (lf 1157554862176436328) (lf 1171471) (lf 1171471)) (node (lf 14564253833) (lf 108856349065242) (lf 14564253833) (lf 14564253833)) (lf 132507057873101) (lf 963862690173468712)) (node (node (lf 50029859676187) (lf 1125974681820905480) (lf 50029859676187) (lf 50029859676187)) (node (lf 5436448785) (lf 127550328455204) (lf 5436448785) (lf 5436448785)) (lf 136356019716278) (lf 837756401773428752)) (node (node (lf 319503) (lf 1107962482066341900) (lf 319503) (lf 319503)) (node (lf 122609976631447) (lf 1108015258624950310) (lf 122609976631447) (lf 122609976631447)) (lf 3514795) (lf 1116992771602710582)) (node (node (lf 4094074909) (lf 9076689875064563744782) (lf 4094074909) (lf 4094074909)) (lf 14832804045) (lf 3506557) (lf 1157560354231730198))) (node (node (node (lf 10035389081661512712200) (lf 7231754255613330292744) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 6040436812) (lf 135247849373722) (lf 6040436812) (lf 6040436812)) (lf 16108085454) (lf 102266796531766)) (node (node (lf 52231030431771) (lf 8781695088973470040072) (lf 52231030431771) (lf 52231030431771)) (node (lf 6040485971) (lf 1062957271447273508) (lf 6040485971) (lf 6040485971)) (lf 136905641107641) (lf 927825094578389016)) (node (node (lf 64324987412517) (lf 675618011847245838) (lf 64324987412517) (lf 64324987412517)) (node (lf 8120901719) (lf 1126008766681628722) (lf 8120901719) (lf 8120901719)) (lf 3490077) (lf 131953878614128)) (node (node (lf 1040447) (lf 1044917583901573142) (lf 1040447) (lf 1040447)) (lf 14967038159) (lf 918823943845543952) (lf 135250735710234)))) (node (node (node (node (lf 565257) (lf 141300398063654) (lf 565257) (lf 565257)) (node (lf 2105529) (lf 1107967979624382486) (lf 2105529) (lf 2105529)) (lf 1777825) (lf 1116982327987077144)) (node (node (lf 116560313385106) (lf 74769341038600) (lf 116560313385106) (lf 116560313385106)) (node (lf 1062970472298815628) (lf 1044943972181000218) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 16846315731) (lf 138550948683900)) (node (node (lf 3557105701) (lf 1062926485121351692) (lf 3557105701) (lf 3557105701)) (node (lf 16443416787) (lf 1126035154961088548) (lf 16443416787) (lf 16443416787)) (lf 68727329366077) (lf 918836589168787486)) (node (node (lf 1515577) (lf 891790796242845710) (lf 1515577) (lf 1515577)) (node (lf 6376087579) (lf 8781596043866528170054) (lf 6376087579) (lf 6376087579)) (lf 3391821) (lf 1125988426656464904))) (node (node (node (lf 1946296333) (lf 1157552660737228868) (lf 1946296333) (lf 1946296333)) (node (lf 639047) (lf 8781596017478249103382) (lf 639047) (lf 639047)) (lf 136905372803241) (lf 963859941058854942)) (node (node (lf 963870386017198226) (lf 1062924286098178056) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 131406606491791) (lf 1108015258624950298) (lf 131406606491791) (lf 131406606491791)) (lf 1117027414004367540) (lf 1117010366271782998)) (node (node (lf 127555698294953) (lf 882782497342275596) (lf 127555698294953) (lf 127555698294953)) (node (lf 65426781003799) (lf 1062958370958917670) (lf 65426781003799) (lf 65426781003799)) (lf 115457138711701987074490430) (lf 918833288486420532)) (node (node (lf 12416622745) (lf 891790796242960398) (lf 12416622745) (lf 12416622745)) (lf 8389369947) (lf 3506545) (lf 1157554856136638478))) (node (node (node (lf 5301854223) (lf 1157559260491448428) (lf 5301854223) (lf 5301854223)) (node (lf 15638143173) (lf 130849265975322) (lf 15638143173) (lf 15638143173)) (lf 138554573168874) (lf 1116985077504344104)) (node (node (lf 51129237069837) (lf 1062924286098292744) (lf 51129237069837) (lf 51129237069837)) (node (lf 16174948559) (lf 135247849373732) (lf 16174948559) (lf 16174948559)) (lf 2039929) (lf 1135009370343440400)) (node (node (lf 1360147564766478350) (lf 9076680866765797359628) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 135804653068487) (lf 1108019656671526950) (lf 135804653068487) (lf 135804653068487)) (lf 3457297) (lf 1135019268766662732)) (node (node (lf 8389107741) (lf 9224317870850037137422) (lf 8389107741) (lf 8389107741)) (lf 14832738461) (lf 3408255) (lf 10804936730))) (node (node (node (lf 114908697043081) (lf 639585915622244360) (lf 114908697043081) (lf 114908697043081)) (node (lf 1679437) (lf 115454224252954) (lf 1679437) (lf 1679437)) (lf 13577380161132323242088) (lf 963870386754863158)) (node (node (lf 105014031999119) (lf 639588115450806284) (lf 105014031999119) (lf 105014031999119)) (node (lf 8043744303020015894674) (lf 945864778902454308) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 9445854497302006923448) (lf 837769596718465052)) (node (node (lf 31339772796967) (lf 9076473702282449567758) (lf 31339772796967) (lf 31339772796967)) (node (lf 8120901657) (lf 1108000964973576242) (lf 8120901657) (lf 8120901657)) (lf 3473695) (lf 8855365009061525962828)) (node (node (lf 12819292319) (lf 1125982378402201622) (lf 12819292319) (lf 12819292319)) (lf 778321) (lf 981891930814890000) (lf 10804838436)))) (node (node (node (node (lf 1122313) (lf 141303216980006) (lf 1122313) (lf 1122313)) (node (lf 9445588753034933305504) (lf 945838390623223830) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1990891) (lf 102265521405980)) (node (node (lf 30238650343447) (lf 945830694041632776) (lf 30238650343447) (lf 30238650343447)) (node (lf 61028331806735) (lf 1044950569250865178) (lf 61028331806735) (lf 61028331806735)) (lf 68727597867061) (lf 1135019267223158860)) (node (node (lf 3691323431) (lf 76968364376076) (lf 3691323431) (lf 3691323431)) (node (lf 16443482325) (lf 127550328553510) (lf 16443482325) (lf 16443482325)) (lf 114852675792889672121417788) (lf 1080966175754420254)) (node (node (lf 8120639543) (lf 1098956382188896270) (lf 8120639543) (lf 8120639543)) (node (lf 8255135771) (lf 9076870049835984470086) (lf 8255135771) (lf 8255135771)) (lf 3375457) (lf 141296639705100))) (node (node (node (lf 86321394720907) (lf 1157554859894734918) (lf 86321394720907) (lf 86321394720907)) (node (lf 117661570228418) (lf 9076861016248450646038) (lf 117661570228418) (lf 117661570228418)) (lf 16040960235) (lf 1116982328389730334)) (node (node (lf 10330573028833030774806) (lf 1125974681820889096) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1071978771065200782) (lf 1126030756914511898) (lf 1071978771065200782) (lf 1071978771065200782)) (lf 69827109511255) (lf 1117012567442522202)) (node (node (lf 1044936280432255112) (lf 1107962482066243596) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 119311441748167) (lf 1126008766681628710) (lf 119311441748167) (lf 119311441748167)) (lf 1056889) (lf 102266796228662)) (node (node (lf 16711622809) (lf 1107963581577969678) (lf 16711622809) (lf 16711622809)) (lf 6241820701) (lf 3449251) (lf 141297310810134))) (node (node (node (lf 86871083442314) (lf 1157559260625666158) (lf 86871083442314) (lf 86871083442314)) (node (lf 15638143113) (lf 3355754522) (lf 15638143113) (lf 15638143113)) (lf 1957999) (lf 918833290969448500)) (node (node (lf 12684861581) (lf 7305793433487435923464) (lf 12684861581) (lf 12684861581)) (node (lf 14027432081) (lf 115454224252964) (lf 14027432081) (lf 14027432081)) (lf 113643749955258445950812216) (lf 6641539518842936737816)) (node (node (lf 3624304691) (lf 9002902897670079692812) (lf 3624304691) (lf 3624304691)) (node (lf 9076798002144061571270) (lf 1044942872669356082) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3408153) (lf 963886880972783700)) (node (node (lf 12685058205) (lf 9224443971639603740686) (lf 12685058205) (lf 12685058205)) (lf 6376087583) (lf 3539327) (lf 141301337702426))) (node (node (node (lf 7674638256168252833928) (lf 7231763262812585050120) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7315628109) (lf 134148203626522) (lf 7315628109) (lf 7315628109)) (lf 132507192107241) (lf 1116992774085738550)) (node (node (lf 999903581619609750) (lf 9002650696090946486284) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1744981) (lf 1107994367903711268) (lf 1744981) (lf 1744981)) (lf 8322506842) (lf 981886983817871388)) (node (node (lf 65424633258023) (lf 78068681228302) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564384921) (lf 1108013059601662002) (lf 14564384921) (lf 14564384921)) (lf 3522857) (lf 1135019264740130892)) (node (node (lf 11806492702015303909408) (lf 945838390623109142) (lf 11806492702015303909408) (lf 11806492702015303909408)) (lf 106390194915959185433296928) (lf 734173610880778264) (lf 107760797122596))))) (node (node (node (node (node (lf 1335435) (lf 129751030005796) (lf 1335435) (lf 1335435)) (node (lf 2105535) (lf 882787994900414486) (lf 2105535) (lf 2105535)) (lf 1826977) (lf 107214867202072)) (node (node (lf 14295474323) (lf 675614713312362504) (lf 14295474323) (lf 14295474323)) (node (lf 114912724033677) (lf 1044942872669356058) (lf 114912724033677) (lf 114912724033677)) (lf 9445818464106941382832) (lf 113262181245006)) (node (node (lf 270365) (lf 8707538819708075819020) (lf 270365) (lf 270365)) (node (lf 12544308438262711230532) (lf 1098993765584617508) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 1135045111048782010) (lf 837761900271173662)) (node (node (lf 135802102669463) (lf 1071934784021938190) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777817) (lf 1108019656671526962) (lf 1777817) (lf 1777817)) (lf 3375425) (lf 1135039055949430896))) (node (node (node (lf 11342585993) (lf 107760797122610) (lf 11342585993) (lf 11342585993)) (node (lf 5704884293) (lf 7305793441184017317910) (lf 5704884293) (lf 5704884293)) (lf 133056612024482) (lf 810737553727979550)) (node (node (lf 100615985504407) (lf 1107960283042889736) (lf 100615985504407) (lf 100615985504407)) (node (lf 7449731087) (lf 1062977062656868378) (lf 7449731087) (lf 7449731087)) (lf 65978550091828) (lf 1080977171206242382)) (node (node (lf 31338833174537) (lf 1044912086343516172) (lf 31338833174537) (lf 31338833174537)) (node (lf 65426915254355) (lf 891820483057057830) (lf 65426915254355) (lf 65426915254355)) (lf 9445872513900345000124) (lf 981886984623177768)) (node (node (lf 8120639529) (lf 891790796242862094) (lf 8120639529) (lf 8120639529)) (node (lf 1126021967399051474) (lf 9076870068527682142312) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3514795) (lf 1157555955514064908))) (node (node (node (lf 112159850864778) (lf 1157555960211685458) (lf 112159850864778) (lf 112159850864778)) (node (lf 15638077639) (lf 2550431770) (lf 15638077639) (lf 15638077639)) (lf 8389533805) (lf 102265857007656)) (node (node (lf 101715094462601) (lf 1071931485487153160) (lf 101715094462601) (lf 101715094462601)) (node (lf 7583965263) (lf 107756703236132) (lf 7583965263) (lf 7583965263)) (lf 136905775538359) (lf 136350381621368)) (node (node (lf 892941) (lf 1044912086343630860) (lf 892941) (lf 892941)) (node (lf 135804250415255) (lf 1071984262045827110) (lf 135804250415255) (lf 135804250415255)) (lf 3416479) (lf 9150666024534118629430)) (node (node (lf 16778756283) (lf 7748524301755060109326) (lf 16778756283) (lf 16778756283)) (lf 14832853197) (lf 3416479) (lf 1157555956185153558))) (node (node (node (lf 10035172900632860393480) (lf 5239505895649074839560) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1044953874766020744) (lf 129749620146202) (lf 1044953874766020744) (lf 1044953874766020744)) (lf 131957436268750) (lf 1080962877555081268)) (node (node (lf 34636696870935) (lf 8781596009781667708936) (lf 34636696870935) (lf 34636696870935)) (node (lf 50033618231379) (lf 137447141163044) (lf 50033618231379) (lf 50033618231379)) (lf 136905775456441) (lf 981886983549435928)) (node (node (lf 31339638579237) (lf 9003074034455920082956) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798001593970114710) (lf 1062958370958917682) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3375389) (lf 1135026965348057178)) (node (node (lf 4228309023) (lf 882787994900316182) (lf 4228309023) (lf 4228309023)) (lf 14967070935) (lf 810737552788455440) (lf 130852689133594)))) (node (node (node (node (lf 106663500726410) (lf 137449758998564) (lf 106663500726410) (lf 106663500726410)) (node (lf 2105533) (lf 1062931982679588886) (lf 2105533) (lf 2105533)) (lf 1810593) (lf 981874339165716504)) (node (node (lf 14295670937) (lf 9002686722688942260232) (lf 14295670937) (lf 14295670937)) (node (lf 130306960629901) (lf 1107993268392067098) (lf 130306960629901) (lf 130306960629901)) (lf 16443662547) (lf 119859855179866)) (node (node (lf 1319069) (lf 882782497342177292) (lf 1319069) (lf 1319069)) (node (lf 14832804051) (lf 1126029657402867748) (lf 14832804051) (lf 14832804051)) (lf 2072701) (lf 837769596852682782)) (node (node (lf 135252279746710) (lf 78067876003854) (lf 135252279746710) (lf 135252279746710)) (node (lf 51133398278171) (lf 9076861041537218084932) (lf 51133398278171) (lf 51133398278171)) (lf 3506497) (lf 88519813054472))) (node (node (node (lf 9530605707) (lf 135247849472033) (lf 9530605707) (lf 9530605707)) (node (lf 1630279) (lf 7748524306153106620438) (lf 1630279) (lf 1630279)) (lf 7517052968) (lf 918823944785068062)) (node (node (lf 118209782210711) (lf 882780298319003656) (lf 118209782210711) (lf 118209782210711)) (node (lf 131406606491847) (lf 1126027458379579418) (lf 131406606491847) (lf 131406606491847)) (lf 136905641074869) (lf 981902377450422358)) (node (node (lf 10920940896786378424328) (lf 1107962482066227212) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 65427317907539) (lf 1107993268392067110) (lf 65427317907539) (lf 65427317907539)) (lf 115457138711704186634747998) (lf 7896026217641687826484)) (node (node (lf 12416639129) (lf 1098956382188912654) (lf 12416639129) (lf 12416639129)) (lf 1810525) (lf 3441009) (lf 1157507577135939598))) (node (node (node (lf 2080514063) (lf 1157555961688080488) (lf 2080514063) (lf 2080514063)) (node (lf 15637995657) (lf 115454224138266) (lf 15637995657) (lf 15637995657)) (lf 139104127639757) (lf 981877088682983464)) (node (node (lf 6040027163) (lf 882780298319118344) (lf 6040027163) (lf 6040027163)) (node (lf 7583965201) (lf 129749620146212) (lf 7583965201) (lf 7583965201)) (lf 1117028513516011702) (lf 837768496401514512)) (node (node (lf 909351) (lf 7305793435686459179020) (lf 909351) (lf 909351)) (node (lf 135804116164807) (lf 1099009158747635750) (lf 135804116164807) (lf 135804116164807)) (lf 3547567) (lf 1135007170112225334)) (node (node (lf 8389107765) (lf 8781596013080202592270) (lf 8389107765) (lf 8389107765)) (lf 16980353237) (lf 3539325) (lf 1157562553255018518))) (node (node (node (lf 79724190736521) (lf 7305541231908302716936) (lf 79724190736521) (lf 79724190736521)) (node (lf 639052) (lf 137447141064730) (lf 639052) (lf 639052)) (lf 16040935630) (lf 918834390481076278)) (node (node (lf 86441664369572614550798358) (lf 9076842994153359736840) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 6040502355) (lf 1071964470836232228) (lf 6040502355) (lf 6040502355)) (lf 136904835801273) (lf 837756402578735132)) (node (node (lf 16443187381) (lf 675618011981463566) (lf 16443187381) (lf 16443187381)) (node (lf 5973401625) (lf 1044950569250865202) (lf 5973401625) (lf 5973401625)) (lf 3359007) (lf 1135043458022473848)) (node (node (lf 8523341855) (lf 1071939182068449302) (lf 8523341855) (lf 8523341855)) (lf 14967038111) (lf 927831143100301328) (lf 137449758998554)))) (node (node (node (node (lf 303117) (lf 108860308766758) (lf 303117) (lf 303117)) (node (lf 1450145) (lf 1125982378402299926) (lf 1450145) (lf 1450145)) (lf 2105553) (lf 89620399243288)) (node (node (lf 116560313417874) (lf 74770146344968) (lf 116560313417874) (lf 116560313417874)) (node (lf 8707854109071898083468) (lf 1062958370958917658) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1126035163149394130) (lf 12483584126)) (node (node (lf 335909) (lf 1071933684510310412) (lf 335909) (lf 335909)) (node (lf 14564368581) (lf 107756703334438) (lf 14564368581) (lf 14564368581)) (lf 114852675792889672658419804) (lf 954865386187816990)) (node (node (lf 3825655861) (lf 945833992576598030) (lf 3825655861) (lf 3825655861)) (node (lf 8255135827) (lf 9224317901636362715206) (lf 8255135827) (lf 8255135827)) (lf 3457357) (lf 1157562552315494408))) (node (node (node (lf 42333143965709) (lf 1157554859760517188) (lf 42333143965709) (lf 42333143965709)) (node (lf 704583) (lf 9002956946363166375958) (lf 704583) (lf 704583)) (lf 16175145129) (lf 963877533244899358)) (node (node (lf 963870386419851410) (lf 1071931485487136776) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1071978771065200838) (lf 1126029657402867738) (lf 1071978771065200838) (lf 1071978771065200838)) (lf 1135041812513849524) (lf 117658683949142)) (node (node (lf 127555161366664) (lf 891789696731234316) (lf 127555161366664) (lf 127555161366664)) (node (lf 65427317907527) (lf 1071965570347876390) (lf 65427317907527) (lf 65427317907527)) (lf 2105473) (lf 981886985562701878)) (node (node (lf 16711622837) (lf 945833992576712718) (lf 16711622837) (lf 16711622837)) (lf 6241869853) (lf 3539313) (lf 1157555955648282638))) (node (node (node (lf 87420906365067) (lf 1157560360003092588) (lf 87420906365067) (lf 87420906365067)) (node (lf 14564237449) (lf 134148203511834) (lf 14564237449) (lf 14564237449)) (lf 131957302051020) (lf 92369916510248)) (node (node (lf 10478164998020239958042) (lf 1071931485487251464) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 14027448465) (lf 137447141064740) (lf 14027448465) (lf 14027448465)) (lf 66528440393833) (lf 102264246091792)) (node (node (lf 11879653521) (lf 8560181039900245147660) (lf 11879653521) (lf 11879653521)) (node (lf 122609976533143) (lf 1126035154961088550) (lf 122609976533143) (lf 122609976533143)) (lf 3490065) (lf 981897980947415118)) (node (node (lf 12685107381) (lf 8781713106670514438158) (lf 12685107381) (lf 12685107381)) (lf 16980353181) (lf 3441023) (lf 107762944606234))) (node (node (node (lf 6493974569610265067656) (lf 639585916293333000) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 7315529805) (lf 127550328553498) (lf 7315529805) (lf 7315529805)) (lf 13577380161132323242064) (lf 963877534855512118)) (node (node (lf 122606218043535) (lf 639588116256112652) (lf 122606218043535) (lf 122606218043535)) (node (lf 8929188018558074372242) (lf 1062958370958917668) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 9445854496202495295672) (lf 819740902544556060)) (node (node (lf 31339772796951) (lf 9224047654872394416142) (lf 31339772796951) (lf 31339772796951)) (node (lf 14564384981) (lf 1126015363751493682) (lf 14564384981) (lf 14564384981)) (lf 3490079) (lf 9298086866831360507980)) (node (node (lf 516157) (lf 82465922514966) (lf 516157) (lf 516157)) (lf 761945) (lf 1080953530431176720) (lf 8657354788)))) (node (node (node (node (lf 1677860873) (lf 135247849373729) (lf 1677860873) (lf 1677860873)) (node (lf 1614019) (lf 1062931982679687190) (lf 1614019) (lf 1614019)) (lf 1925315) (lf 107214867234844)) (node (node (lf 47830836387863) (lf 1044909887320178696) (lf 47830836387863) (lf 47830836387863)) (node (lf 6375989319) (lf 1062964968028782618) (lf 6375989319) (lf 6375989319)) (lf 66528305913909) (lf 112161125810252)) (node (node (lf 3624206375) (lf 76969169682444) (lf 3624206375) (lf 3624206375)) (node (lf 16443416773) (lf 129749620244518) (lf 16443416773) (lf 16443416773)) (lf 114852675792886373586534460) (lf 1116994972773449758)) (node (node (lf 3825639465) (lf 1107963581577854990) (lf 3825639465) (lf 3825639465)) (node (lf 138003542139091) (lf 9224471024023693590598) (lf 138003542139091) (lf 138003542139091)) (lf 3408225) (lf 882794047046451212))) (node (node (node (lf 112710479093899) (lf 1157555959406379078) (lf 112710479093899) (lf 112710479093899)) (node (lf 14027382981) (lf 9076870023447705403414) (lf 14027382981) (lf 14027382981)) (lf 16846266603) (lf 1134996726899245086)) (node (node (lf 84628054252200188107210760) (lf 74770146443272) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 8781650092566125265038) (lf 1108019656671526938) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 69827109511223) (lf 119857707204698)) (node (node (lf 499749) (lf 1125976880844161036) (lf 499749) (lf 499749)) (node (lf 135804250415315) (lf 1062964968028782630) (lf 135804250415315) (lf 135804250415315)) (lf 1056881) (lf 918834387998048310)) (node (node (lf 12752224443) (lf 7305793436785970806798) (lf 12752224443) (lf 12752224443)) (lf 8389369933) (lf 3506553) (lf 141297310908438))) (node (node (node (lf 927828394321764490) (lf 1157560360137310318) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1044953874766020804) (lf 107756703236122) (lf 1044953874766020804) (lf 1044953874766020804)) (lf 69826572574799) (lf 927840490224205876)) (node (node (lf 14832345229) (lf 9076680864566774104072) (lf 14832345229) (lf 14832345229)) (node (lf 1974481) (lf 127550328553508) (lf 1974481) (lf 1974481)) (lf 113643749955258445145505848) (lf 837756402310299672)) (node (node (lf 3624304691) (lf 9076689873965052117004) (lf 3624304691) (lf 3624304691)) (node (lf 8191327264458147414166) (lf 1071964470836232242) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3424537) (lf 981901279482298452)) (node (node (lf 16980091061) (lf 9224480000436622770190) (lf 16980091061) (lf 16980091061)) (lf 8523604055) (lf 734170311808974864) (lf 127554154201114))) (node (node (node (lf 1237139) (lf 7748272096877392019464) (lf 1237139) (lf 1237139)) (node (lf 7315496973) (lf 135247849472026) (lf 7315496973) (lf 7315496973)) (lf 132507192107217) (lf 1135007172595253302)) (node (node (lf 999903581619609742) (lf 9076437672385918910476) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 64327403610195) (lf 1126008766681628708) (lf 64327403610195) (lf 64327403610195)) (lf 8456724570) (lf 1080966175620202524)) (node (node (lf 65424633258007) (lf 882783596853805070) (lf 65424633258007) (lf 65424633258007)) (node (lf 1777877) (lf 1108015258624950322) (lf 1777877) (lf 1777877)) (lf 3359023) (lf 9150666037728258162766)) (node (node (lf 1564861) (lf 1062931982679572502) (lf 1564861) (lf 1564861)) (lf 1827037) (lf 756694357796782104) (lf 108856349065249))))) (node (node (node (node (node (lf 1597579) (lf 141303082745892) (lf 1597579) (lf 1597579)) (node (lf 1548473) (lf 891795194289373206) (lf 1548473) (lf 1548473)) (lf 1810649) (lf 927831143637172248)) (node (node (lf 14295670931) (lf 675614713446580232) (lf 14295670931) (lf 14295670931)) (node (lf 130306960629957) (lf 1062957271447273498) (lf 130306960629957) (lf 130306960629957)) (lf 9445818463007429755056) (lf 116560716128340)) (node (node (lf 270361) (lf 9076473701182937939980) (lf 270361) (lf 270361)) (node (lf 119311307530437) (lf 1108000964973576228) (lf 119311307530437) (lf 119311307530437)) (lf 1135045110511911098) (lf 6715425577628246376478)) (node (node (lf 104465954168982) (lf 1098956382188814350) (lf 104465954168982) (lf 104465954168982)) (node (lf 16711884953) (lf 1126035154961088562) (lf 16711884953) (lf 16711884953)) (lf 3408193) (lf 10805583898))) (node (node (node (lf 11342651529) (lf 141301337702450) (lf 11342651529) (lf 11342651529)) (node (lf 5637767237) (lf 7748515298953851863062) (lf 5637767237) (lf 5637767237)) (lf 1908841) (lf 819744752982736926)) (node (node (lf 118208171548823) (lf 1125974681820807176) (lf 118208171548823) (lf 118208171548823)) (node (lf 131405666967751) (lf 1071984262045827098) (lf 131405666967751) (lf 131405666967751)) (lf 68177573347380) (lf 1117005968225271886)) (node (node (lf 57727112241161) (lf 1062926485121433612) (lf 57727112241161) (lf 57727112241161)) (node (lf 65426915254343) (lf 945863679390810150) (lf 65426915254343) (lf 65426915254343)) (lf 9445872513899808129212) (lf 1135009371954053160)) (node (node (lf 8120639513) (lf 945833992576614414) (lf 8120639513) (lf 8120639513)) (node (lf 137453853442267) (lf 9224471044914414518380) (lf 137453853442267) (lf 137453853442267)) (lf 3539297) (lf 1098966829160628236))) (node (node (node (lf 112160656171146) (lf 1126015366369067090) (lf 112160656171146) (lf 112160656171146)) (node (lf 14027382921) (lf 3355738138) (lf 14027382921) (lf 14027382921)) (lf 7584194637) (lf 918826693899681832)) (node (node (lf 14563877001) (lf 1098953083654029320) (lf 14563877001) (lf 14563877001)) (node (lf 5436465169) (lf 108856349081636) (lf 5436465169) (lf 5436465169)) (lf 136905775308983) (lf 138549404876924)) (node (node (lf 7315169293) (lf 1062926485121548300) (lf 7315169293) (lf 7315169293)) (node (lf 122609976631495) (lf 1071986461069115430) (lf 122609976631495) (lf 122609976631495)) (lf 3449251) (lf 1080963974583681078)) (node (node (lf 16778772667) (lf 8707754993589701623822) (lf 16778772667) (lf 16778772667)) (lf 16980353243) (lf 3441021) (lf 1107967979624341526))) (node (node (node (lf 10035389081661512728588) (lf 630578717038575624) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1044953874766004360) (lf 130849265991706) (lf 1044953874766004360) (lf 1044953874766004360)) (lf 16108085482) (lf 1135006073083625524)) (node (node (lf 52228882915351) (lf 9002956938666584981512) (lf 52228882915351) (lf 52228882915351)) (node (lf 49483795300435) (lf 891820483057057828) (lf 49483795300435) (lf 49483795300435)) (lf 136905775325369) (lf 1135009370880311320)) (node (node (lf 33538661834789) (lf 9224434963340837355532) (lf 33538661834789) (lf 33538661834789)) (node (lf 1777753) (lf 1071965570347876402) (lf 1777753) (lf 1777753)) (lf 3391773) (lf 119859250708570)) (node (node (lf 8523341879) (lf 891795194289274902) (lf 8523341879) (lf 8523341879)) (lf 14967070927) (lf 819744752043212816) (lf 141303216979994)))) (node (node (node (node (lf 106505) (lf 141304022384676) (lf 106505) (lf 106505)) (node (lf 1515697) (lf 1071939182068547606) (lf 1515697) (lf 1515697)) (lf 1777873) (lf 981891931351760920)) (node (node (lf 98966516727954) (lf 9076473698983914684424) (lf 98966516727954) (lf 98966516727954)) (node (lf 1062970472298815684) (lf 1126007667169984538) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 16846348531) (lf 131953878917232)) (node (node (lf 1319065) (lf 945832893064888332) (lf 1319065) (lf 1319065)) (node (lf 134704470319301) (lf 1108016358136594468) (lf 134704470319301) (lf 134704470319301)) (lf 68727732084845) (lf 7896026205547059920926)) (node (node (lf 1107989974287310998) (lf 78068681310222) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 67626206978075) (lf 9076870048736472842308) (lf 67626206978075) (lf 67626206978075)) (lf 3522881) (lf 1157554855733985288))) (node (node (node (lf 1155085) (lf 141303753916466) (lf 1155085) (lf 1155085)) (node (lf 5772001351) (lf 9076689879462610255894) (lf 5772001351) (lf 5772001351)) (lf 8053923880) (lf 927831144039825438)) (node (node (lf 819742003801809042) (lf 891787497707962376) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 122609439662223) (lf 1071986461069115418) (lf 122609439662223) (lf 122609439662223)) (lf 139104664330421) (lf 981902379597906006)) (node (node (lf 128105521160329) (lf 1125976880844144652) (lf 128105521160329) (lf 128105521160329)) (node (lf 65426781003847) (lf 1126007667169984550) (lf 65426781003847) (lf 65426781003847)) (lf 115457138711704186634616894) (lf 819754096684089396)) (node (node (lf 16711622839) (lf 1125977980355788814) (lf 16711622839) (lf 16711622839)) (lf 6241869909) (lf 3457393) (lf 141296773939214))) (node (node (node (lf 43432789811215) (lf 1126027460996972648) (lf 43432789811215) (lf 43432789811215)) (node (lf 15638077637) (lf 127550328438810) (lf 15638077637) (lf 15638077637)) (lf 139104396091597) (lf 981891932425502760)) (node (node (lf 6040043547) (lf 945830694041829384) (lf 6040043547) (lf 6040043547)) (node (lf 14027448525) (lf 130849265991716) (lf 14027448525) (lf 14027448525)) (lf 136356019486902) (lf 819734305474789392)) (node (node (lf 909375) (lf 8707745985290935238668) (lf 909375) (lf 909375)) (node (lf 118211661586583) (lf 1108016358136594470) (lf 118211661586583) (lf 118211661586583)) (lf 3375377) (lf 981896881435787340)) (node (node (lf 499741) (lf 9002956941965119864846) (lf 499741) (lf 499741)) (lf 14832803997) (lf 3359103) (lf 10804822042))) (node (node (node (lf 114908697059469) (lf 7748263089678137262088) (lf 114908697059469) (lf 114908697059469)) (node (lf 737356) (lf 107756703334426) (lf 737356) (lf 737356)) (lf 1974385) (lf 927841589735833654)) (node (node (lf 86441664369572614550798350) (lf 9003083039456151584776) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 120410953392339) (lf 1107993268392067108) (lf 120410953392339) (lf 120410953392339)) (lf 9445854497302812360920) (lf 837761900136955932)) (node (node (lf 134153036562613) (lf 7231799294908138962958) (lf 134153036562613) (lf 134153036562613)) (node (lf 8120901717) (lf 1062964968028782642) (lf 8120901717) (lf 8120901717)) (lf 3408159) (lf 136351925125240)) (node (node (lf 12819325111) (lf 1098960780235325462) (lf 12819325111) (lf 12819325111)) (lf 14966972575) (lf 963859940119330832) (lf 141304022384666)))) (node (node (node (node (lf 565261) (lf 141302814277670) (lf 565261) (lf 565261)) (node (lf 2105521) (lf 882787994900512790) (lf 2105521) (lf 2105521)) (lf 1712289) (lf 734173611149213724)) (node (node (lf 116560313417880) (lf 882780298318921736) (lf 116560313417880) (lf 116560313417880)) (node (lf 1695823) (lf 1098987168514752538) (lf 1695823) (lf 1695823)) (lf 2007157) (lf 927853684363739212)) (node (node (lf 3557105701) (lf 1098955282677186572) (lf 3557105701) (lf 3557105701)) (node (lf 16443449557) (lf 108856349179942) (lf 16443449557) (lf 16443449557)) (lf 114852675792889672658419772) (lf 963872585442574366)) (node (node (lf 3825655849) (lf 1062927584633061390) (lf 3825655849) (lf 3825655849)) (node (lf 6107586587) (lf 8781713137456840015942) (lf 6107586587) (lf 6107586587)) (lf 3391829) (lf 88520081489932))) (node (node (node (lf 5167521805) (lf 1157562556342026308) (lf 5167521805) (lf 5167521805)) (node (lf 5772001351) (lf 9076743922658138800150) (lf 5772001351) (lf 5772001351)) (lf 16712016041) (lf 981874339568369694)) (node (node (lf 1253401) (lf 1098953083654012936) (lf 1253401) (lf 1253401)) (node (lf 999913480378695822) (lf 1099009158747635738) (lf 999913480378695822) (lf 999913480378695822)) (lf 1135043461982617780) (lf 1080983770423492698)) (node (node (lf 127555698237576) (lf 1062926485121449996) (lf 127555698237576) (lf 127555698237576)) (node (lf 65426780905495) (lf 1098987168514752550) (lf 65426780905495) (lf 65426780905495)) (lf 1056895) (lf 1116994974384062518)) (node (node (lf 12416524441) (lf 1062927584633176078) (lf 12416524441) (lf 12416524441)) (lf 6241820749) (lf 3408249) (lf 1157562552718147598))) (node (node (node (lf 113810124972175) (lf 1126029660020228204) (lf 113810124972175) (lf 113810124972175)) (node (lf 15637979273) (lf 135247849357338) (lf 15637979273) (lf 15637979273)) (lf 138554371817676) (lf 819754099167117364)) (node (node (lf 85837127663781805736280076) (lf 1107960283043086344) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1712333) (lf 107756703334436) (lf 1712333) (lf 1712333)) (lf 66528440295513) (lf 927820696531877904)) (node (node (lf 16174686377) (lf 8707754992490189996044) (lf 16174686377) (lf 16174686377)) (node (lf 135804653068439) (lf 891820483057057842) (lf 135804653068439) (lf 135804653068439)) (lf 3522833) (lf 1080977172749746254)) (node (node (lf 12685107357) (lf 9003083042754686468110) (lf 12685107357) (lf 12685107357)) (lf 9298154428528259072156) (lf 3473791) (lf 141300398063642))) (node (node (node (lf 7674638256168252850316) (lf 639585916427550728) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 7315497029) (lf 129749620244506) (lf 7315497029) (lf 7315497029)) (lf 13577380161132323209296) (lf 981884785264377910)) (node (node (lf 855771900802154638) (lf 8707502790911056789516) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 8929206032956583854226) (lf 1071965570347876388) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 2056315) (lf 918836589034569756)) (node (node (lf 65424767508519) (lf 78067741704206) (lf 65424767508519) (lf 65424767508519)) (node (lf 1777879) (lf 1062977062656868402) (lf 1777879) (lf 1777879)) (lf 3522847) (lf 1080976069211586636)) (node (node (lf 516153) (lf 82466727821334) (lf 516153) (lf 516153)) (lf 761937) (lf 1116982327450206224) (lf 17247289380)))) (node (node (node (node (lf 22541666230281) (lf 141303753916454) (lf 22541666230281) (lf 22541666230281)) (node (lf 1630403) (lf 1071939182068645910) (lf 1630403) (lf 1630403)) (lf 1925283) (lf 918823944650850332)) (node (node (lf 47832447000599) (lf 1062924286098096136) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449731143) (lf 1071972167417741338) (lf 7449731143) (lf 7449731143)) (lf 68727329169461) (lf 112163273293900)) (node (node (lf 1384489) (lf 882782497342259212) (lf 1384489) (lf 1384489)) (node (lf 9003002018649834406084) (lf 130849266090022) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 139105067245805) (lf 1135009371282964510)) (node (node (lf 3825639449) (lf 1125977980355772430) (lf 3825639449) (lf 3825639449)) (node (lf 138003676356819) (lf 9076870056433054236754) (lf 138003676356819) (lf 138003676356819)) (lf 3440993) (lf 1157532865769537548))) (node (node (node (lf 112710479126669) (lf 1157562556476244038) (lf 112710479126669) (lf 112710479126669)) (node (lf 14564253893) (lf 9224443976037650251798) (lf 14564253893) (lf 14564253893)) (lf 16846282987) (lf 89620801896478)) (node (node (lf 10330573028833030774792) (lf 882780298319020040) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1071978770998018190) (lf 1126034055449444378) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 66528440148023) (lf 1117024659922944112)) (node (node (lf 303117) (lf 882782497342373900) (lf 303117) (lf 303117)) (node (lf 119311441748119) (lf 1098993765584617510) (lf 119311441748119) (lf 119311441748119)) (lf 2105597) (lf 927841587252805686)) (node (node (lf 137451705696443) (lf 7748515294555805351950) (lf 137451705696443) (lf 137451705696443)) (lf 6241755165) (lf 3539321) (lf 882787994900373526))) (node (node (node (lf 113259362508938) (lf 1126030759531855982) (lf 113259362508938) (lf 113259362508938)) (node (lf 972891882010476680) (lf 108856349081626) (lf 972891882010476680) (lf 972891882010476680)) (lf 8523751535) (lf 963869287243235380)) (node (node (lf 990895282853224588) (lf 8560181037701221892104) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1712273) (lf 129749620244516) (lf 1712273) (lf 1712273)) (lf 113643749955257345633878072) (lf 6715425574329711493144)) (node (node (lf 426035) (lf 8707809035685718540300) (lf 426035) (lf 426035)) (node (lf 9076798002144061571222) (lf 1107993268392067122) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3473689) (lf 981902378993926230)) (node (node (lf 16980091037) (lf 82465788215318) (lf 16980091037) (lf 16980091037)) (lf 6376054815) (lf 734172510832263184) (lf 141302814277658))) (node (node (node (lf 1728659) (lf 8707502788712033533960) (lf 1728659) (lf 1728659)) (node (lf 59928551661581) (lf 137447141163034) (lf 59928551661581) (lf 59928551661581)) (lf 132507192074449) (lf 100066497904694)) (node (node (lf 8191210140627843072142) (lf 675616912335618060) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 64327672045651) (lf 1044950569250865188) (lf 64327672045651) (lf 64327672045651)) (lf 139105067032763) (lf 1116994972639232028)) (node (node (lf 65425170161703) (lf 891790796242763790) (lf 65425170161703) (lf 65425170161703)) (node (lf 16711885013) (lf 1126029657402867762) (lf 16711885013) (lf 16711885013)) (lf 3457327) (lf 9298239990318203011150)) (node (node (lf 1564857) (lf 1071939182068531222) (lf 1564857) (lf 1564857)) (lf 1827033) (lf 810737553325326360) (lf 108860308766756))))) (node (node (node (node (node (lf 1335443) (lf 130852689133604) (lf 1335443) (lf 1335443)) (node (lf 1548465) (lf 945838390623125526) (lf 1548465) (lf 1548465)) (lf 1810641) (lf 963859940656201752)) (node (node (lf 12147990681) (lf 675614714251886600) (lf 12147990681) (lf 12147990681)) (node (lf 121509793800333) (lf 1071964470836232218) (lf 121509793800333) (lf 121509793800333)) (lf 16577896691) (lf 117660227756118)) (node (node (lf 270353) (lf 76968230076428) (lf 270353) (lf 270353)) (node (lf 14564368595) (lf 1126015363751493668) (lf 14564368595) (lf 14564368595)) (lf 9298289549712696230074) (lf 837768497341038622)) (node (node (lf 135252682408119) (lf 1107963581577773070) (lf 135252682408119) (lf 135252682408119)) (node (lf 1794139) (lf 9224263857341322543172) (lf 1794139) (lf 1794139)) (lf 3440961) (lf 141303082745889))) (node (node (node (lf 92369178460297) (lf 141303082745906) (lf 92369178460297) (lf 92369178460297)) (node (lf 14295867589) (lf 8781532967083465801750) (lf 14295867589) (lf 14295867589)) (lf 66528037642281) (lf 102265521422366)) (node (node (lf 118209782161559) (lf 74769341120520) (lf 118209782161559) (lf 118209782161559)) (node (lf 114912858267791) (lf 1099005860212703258) (lf 114912858267791) (lf 114912858267791)) (lf 139104933028053) (lf 113260637438030)) (node (node (lf 57727112224777) (lf 1071933684510392332) (lf 57727112224777) (lf 57727112224777)) (node (lf 48934106488855) (lf 1071964470836232230) (lf 48934106488855) (lf 48934106488855)) (lf 9445872510601273245884) (lf 102265856704552)) (node (node (lf 12416639157) (lf 1062927584633077774) (lf 12416639157) (lf 12416639157)) (node (lf 137453719216338) (lf 9076897093423981297774) (lf 137453719216338) (lf 137453719216338)) (lf 3375473) (lf 1157560353560641548))) (node (node (node (lf 112160656195725) (lf 1157562557281550418) (lf 112160656195725) (lf 112160656195725)) (node (lf 15638143175) (lf 107756703219738) (lf 15638143175) (lf 15638143175)) (lf 8389501005) (lf 927833893154439208)) (node (node (lf 7969822190145161576584) (lf 1107960283042988040) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 7583965261) (lf 115454224154660) (lf 7583965261) (lf 7583965261)) (lf 136356019716310) (lf 837755302261784592)) (node (node (lf 516135) (lf 1071933684510507020) (lf 516135) (lf 516135)) (node (lf 135804653068499) (lf 1099008059235991590) (lf 135804653068499) (lf 135804653068499)) (lf 3482023) (lf 9298276005921082507318)) (node (node (lf 499765) (lf 8781541969884674048014) (lf 499765) (lf 499765)) (lf 14832853149) (lf 3473789) (lf 1107967980363235350))) (node (node (node (lf 10035389081661512728584) (lf 630578717978099720) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 6107553869) (lf 134148203528218) (lf 6107553869) (lf 6107553869)) (lf 131957436268750) (lf 98966986276916)) (node (node (lf 52228882915343) (lf 9076743914961557405704) (lf 52228882915343) (lf 52228882915343)) (node (lf 5772050515) (lf 945863679390810148) (lf 5772050515) (lf 5772050515)) (lf 136905641238713) (lf 102264782962712)) (node (node (lf 64325524299827) (lf 675618011176157198) (lf 64325524299827) (lf 64325524299827)) (node (lf 5973401685) (lf 1107994367903711282) (lf 5973401685) (lf 5973401685)) (lf 3440925) (lf 1135039059975962736)) (node (node (lf 516127) (lf 945838390623027222) (lf 516127) (lf 516127)) (lf 14967070879) (lf 102265521307664) (lf 134151224066074)))) (node (node (node (node (lf 303113) (lf 17247387686) (lf 303113) (lf 303113)) (node (lf 1515681) (lf 1098960780235423766) (lf 1515681) (lf 1515681)) (lf 2105561) (lf 1080953530968047640)) (node (node (lf 116558702772370) (lf 74769206820872) (lf 116558702772370) (lf 116558702772370)) (node (lf 990906280989720716) (lf 945864778902454298) (lf 990906280989720716) (lf 990906280989720716)) (lf 16577880275) (lf 136351925428344)) (node (node (lf 1319057) (lf 1044912086343434252) (lf 1319057) (lf 1319057)) (node (lf 14295916741) (lf 1126030756914511908) (lf 14295916741) (lf 14295916741)) (lf 68727732084797) (lf 819742002056183838)) (node (node (lf 135252682399894) (lf 882783596853886990) (lf 135252682399894) (lf 135252682399894)) (node (lf 6376087635) (lf 9076897070334237114436) (lf 6376087635) (lf 6376087635)) (lf 3547567) (lf 1157555955245629448))) (node (node (node (lf 139277) (lf 141304022384690) (lf 139277) (lf 139277)) (node (lf 5772001351) (lf 9224263832052555104278) (lf 5772001351) (lf 5772001351)) (lf 16712081641) (lf 954852741804097566)) (node (node (lf 963857191877664914) (lf 945830694041714696) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 131405532684431) (lf 1099008059235991578) (lf 131405532684431) (lf 131405532684431)) (lf 1135043461982863572) (lf 1080981569252753494)) (node (node (lf 101166882300040) (lf 76969169698828) (lf 101166882300040) (lf 101166882300040)) (node (lf 47834326425623) (lf 945864778902454310) (lf 47834326425623) (lf 47834326425623)) (lf 115457138711704186097745982) (lf 981886985428484148)) (node (node (lf 12416622761) (lf 882783596854001678) (lf 12416622761) (lf 12416622761)) (lf 6241869901) (lf 3482023) (lf 1157533965415399438))) (node (node (node (lf 5301739535) (lf 1157555961956515948) (lf 5301739535) (lf 5301739535)) (node (lf 14027366537) (lf 129749620129818) (lf 14027366537) (lf 14027366537)) (lf 1135039063399416012) (lf 1080956280485314600)) (node (node (lf 33537051025421) (lf 1044909887320375304) (lf 33537051025421) (lf 33537051025421)) (node (lf 1712335) (lf 134148203528228) (lf 1712335) (lf 1712335)) (lf 135805928128694) (lf 981886983012565008)) (node (node (lf 909327) (lf 8781532961585907662860) (lf 909327) (lf 909327)) (node (lf 135804116164759) (lf 1126030756914511910) (lf 135804116164759) (lf 135804116164759)) (lf 3440913) (lf 1080976073238118476)) (node (node (lf 1024061) (lf 9076743918260092289038) (lf 1024061) (lf 1024061)) (lf 16980353229) (lf 3383707) (lf 10804838426))) (node (node (node (lf 97316510998665) (lf 9076428662987640897544) (lf 97316510998665) (lf 97316510998665)) (node (lf 737358) (lf 108856349179930) (lf 737358) (lf 737358)) (lf 62129856946281) (lf 954863187500105782)) (node (node (lf 86441664369572614550765582) (lf 639588115316588556) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8929206034056162730178) (lf 1126007667169984548) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 9445854497302812229816) (lf 837768497206820892)) (node (node (lf 1499191) (lf 8781325797102559870990) (lf 1499191) (lf 1499191)) (node (lf 5973385241) (lf 1071972167417741362) (lf 5973385241) (lf 5973385241)) (lf 3440927) (lf 138550948380796)) (node (node (lf 12819325087) (lf 1107967979624284182) (lf 12819325087) (lf 12819325087)) (lf 1004422578034032798) (lf 963877532305375248) (lf 2550431777)))) (node (node (node (node (lf 565285) (lf 141303082745894) (lf 565285) (lf 565285)) (node (lf 2105505) (lf 891795194289471510) (lf 2105505) (lf 2105505)) (lf 9445732885817342951584) (lf 819744752848519196)) (node (node (lf 1237015) (lf 891787497707880456) (lf 1237015) (lf 1237015)) (node (lf 7449747535) (lf 1126008766681628698) (lf 7449747535) (lf 7449747535)) (lf 68727597867093) (lf 981896879892283468)) (node (node (lf 434213) (lf 1107962482066145292) (lf 434213) (lf 434213)) (node (lf 14832804037) (lf 115454224252966) (lf 14832804037) (lf 14832804037)) (lf 114852675792889672658288700) (lf 981886983952089118)) (node (node (lf 3825655833) (lf 1071934784022020110) (lf 3825655833) (lf 3825655833)) (node (lf 67626072694811) (lf 9076861042636729712710) (lf 67626072694811) (lf 67626072694811)) (lf 3424599) (lf 88520081571852))) (node (node (node (lf 5167620109) (lf 1062958374515998790) (lf 5167620109) (lf 5167620109)) (node (lf 14430101703) (lf 9224317875248083648534) (lf 14430101703) (lf 14430101703)) (lf 136355549880488) (lf 981891931754414110)) (node (node (lf 10330428900450345598984) (lf 1107960283042971656) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1071971074416623758) (lf 1108016358136594458) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 2023543) (lf 1117012565295038554)) (node (node (lf 1044936280432255112) (lf 1098955282677284876) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 103367511432038939215151126) (lf 1107994367903711270) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1056893) (lf 1135009372893577270)) (node (node (lf 16711622825) (lf 1071934784022134798) (lf 16711622825) (lf 16711622825)) (lf 8389369941) (lf 3424633) (lf 88520752578582))) (node (node (node (lf 113810124955787) (lf 1157562559026380908) (lf 113810124955787) (lf 113810124955787)) (node (lf 15638077577) (lf 137447141048346) (lf 15638077577) (lf 15638077577)) (lf 138554573168844) (lf 102266662314036)) (node (node (lf 10478164998020239958028) (lf 1125974681821003784) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 16174948557) (lf 108856349179940) (lf 16174948557) (lf 16174948557)) (lf 66528440295481) (lf 837755302798655512)) (node (node (lf 16174686353) (lf 8781541968785162420236) (lf 16174686353) (lf 16174686353)) (node (lf 135804116066455) (lf 945863679390810162) (lf 135804116066455) (lf 135804116066455)) (lf 3375385) (lf 113262180941902)) (node (node (lf 16980091067) (lf 9076870019049658892302) (lf 16980091067) (lf 16980091067)) (lf 8523604059) (lf 3506559) (lf 115459526115354))) (node (node (node (lf 7674638256168252850312) (lf 639585917232857096) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 5167947789) (lf 130849266090010) (lf 5167947789) (lf 5167947789)) (lf 13577380161132188991568) (lf 1080963977066709046)) (node (node (lf 999887088878010510) (lf 8781289767206029213708) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 8929206034056095482002) (lf 1098987168514752548) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 69827377979483) (lf 954865386053599260)) (node (node (lf 30239992635415) (lf 78067875921934) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711885015) (lf 1071984262045827122) (lf 16711885015) (lf 16711885015)) (lf 3424553) (lf 1117004866230616140)) (node (node (lf 1056825) (lf 882787994900398102) (lf 1056825) (lf 1056825)) (lf 1056857) (lf 89619862372368) (lf 107756703219745)))) (node (node (node (node (lf 92919001391241) (lf 141304022384678) (lf 92919001391241) (lf 92919001391241)) (node (lf 1728707) (lf 1107967979624480790) (lf 1728707) (lf 1728707)) (lf 1990851) (lf 981874339434151964)) (node (node (lf 47832447049751) (lf 1071931485487054856) (lf 47832447049751) (lf 47832447049751)) (node (lf 5302181903) (lf 1098993765584617498) (lf 5302181903) (lf 5302181903)) (lf 68177774944340) (lf 963883580894396494)) (node (node (lf 22542605918217) (lf 891789696731217932) (lf 22542605918217) (lf 22542605918217)) (node (lf 1761367) (lf 135247849472038) (lf 1761367) (lf 1761367)) (lf 139105067245789) (lf 102265185615902)) (node (node (lf 8120639541) (lf 78068681326606) (lf 8120639541) (lf 8120639541)) (node (lf 1126021967399051474) (lf 9224480037820018114642) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3473761) (lf 1157533965281181708))) (node (node (node (lf 85771571798154) (lf 1157552661676752978) (lf 85771571798154) (lf 85771571798154)) (node (lf 15637995717) (lf 9076897045045469675542) (lf 15637995717) (lf 15637995717)) (lf 1941613) (lf 810740302842593320)) (node (node (lf 10268893321) (lf 945830694041731080) (lf 10268893321) (lf 10268893321)) (node (lf 1712209) (lf 1126035154961088538) (lf 1712209) (lf 1712209)) (lf 69826975031351) (lf 1135039058432458864)) (node (node (lf 892965) (lf 891789696731332620) (lf 892965) (lf 892965)) (node (lf 135804250415303) (lf 1108000964973576230) (lf 135804250415303) (lf 135804250415303)) (lf 2105593) (lf 954863185017077814)) (node (node (lf 137451705696443) (lf 8781532962685419290638) (lf 137451705696443) (lf 137451705696443)) (lf 8389369885) (lf 3375485) (lf 882787998994300950))) (node (node (node (lf 113260302041231) (lf 1157562559160598638) (lf 113260302041231) (lf 113260302041231)) (node (lf 1044949476048404616) (lf 115454224154650) (lf 1044949476048404616) (lf 1044949476048404616)) (lf 7584211023) (lf 981883685752750132)) (node (node (lf 1302559) (lf 8707754990291166740488) (lf 1302559) (lf 1302559)) (node (lf 16174948497) (lf 130849266090020) (lf 16174948497) (lf 16174948497)) (lf 136905775554793) (lf 7896017195049270280216)) (node (node (lf 442419) (lf 8781596011980690964492) (lf 442419) (lf 442419)) (node (lf 9076770979996205891734) (lf 1126007667169984562) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3490073) (lf 1080983769819512922)) (node (node (lf 1564735) (lf 82465922433046) (lf 1564735) (lf 1564735)) (lf 6375989279) (lf 734173610343907344) (lf 129753177489434))) (node (node (node (lf 14161207443) (lf 9002650693891923230728) (lf 14161207443) (lf 14161207443)) (node (lf 100344827939109294114897932) (lf 891820483057057818) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 132507057660081) (lf 107214598553654)) (node (node (lf 1318945) (lf 675616913275142156) (lf 1318945) (lf 1318945)) (node (lf 64327135158341) (lf 1062964968028782628) (lf 64327135158341) (lf 64327135158341)) (lf 1135045111048913114) (lf 1135009371148746780)) (node (node (lf 65424633159703) (lf 945833992576516110) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564368537) (lf 1108016358136594482) (lf 14564368537) (lf 14564368537)) (lf 3522863) (lf 1117005965742243918)) (node (node (lf 1564849) (lf 1107967979624366102) (lf 1564849) (lf 1564849)) (lf 1827025) (lf 819744752580083736) (lf 141300532297764))))))
set_option maxRecDepth 524288 in
private def p20931 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dd614784568ed3123c5df45538b46154a3a5c2cb00c91d26209840f04b51d1629e820b040606ec3b746cd877e1b3428d87418b9215a62d185688e03121c21145758e021c7c06487648527089c149454b8a9615d239fcbe108ed1c9e379853f0eda109c393473d8416080c0de473b83a20efc39cc10301ad16b608285ac8e6314fc29e830d091612ba396c1f90176161c2adc5b90ab51c862c381f88e1f30940fc45b7820a16da2a7c55b0b72153a2c0c5cf0b011bce2a0820b040606ec3b4455f8b46157a370cbad10291b360e880d68d3b01f4179467f883211422ccc56b0b3116761fc85518ab616e42ce45478a8e15422b5c5cf0ad5170e03d808e8b6b10e42324229843608a22d6c0bd026e035a2d4c53f0af1164629f84c88af30d5c2634565817e01ec05843b784360eda2aac83910820cb4429454384220854097453387260baa25ac39705d5126622285410a7a111c3c14471905a1f2440e43b7863608a212ec53d0ef215043ba844304ba201434e83b7045211c21dbc25d100a0edc238c01710650ede12e853f0eee14f43bc83b70e62126418d8850876f08441058bf8858f152c2aa42bb820e0b2c0348371034a151212ec53d0a82115a09bc5650b861562042c5470b5902062a58578809b1ce42a087450a7a1d2c33f82bb076e1cec220804d04520044419404d88260aec00c840f010a098c212804d044215043a283b70e760b1c29e874b08820eec2998081005a09fc2c885430b5211da042c04d0e7215043a2853d0e960edc39d84410576006429f8749042a084411f8849084e04dc3904081876e1cec15d80190826085c10a8080809b0edc39d82bb0032104c10b8215009a020603c87410d99013615d8019081e104c12e80810a821d1429e874b076e1cec22082bb00321ce42098217042a000401485a10fc201dc3d8870f0d9a038402687c10e7a08dc059408185760064207841304ca10942a087450a7a1d2c1db873b088214fc3a4867d0cfe002c040808509321cb21dbc3b70e7211c442885b50e7214fc29e84b502c2056c41345b58e72104c2048bb2810314fc3a4853d0e9619f433f85330102002c04280830e5a1bcc0cf85b488e31ce429f87490a7a1d2c2098409092e2ecc39f40818a7e1d2433e867f06e21b84040800a857714fc3a485410e8a085410882bb084a109c390847102711d062a087450a7a1d2c2208739006a1e82238c5410e8a14fc3a482bb084e1c8401186cd004a1b842388409042e082c3a08787006230ca3c3c53d0e961ce42a0874508861e823a0c5410e8a0b2c29f874906e2041401685b780d215162a785450ab602f215dc5410e8a14f43a5844305750ede2a087450a7a110c3a542bb8e7214fc3a4853d0e9614cc3c688490496095415d85ab0a8a16dc23883b70e7e125c1b684dc876f14fc3a487390f1a11c4424824b04aa0aec2d585450aee20cc1db83710dc200943908017025511c60d181a50e42009437043b78e721e34424824b04aa0aec2d585450b6e156c3c3853f0e9214f43a5853309ba136c24c87410e5a02ec1db42bb8e7215043a2853308261024200847708e20b1c16182cb08b21cec39e86cd052601ac15d4741812e12dc39c840f08022124125883906c20cd43a04c358a8230d22e0c2cb08ed16d60e883bf09ba146c2da85958b8617021dbc08b0dc10c0624b836d076e137418085950b6915862a585608e73150439c8c358a7a1142619c0dd0de51ce621d820b0406070439c4c318f4204f44024c2f8416080c5db81be985b0d346114c2b83de03ea614c43109e5309e0e786fe984b30242c34c23843a08e260ac2d518291686101840101f50c0e1fc85a1060530861fc852d0b9a166260fc21f06b5305e1678c16983b042c0ea81ed0431306e60783a0983312242114c1787d208dc15a4c15844e0972242c54105b612123cec79b0f3a0862609c541090930461e083c3045116162c281f8981f0bc417984910749300660081f881ef042407b4c0d891a131a605c54b0b4930262a285b68b43166c2cac5c30b2915262a485a107f1301e1cc80cc980b0ff415a4c03832612fc0fc85311803160c2e6c5cf0b992ffe1ca8b0697fb0e042784bfb887611525fcc31b02d92fde21a84f29017202c406821897eb12342114bf3872a033207ac10901e92fc621d842297df0f3c2934bed83da06ea5efc21b17bd2fae10d800a818f04341c180c697d304340634be783a22f8a5f2c43d084514c629a853097c714dc1df81f901ae16142e1856497c307e42d685af0b112f7e18782f48f03150429e878108ba1df25eec29504dd2f6e14f826e976f080c5db843d0a7a082c5ed8203176e10f429e84090802082c1d0849117a52f3e21e854108c52ede29e820b04062edc5e78bdb837614125ecc2ff05d12f5e19682ea979f2f3c204840107412f5603d800a97a706ec2804bd180f602ca5e7cbb70a7a12445d78500979b048408d47c982ee1f225e5c17902bd2f260b4815c978b087c5e24bc7805201725e2c30f04512f0e138826c97830a741374bbd84ea09b25dbc41902962edc5de4bbf8a7e0d2c2634bbd82be20a25ddc029177301ac02e4bb78a7e05bc2648bb590b605e44144bb3844e0a3202bc413080201fc1a6823901660ae402b800a976300a40054baf8416080c0dd4bad8296212a5d5c23704b5) (ReplayFast.packedGroup 6 0x1f4187869d05ea0ce411d8c80991305e44434c87853e2f6c11a8387063e2ee2642cbbb19070a541184c8187360e7420b4c6d8216043c0234c578922087c5dc80070845315603e82f498a305fc5e64c4d861a08a25f3c49108452ee624882f6902710f460c47fd802222a23fdc0111105141614e826a8a070b5c24044d785a2120226ac43d18990e3e237842a87130774283429789de10da13cc17b18e505361ca82e8828f09e40a3814d027e052c575827518ae09b213cc14d027e2b0c13a8278829b051c0a6814b052d0a8628284190a050a5e09f8c5505c209ce21f823f11a1053609f814d158a0cb46018a42829b04fc0a6823f159105360a38acd05421fcc3f7846f029a1354139814104d609b414b838909ad0a861c782a104dd135626a842884e711bc0a6814104e509e61368395148509ce13c827309af163426b842882eb0a741174147902605d40a3432b8ae607e20a3c13f0286051c119813f0286051c0a48c03149210f40be846a828f052418f832d0656247c5728991005231fc0a38295177222b2195cc2302fb0a541578c7f131d05d65f38813047e05d409f817c8647314411a417d980608cc5244175847e0cb409f8255115a051e19687fb0ffa0cac191814118da048e13c827302ea046c0a381230b1905d60be81750b1931de0078894902731dc4098c030466297263bcc7717cd31fe13a826a98fb0ddc2774c7b870e0baa63cc011114d204e5f3832d06460cc4195881318ef092c11f8c75917a229c0088ac2917b005c00788bc98e705a40ad4c71830e06ac0574be7887e2f9c22c843f05c22342637c21d084531b61368395149131ae1c3826c98d30e54633c26d05d2319613882f90451318663082288947134c2514c63853e09aa630c2f905cd317e13a839504d9317621e850885b30b6403b4c5b870a0242143c2870451316618b822898ab2bd41968c5498af0e545284c5598062942629c883002227da628c29508d5313e6018bf784de0c7c5fb4c4d84363062625c2ff05cd311610d842290272974409839504da09bc06682790b33079c2cc4c2b817e023a614c5490bad16262be8588981f2b742144bf7852a308a24fc4d3093e11042144be797ce290c1ca8c0304de0c7c196829518462b125f3c13f17ee0c7c1968b3118460a545f3826e98070e541754bf785d62f9e1ca8a6297c711cc042859a905b008403b47c183ca300a02bc21f00ad154608285508d9b040c3664783843e303a2dcc10317c50c0629b83008b5f040c5f345a586de20b22d1c1050f05167e29b87c08b1f14fc614453b8a7e2fda26ec53909b9136e29c84da81ab040c06a40d38206034a296c5350a5914be29a852e8a5714d42954063820e018a26cc53909b1145629b851480d3041c0344065820e019223bc53b08ed02f608280bc8173041405c40b7820a02da05dc1050175145e29b85168a3714dc28d45138a6e144a28cc5370a3111ce29d84728aff163c2bf45738b4615ca2c9c5af0b2515f62d7857c8b2f16e42cb43f98b4a0fe22cdc59f07f1162e2cd83f883f3162c0fc45898b1207e260ac21b176103ae08080ea81db04040764067820e019a077c10101dd2ff629f8bfc8f93043c3e4474b820e1d2a2e0c53b0b811a7610f869c9823086c6084c0b86f630525f7c10918552dd629e8bee8f0321443c04079821e01e2039c10f00e501de087807680eb043c03a40dd8216037207ec10901f903e608480f88907150424144818a821202179c21f05e50bc610f82f085df087c17742f5843e0bd217bc21f05ed149e29e852689e714fc27944f18a7e13c2277c53f09dd13b629f84ec81f7042407d45258a7a1492291c53d0a45098608782608b0f04a40fc85870aef16e42bb458d83f20fe4605858c95bb11b423348d1979631145ba8add16da048408d816f02fe286c00788d10aca0c7c175839514e931166228c49827e2b62622c13f1889311e1ca826e988b052456f898d188a0bac1ca8a448b07160c0fc4c45863e0cb411c8ad68b9f05e42e74c4383f2163c2c64c4182f22f3261fc02900d6010a11cc21d055e08e22e7c11b022a056a15ec06b00b10ade15e83ff056d15ee2e7857a987b0c7c1754c3b8a5213ea61cc83b08de20e261bc4d309811ca6379877f084e1ca2619c2a3053e20ea612c39307321f625fcc40908020e92414c2030422061c105885f1032216c4148179037e1cda5f0c5410ebd203e28684f88f771f743dcc39904dd1dee40c882902ee1f0a3abc77f08ba1dea238c7bb0f7211c40bd880e8eab21442a0875508ba1d5a5dfc16f02bd2eb618f82348f7711c40bc817f0f75214e27b826e8fab05dc0af47378a7a013439984f70e6d097629e825d0ea213dc3a645a184ea1f5210bc2030812100410581c1074a085c3a9814f0fc9085e2048401074a085c02485a105461f94028871690a3118422f86f28fcb1f941cc885e8ee709742a0853d0ee2116c221877290830a24227482d8206068405e426185be055c03b425f84be1034130480585aa0f0c20b44758a7611d23e4c2dd00e91f060e885188f630fec1ff82908f1b0dd41f482cf082d1e1e21c846a8b330404160805107f21664077478386d6026c05c40d78206073401880d68ef3122c10f807d06220bd22a8c1a506e20fe42a880b88a8b041c0d283710a8a019a3bbc2410271)) (q (ReplayFast.packedGroup 6 0x20d20dfc4f50a8214f41058203037e1d9a1cfc4f7009a15044298295073e11a442744578872108a054c7270a8214fc29e80a909ee1d9c3b584270e4902a65f080a9084e1c8a054c53f0ec1013629e804d0876150c054404d8cfe013441a801710190e7e428826e815313fc1c385410a7a2f0c22b404d809a16d427a8bf90b2220a202bc5950b15013602685910f1d013627a820b040606f42a180a90b6a12dc29486e9009a11c41cf869300ad1ba627a8409080208441018189073e01fc1a683a505ed0e7e27a820b040606f42048401073e30943b2467f8ef6080c10887a9096e19fc0c488090efe02a410e85430dd2108c21d820b037a16d429f853d08121004398876d0ed613dc3b0839f185a0a543ba47318812100426988590e620e7c421839305d612e43b2467f90121ea43bf80a9043a150c37484230876082c10181bd0b6a14fc20484010ef619fc39b839f0e6a1cc42698858901302a410e85430dd2108c21d85b510be052c40f47a9815208742a186e9084610ec29f87a910c21da426387ad908e0c7c60187ec8f5316d42c8885b0f1f052c40e45918a8602a42c8853f098e0c7c0b787690a66057c412477f815208fc2da877b10951d5e42885410a7e1d5a3bdc8510eeb150429e826b04e2115a3a4cbe901211b860dd82a08cff20640b7853f176a1dec1ab84cc8a8714f42a0867e815302a42a1877504aa1b842da87a3001a1e3a2a1c6e10b6a02a441d87490f6614fc2a08437082610041598bbb0a851d2661982308e5309c413546e18a8214f4370845704e214143ff813d0f3d1b860a580a90a8214fc21b8543082616d420082b31776053c3d646d5842204ba10bc2170f6902a637485b50daa1d242098401056602a437087b30a8214f410b802b08762102370c0a900021b543a48c150b6a1e8c0098808815316d436a80a90f66104c20082b30dc2085a054c6d50e92104c2da84010566018410d820300161b8461a841901522fe429f84c910511b862a0853d0dc11b5642886d48dd3150429e841d08a11b562a0853d0daa1b8621d84508dab052c20985b508020acc3c0840f04c614fc36a86e1103e214c39446d5829e104c2da840105661e0400c8023004a1ea4429853f0de61dfc36a86e90a8b0b2c2a247a9829e1ed45dd87a9027a20323bac5410a7a104c2048774815302a407c45b58a8216d264ac0dd03b20242648c3cd03aa0372643c3c1074931fe1358271178931e60d5818698af16542c242e786620b9a62ac01111a52f7e5e2827117bd313e0bc811a981f07bc0dd4bdf84da0e1c03e849117bd2f1e0bf811a9593087c491c43d17cd22b607c80608fb30a7c63f47d78fb21f5c10c480789a610b23fcc17902b51fde13d827512611fc614a8bba893f037c0504429865a08ca191cc010a5d063e1ca8c4e828f31a452e4123802222b2036c12300da051c09f814b158a303c24f406d827e048c036818f04d60a8c14a814b13162b0c0a18919177631e20c7c06d024604fc13a814b158501b60918147092204fc0a5814f13161fd43f88c0f031e09ac1368295070e050c17a891906120c145e3806d0645063e3f887f504f6246460a818f06120c142144147827e051c563814b0245127e14e826f070e2ee418f8174885308ec191439d853a08c2199c49105ea0bcc19c8c808647320420b8345177109ce0d684ee845f0a7c118418f8922001c11482f505e60dd4214418b8ce205f60c781fd0315048e091827504da0e1c56484911921050600888ae824709cc0be813f159208bc5758ae5024601fc4fb8c5715a9048e643898f0286247421e87f70ff20c8c18f8333064a2ee41c3826d04de0a545dd88ab0282048a117c273027e0e74117807f13fa315c56f422f827e05f41ce8af5190e265c117841d182a050c493422f873a04fc0be8af5190e265c40488070286249c248822f04660a5418f8bc705e62ee4036830519010e76139813f18aa01f45db8143073a1e5c2488233063e0bcc5dc82f9060a0c341c38c81125209b4126849f12450e7621e8bb7092208bc1198295063e0bcc5dc8309060a089c1ce8c6d082e324e16d846698af05fc0af4c5584e605f409f8bcb15ad2b2609f8273028e2f2c56c427382fa04fc0a38ac7159a2b142488273158609d4607826d070e0bd417c822488530e744024273887a051c5638273159210a4622c31f046510a60a38ac70922315c1c3826d08520bcc607c07f13e62b04468c17b02bd10a617c830d093e2b3a117c22f04de0c7c649427389221fc43fa8c4504a208cc1268007063e32045dc417d827e10a40be827504da0e1c0a3843f044a004417c82731003124462a4273915e092c468417d885204fc139817d15d620244038c8a82fb10f4400846b029205f2400c491087a050c5db821d047e303c135826d052a0e1c61682411002326464a82270846001c17a4c9991fa21940bf8c97824a046a64acc6d1915303e21e823f04e220041208c95181e134c222842b024a313445a4c95887a0a5411b826f19270e1c62b4801976e20046454273828e09cc5734429827e051c563849108522b0c13a826d070e324611282f918a9323e03e830b05e910a60a38ac70fea1fc411f8ac902862464214826b052a308c11e823b068a105c143c309050d10a613884450852134c6268ace991b134c6074c8b8922) (ReplayFast.packedGroup 6 0x1e6408586f90816082427a85250ec60efc0e881090e2e0f840f5853501fe1054109879f03f2310c2ec85bd0a6212dc2a7875f18261094116842f0ec108b608586f90816082427a85250ec60efc084871707c20434371810f0d9e14d407f84b906e21d742a484dd058a14341168753046e20da2a7c0ff188616cc08686e3021e1b3c208820f0596153c2c6842506e213c43b0479f82121c5c1f081eb021a1b8c08786cf0a6a104410780ff0342065c0d2819d0e461ccc3b0872f0f3a1d7c165843509e21e0425b84c50eb614c43ae836718511e7620a82130862304a3ccc40b041213d42928109021615d43c7841504261164240845d0ebd1e4e04c8197065603ba3c7c109021613dc054c0a90e391e363bf82648f0306cc25584f28eff0b3c611477d891a10ec284477b8876122428e850685230f0c148477785a2120a3bac43504b51da619782ea8e43042408680af0f6d07ce05c855b0e4104de0f981f5026e1ce23abc1d10a2d1d5617c809485db0f041f182ec8ea3009c1ba82dd03891d3e002815300b9153e165847486c706941b880bb0a9e019a1afc36307fa0d7a3a3c21f043a0fa415a840d06b11d1610d821d080a101c12d4743843e08741ba83588e7b012c0f380ee8e63086c10e83ff07fa096a392c21b079e1474146470d874e0e941f2834518451bce37982a3053e2d92379c9b7053a26c2374c2a10a121224293421587c6085202bc0570a2d1b861c982e88dab0b6c24145b5836602422d4c39304dd16861f283e905ed08561ba82148b230a8c137455587da11aa2a1c32f04691506087810d004d130e1f580f684e709cc2618bf08a7f0ddc278453d80fe0d3c24782f28a7706dc29d44cd87d602ac0f880f88933055c03c447186ea11061c180b0882f1204209c525087a3064293440986ae308a09bc137017110061c284f2873f11e4233433387860f2417a42e5880a036c1858093011e06c45f442b988f2114a026c04d191509a60268332843301346404215809a2012105c04d0f19080e0268c1c838b013420b41c3809a08620dfc1c303f607120c6c0e102f61c32054c0c90dfd01360df804d0152063410a85430ee906360c680a9009a1f2c0df826b052a308c61687ac809b14f41058203088201340df85a1043a002c13482e50b5200a410a814305710b9629e84090802082c101849884d31ba413442b9842a01b43d34269837e01342098401057230b4101853d0812082c1cf404d831a168417286e90f860134014814f0f55085e1f081eb184108460f5852e831b02a42da81bf042e063411b8bcf176e1d5c40c418d842e025c10a8211040613340c684710a8214fc29e874308861d1a10bc097042e0b9403e826885cb06fc10e853f0a7a084410182e5001610840c2867b099211c2134c2690b2202a43f685550152211c0c781be8aab02a40df876910c212ec05485548b4301f42c8c20b081214f42008203073d085e10b8590809b013420984090522085429e8401175e0a841d086d50ea2168411446d58a8214f4398874e8b430c3c3a84217815200a410b86e90f6a02a43748149103d15560af882e893312441cf4217805208540df82170b42155424c45a1842e100429e84090416080c170839e842f104c20082b90152085a176c2ed0741155601488510826100415c82150f02111c135449980da1552220c41d08422f4a1cfc3a10dc10b9610a81bf043a150429f82110406002c2108185099211c4221867684d3085437984430e89085602680a90e4a215a054c53f0a8202a421b8215037e092c36a425d888209a2054c2e5073e0e1c27a81bf042a084412e873d0eee02a212ec41308120134146839f070e0e6427a873d04ba16843f0439f89ea102420083a5073e09b2220c295187a308a1cfc4f50e7a2f843b28445073e13e2207c44709f10b960df87bb052a308c18f840f08821264138822905f20c3c172883e8933103c1364441881e013442484f508261024200820b04060a34418827503820e943a6440f87321f720dfc401081e30bc20981bf08b20acc3aa41bf88121dec20083a5081e30bc2a0804d0a7a06fc14a84690fca213c5f08763088209b20dfc04d093206fc118883889331dec118883c837f103c617853d04d609bc138849909ee1cc40df477b976e103a3bac793001e2032207c40f102a150429f8437042a08443fa812f04aa005c408477382ee056a266c53f0422080c0c284cc8ee30e641364751842a084410582030ea209ec3ce82750ea3013441982770f411cde18e80908e6b1c54385809d0db51cc622284430ea11c9e18882f28aab216c3b48842881f103c3938c830e6a15522c8c04d0b211c9e2a08468881f1554026841308121004159840f05221c9c39b827b0f3d1c9e398829d0e4e1dca398c1430f45103e209840105661554212840f04c61cc41388771107630fc0a787ae8ee309c43938231053e30fc3d947278a8214f43934737809a150461c883b10a21dc2398c7310e6b04fc3ff47318a0a09ac14f8bbb0f651c9e237829d088e1df22aac40f0826109412d804d0a7e209c393831f0e6215545df84cc8e631024200830f00fa1e0a393c04d046620e2116c4b904591c960268bb7102d150e12085428dd3150433fc43d08c916d602682150422082c1018857027e202a2c8cc31027e050c3cc454384ea))) (q (q (ReplayFast.packedGroup 6 0x35424685070a161dec104820f0fce1f343e8816d02d21b5c25240d581ca015c2488033021603543ca843b0a0e03ac17a82f90a161dec3f3810d011a058425240eb821e042c000803e81cb083c3f48209042608043eb80eb04221edc198822d01ca31843e940e58066015c3bd87e70822102c11080e4845b0804104820f04261f5c07582110f6e1fa419884110066015c3bd80d50f2a1f9c20582890fa6039618e80e50eb1084608580d50f2a00cc08780970422010414487cd002e1f4a108c0010e4103ae208840306ba10442018359021600cc02b877b0fd21f9c205810d01d60c742e140eb848208fc3c587db0f9a134c093842c81cb083c104821304020be417f88010fad035609e87cc80af035402b80eb0066104410787e701ca1fa427780ed0fb6134c3b040ed88720842072c0eb096e1f9c104840b0a46015c3f58033087211643c28411041e119423c84f3021203fc08687170dc61d8c3b2876103d60f842878531034a300202bc2090816015c29180e50fa21f9c107810f04121f340b681690d95039607587eb08b203943f3803308721e14208820f01da13cc108c47908c903b608480ff021a1c7c373876f0eda0f6402581e701da143c0d2832a81cb04243f38411041e0f5c27b871d03d2012c07685730bae14c425b84ef01c90726247834b05ed03ae3f1814b0f9d039608587e30f0a00cc21f80ff021a1d8c37f86e50ed60ecc26983710fb6084423c876681ab039408487eb006610fc086849500ae08b424387d10fd21c5c371876501aa07ac1f085290ebe0b2c23985a70ad603ac04c815e81ab042c37c8033087e07240e68031089a1d8c1df851b0e820352116c05700660394344868b045a108c22481c8845b00cc34487650ebe1a2c211843908ba1f8a108c2cb17c5015e3f5820f0412084c10080568393043c08580470f2a00d401886f481cb03943f5820f021e0824205821304020724291805787261de43eb40338066015c3ef41c98da213dc36940e5821e1b3a02bc13f0f9900ce02b822d021e042407f810b041210542058213046e039431486eb0d92189c2d28033058a06940e483f105961c64240841708b215d405481e903a20c8a0e4c5a500ae08dc01982c506e2042408580e50dd60ecc07f81c907f2069408786c90036158405e41c98722015a019c5a50212039402b810b054200cc0e483d70ae900ce08480e502161bac02b82370822083c1b7836b0e261c542ba8033042213c42798781098a129c383870b0152072c0ce81e50b71084610881090e320a8408786c9084a10d4381801d00d2154c2d8845d08e900ce084810f0d92042c3758415081600b401982930e21084620a821304210a86084810f0d92105410982cb0541072602b81090216039437583b301fe1054109854907f217242b081c905431c64108c42f1825072602b81090216039437583b3046e08b4104840b0392125429380a90886167a0e4c109021e1b2408586eb0412102c3ab871d0a4e12a4383819d0df9039602b810b0412102c08680e50a4e072404a82c48393102c085805701921054108810b00ae03240e486fb07b204242ba8535021e1b1c165823706e208b407f85490bae11740f94211875e0eb437a8bb30ded0396108810f0216015c06486c703921bec16581090aea14d407283d9046e08b407f80a905420ec442a885d08de213420982c5034a0dc42c685490a2216ec26e4413821e042c363854f0f22007421a86ec8423043c085805701921b1c0e486fb059604242ba853501ca0f6411b822d0822083c07f82090816116429785d50bae021423a84250826149405483b10a920dc4162821109e5104e104840b087a1ba2108c4950ba216542eb80ff02160ec428b854903960dbc37784ab0ded0726084810b0aea14d407280570192186c30c83d9046e08b420a82130902304c22c8425039214bc05482a10ba6176442a8c09042210bc162421181fe06941b884dd0a22310a072c10b02121d4a02bc10902161c5c3a9810b0df2042438b868b0d12105410980e50ebe12040e4876303a2116408686e300ae1d840d285a5045a03fc2ba83e1064507ce1f0821083930824205841281cb043437180570ec20dc40d285a502161be408786cf02121c5c07f875d039a034607282cb0b1a07e406885530abe1d2c07080b881d30dc40d281d10392039607480e503e507260e883bf05960dc40d2858d01c6154202bc5a5021a1b8c085810f0d9e042438b822d082207242c281a1033a1c8c397879d0ebe15d416583e10a760434371810b0df203fc24a84ab09521d6c3b183b906de015a2d2c109021614d42ba45858eba072408686e302161be408786cf045a104410780ff0412102c0fc85850abe16542de8723003a16943ad87550a4e13cc3b1842f077e167c221875e8b7b1d740e4810f0d9e08b43ce85bd05961d7a3aec1090e2e042c3a9c1eb0ae9072608586f90412102c0e481d10e5e1d4c3b145bd821a1b8c08586f902121c5c20880ff03f216142af85950a761d543ad83b906de16f42c64755892a129c3b183bf0a2d1d4e25485268dfb006c05e46d7821604343aa40958952129c04a45bd81ca02e22a7c10f021a10d401342c58212042c38d80c90df902a6084810b015108de084810b021a1b5c06486da845b102c10484f50a4a042408585750f1e) (ReplayFast.packedGroup 6 0x15220e8c983053a25f20d0c1a10e12026436f41a1813e027436c4189936e05a44ea413786e604da0c0c1690ff104e618382f2826f0de4048413582d21dca099c5350f81033e08280ce8213040410b402f832a00ba07fc43d17e903ae165847281cf0efc3ab40e3826a083409940d7887a118a06ac439073d034624684ce817b0efc2cf40b7870214ea054c1b90801025616f849880d30e1c18f82f680cf07fc106818480af0ea41fd83a6808f0cd4119403388be11d2017c1e906d6027425f8119017606042c085568037011c02b802f0192042408786c90766025411b81a506e2039c084810f00361b22017c04700ae042c08786c7046e006c084810b00ae00cc2ba8047012a08dc0d283710a7200bc08580ff046e043c36381090dd60f6403486fb03d6019c16480eb05261bd2034c2cb00cd00be02b8033005e1dec023838d07161de4422402f808e015c06b80c9046e02f402b804701ae0324085810f0d8e02a437d82cb012a08dc0d28371016e038405d855d0a8e00bc03440bd8216043c00d86c6816f043c08585450d8d02a6085804700ae035c06483d9012a08dc1b88539006603fc09b80a90dda02dc1fc8561046e06941b8820f0426034405e40b7808e015c06b80c90216025411b81a50a7200cc084857503d602dc07540a98066015c02380c9026e043c08586c707b2025411b81a506e214e408480ff01aa0b2437a844d0152038c27b857481c70324085810f0d8e03fc11b83d9026e035416486f5089a02a4613801d087e03ac28c80e30b8a156c05d413782160ec41d780a9089a1bd206ac01d00cf03541fc82c700cd03ae087810b0d8e10fc07f83f505921bd42268c270152310c2e5851881cf073401885ac81af011c084810b0dd60ecc08786c9012a015c11b81a50a7200cc21f80ff0aea02dc06b82c905961c4438c844d0152073428c81e918ad035e02b80470212042c2ba80b707ae1bac1d98095046e0dc429c8033087e1044201820f01fe08242058201021a15242e4859f0152148c21d877d0a1212442a8809703120d7439a40b78412102c27a85230f1d025602380570822042404a80c90e3602dc29d8495012a015c02380c902121c6c10880a903a20ecc019843f0a36171c04285bf0b9a042c2ba878f07ae02dc08786c90822083c07381f50a5a12dc27884250862035c23b871881cf125404a8057008e0324084871b042202a40e883b3006610fc28d85cb021615d429a80ff03d2310a05bc04700ae025406481090e36043436d810f0d9200cc0858703003a02dc3bd82110aea1e3c2a08790816f015c0238095021a042406486db021e1b2400e871b006610fc208820f09e6035c05b803100d102de084810f0d92083c20884f301ae10942a985b108ee02da06bc2cb016f10bc38c4095808e015c019843f0822083c087810b058a025427980d7046e1b1c05b80e7059608b2073c10f02161b1c376801d01ce019a05bc10f02161b1c376801d03420424375820f082213cc212843f01c210bc37d85c10b62157c05b40e78216083c20884f3084a154c2d884770459035e02b8047058a104404a853a808f042c02386f881ab0384073859d0175034600c84330271033e1b881a50e59011e02b8033041e043c08480ff021610541098201021a1a2c34487170dc61b3c0e680d7019e03ac3b0853906e2011c2ba81eb07c203443af8137084a120c21c870100961e4c0c380d4808f043437180eb0ec20dc429c80cf039a043c36781090e2e015c07f810b008e1d7c3a980d0808f042438b805702161d4c02341f7891a2fc2023c0eb0ec214e406780d7039a043c3678033087e03fc0858c430b9600c43d28047089a1d8c1df851a826f14e438784dc81d7033c06b81cd021e1b3c02b8033087e104410780ff0eba03ac3c484f3084a0a84217875e81d7015c3ae80cf01ae073408786cf021a1b8c0848717006610fc07f810b0aea14d4075875f01a2310c1f9836f0b961d6c28d84a70ec503ae01986890d1603aa067c0d7039a043c367810d0dc600cc21f81f7034a06743b0872f019e12a43b180310d99033e08686e3034a1d840cb80d503421c8c344868b0066104410782090816163c139875f0a46033c3b140d7821a1b8c344868b00661044104840b092a04dc3b1852301ae065c0d280d504e61d8206bc10f0d9e073402b80ff06560fdc1f980d70ad21d740fc432b806608242058495026e1d8c291843b0d121a2c208832b077a0ee43a6875b044e2f9c18e432b821e1b3c08686e3006212540e681090e2e015c20880ff01ae16b42b38569003a156c39180b90a76038c3b0853903f104de08786cf0062043437181090e2e015c1df832b0ec20dc40d285af01c604da195c495019e1d7c208820f085e13ca074c55b0171033e29b810f0d9e043437181090e2e015c019843f0822083c07f80e905961d84279875d084a17042d885b30aa6033c29d872285430b2c39f4293889a1e3a04ac0570066125421f8109021604342ba80950212042c37581eb07b2043c3638411041e02a43c783b10a2616fc2e385cd010a14b425b84f1084a1704116c42f0df50846086810b012903ae0758210819f00740d08069019e310a108c411041e10bc27840eb882a084c24384df08ae120a072c4390e01035602b810902161ccc38580c90de1015e01980570876)) (q (ReplayFast.packedGroup 6 0x6c40b681d3004a1a440d8841d02da074c2108025070e141c069800705ea081c0fd83fb00060f14064862901f202fc097864302261b4a1e2c3c50a3f13dc34943c5956604fc52b43018d221a3c24b86848333001c00180c90c5203e405f80a5014604bc0cc4273953e0e4c55e41998d221a3c34286870cd2190c171819902420c020fcc13f155d0096069800703b60f4c012827302d9009621080d3000e0f1417a83cf0452147c1d581db07a612a40b5808f004a1b5c00b86d2834704f409f8910804b1adc34b861f039a00dc08187390ad200940de8688804b14e40ef81ff004a192c0d181f8804b00940974319932e005c4df414d80060112069c003079a0f2402283c10796101c1fd83ab06320a9c18580d3028604fc490891d1252053448340d3883a1154001804502c2034c30e86fd08e704f413b8ae881a7107422a8003008a05840e687050e0e00dc34b813d15fe0e541c9847301a51c1e0b086fc8e0b1a64381c0370df91bfe09e86d28c431884223861c8dfb05744a246ed918223ac0bc88ce8d8f01f4187801a8b33308c3bf83e503851586002800317c9108e03d86c6882b123462e42c585e60b1417b440b8916100e186801a8403087c1004245848a070a18bc29f0b51006e00d82f281af0b3c16d80d68037006c2cc42a780360c5a147c01b0dd9085e00d821684d3006c153421980361d4210ac01b0429013600d804c8417006c1344209803608620e2c01b0415070e00d81c48383006c0e1410f872609b2085c21b01fd006e00d810b0805043603e855080371054205801b051e0a34087810d038108062488bf08037108c636879b0846082410087d30376006c1c3826d019700dc0654423802e00546368796821f000c087410d800a043a085c07d02160434187808e8807100c104840b040215820e0c1c10876108c0e08403081612441d086fc8383100c20583a5038115860dd85608b8712342e141c18036082410081c08dfb082410081bb00350c560608315011d0c5e189831703891bee1be8c5a8df30e1c3bc46f786f20dfc17946f586ea2eaa378c15300f11bbe4d4829d13451bb61b983cb03891bae0f880b101ed1ba605880f88dcf1b9c5c98399151d1b9e1ca8393152d1b961ff80fa8c071804301800a8c53189c314800a8dc707540dd407585be01d236fc1110da51b760f8858e842f069c10b44b18622186c24582f30a260f8c25883608423023404883cd01b906860d082108db725fc1cc89d08daf1b5c36cc39507322e2236bca8d07262a02369c6d114ae0e4c52546d187322ffa367cb4f07322992366c6cd16820e6452f46cd87260e5453546cb836202b21d9c05907660172364c19b0b0515fe2bf85d88d8f02fc057407582ae01d230dc48b05e9171e1c084ec8b8b122c18682f28b8710f427f45c1800e0242258cc5b096116fe13b826c8b7b07c40c345998452085417a43df82de1592172c3df0b3104ce1ed8132821314d408442c380fa0b92019c2c3006516ee0a489968b730a7c2a145b1843a2ec22d7c0e10c6d16b628e8bfa8b4f01ec50b450b8a1611522d2c1ff03750b9e23a80170716005c23a82e7059229222cfc48709be12ba24cc15d093213e22c4c32f02e911d61ca847505d1160614e8c4685cf0b8417345498a3a113a173c5510b12063c2cf854b14fa15242c08a7b05ce29e22cfc25d14e9167616e82648b1315440c784108aa3005c2a888d10b3915462c48551160916762c483bd802e0ef22c7c1a9030d162600b85890faa063c1c5458d802e2b422c4c18f0b0b005c52145818012001c2bdc43b183115d628e84fe8acf052c55645618742006a2a8c551002a005c0088921115e2b1c0a58149160211bc4c9455f802e292a2a8c18f0aa115763ea8acc8aaf2f645294553852a16a22a8c0170aa215242a58a568aa30974527454b8726152a2a7c11f0235152e5fb85328a93002400381f68a8b01ac44645418e1e136229fc17b0949097600b825c8a7701ec50f452980f6287228dc07b1419105e03d89ee84bb097420b8a428a27121c28945198a6203bc2a585d88a27137c25844dd863212ca173c2ff05cd09760a584dd082e09d412e839314ae2944004800701fe14460368a548a1f137c263441789ba09d420b44dd80fa0ab615683bc898b12cc25781b30a7d12964f7817714d112662858161096511e603d807d14550f6600a8920855b0f6456c42a7855a0a9c0e2447786a20ab46114475844609b2239c741017911be1578bba808301ac02044498a2e1d0439d4417872a0972209c3a10a11104603d89e0880306b427943f983de03e21fbc295177625e21dcc07d07710f661ec815e87eb01ec03e8a2487e70cbc60143f18af605421ecc177158d0ef603e83bc829b0bfc0a643bd80f627e21dcc07b14310ece1f680f887630a545d643af80fa2daa1d6c07b14290ea60b38588874f1f24013439f80fa2d5a1c8c4d108590dc60908370871b01ac013438b80f627721b8c17702350dbe03d89ec86bb01ec4f4432b95b6049456042d987f6101c15942c9865e08ca163c3fb080a0d6a162c3e5190d0a860ab8042807f00fc16c8044852705b40ec808e821f042c087803e8517074c0b642738362023a11bc28b01b60112116c1d717d9085e0f681c2842709d43b842118e561c1404d86dc841f0f9c07b41f58776) (q (ReplayFast.packedGroup 6 0x6e40d685fb0c7e00bc08c8641024e084400182dd00ba053c325c98b179226aa093cb43024e2b32320c1b90bf606b431f8119005e000c16e824300ba190413285f70de611845a58bc91599190600e8605009e1bba31fc5ff003a0b742f24545805e161c2fd8119035a151433e45878c7e22ea2a2c02f0bf610742c385450c7e052c64986208c7f23140b488a68b0f14d401785fb035a06e40c884250c7e1884230866d0c0a078408c8105117623140b385868c7f107423e84628bf706dc2fd46219166234c0b488ec8c3f220c44381691115062632785e10c8e000c20e865308c6116c02e804f0312265a2fdc20503fa06ec32145cb942e0cb450c45c9800e16d60d986fa8ad312fc2b1ca1f13fe05a451f432b82f605dc463426585ba17aa108c32b023e049c58c402f8ac600bc27384e9000e000c0d981b9040a024418d826505aa010c10845458a8a22a22b1c02f09ce13a400381b30372024418d859c8a8b22ec09088ce8a3f0fac1ac449b893619c404c86308937026c04e8624805f139c27481b7036606b40dc802705ba126c253851f005e0c6c12d402f804a009c16e81c3003208140fe83330842107401783e309fe06f429b85430232190a2a1c6cd0d1100be1998421083a308c1f284ff037a00bc29bc6410dbe19d2017c41d084213fc32181190d9a1aec305802f0d55147e012802705ba070c00c86550bfa18fc08c851f0cba00bc333451f8cca108420e83e907c611ac32d84ff0cbe199c23084f7169d13765028a11065a281a24dc1b9000e16d2239c1190bf5101e1f580ad06bd0f4e1ee83e10d65067e1b2837f070a19bc33c849b033e13620ccc19907a60ac41f283e90842001c17b829502962e746238ab687a706641f283ed07d21084003841d080e02cc05781ab0292061c0f6850907a5101e2038236889f02cc224c0af088b07b463c44078332101c22281490296272415589d6888b1f54210800703320fa41f282f7052a1112203c421000e06641f483e505ee0a5420387d5088b150c5b8440783320ff401282690faa2d9a0ccc4450faa09cc22480f3080e0662224c273088f000c030444584e6000c20e814b00c215545bf440784e60f5600183eb00c10f4e4ed8103130d09ce20e8149029609ca1e3c3930ed104e6210800702710f1606081c2854b0a940e14361851208a2139c46b13ad08de01289ff04e608dc516836106be005c51483c5045209c4631826b12e20a541e382d50332070a1e3c9ff0006016c009800f0a8a24121e2c9ff143e005c514831b179228fa1b0c23704e600941b081c3078a108400382f307c60bd21b0c421000e0ffc1b082f3078b27fc00b830f14510cce2108007068a308c1f282f6846f27fc00b8a29048208da139c9ff002e28a41298237801e22320ccc0df0842001c1f382f713de2fcc51a414d8032007431f843501c5045637580fa804b045401240bd88c21a4a012c025061602f208ac41d004a0f2c1e0842104e502f601283cb078202f40a68688804b00940038115004a001c0498421046d0536210841d0a0e1b4a08ac3d30125040e1cc8688817b04fc05e40d3802e2d5a05ec41d017a0f441e98455017a0f441e6822901b604f41e240bd804a001c0498103004a02f41e081990cad02f608180250842137408a8103004a02f406983c9029a0ccc0b4813d12c50eae00f812e817b0094003841d017a113a199c13d12890c06003808c822b04540aa8025000e0c042198114860304c40da808c822b009400381150796024a081c3cb0205045608a8103078206620e6c20703750666210841d04e504563218025022a195a0cac13d1269040e01280d3800e024a05ec3c901250096210841d004a02f41e184ff01a6001c05e83c3037e108419986ff0d11034e0df80250d22034c18081bf0c31034e06980bd078606fc28f868881a7073c0cc84950756112205ec0bd004a1a4405e830102c200940018045083a115434084470e06186205ec1bf03a600940698301037607fc0ef8bed09ea001c047841d08aa000c0228229080e0f1c0a184730c3a1a643358103039a02f401885370b9617a46218079032a007c32243c783a600940698301037607bc0ff81df09ea066420e8455000601141148495080e0eac1e28621039a1ce42b185690b9a17241e380e70d310f1e22284470d7e1b1431d848107c2116429743c5929a005c4924301884200940698237883a0f441e380db046e09ce27f81be846f107422a82290842141c3448681078a08dc239839912c9066601280d3083a06640ec83d101b605b422a81fd036606ec1148681078a0c042398962833306640698007011e06c40b681d304e6304434442738332034c003808f036205b40e9827307861a22139c0d3000e023c0d8816d03a6009413983c58d22111c3404273883a009422a8003008a034c1398007011e06c40b681d303f610143408685006e258c4a68945126a0c0417f84ef12ba14f40c2890302ee19a2139c0d3000e023c0d8816d03a6186211bc1a3149d06660698007011e06c40b681d3004a108420e838705ea0f5428383c5050a1b5c30c842101a6001c1c382f5083a06c40b681d3004a141c202800307f61b343698237040e07ec34282730192066431484ef01f2029405184ce84e709cc17f813d12190f1600380d3011e06c40b681d30c32) (ReplayFast.packedGroup 6 0xa2c32c4729800e161a393c1cd0e43009424083ff07411c7e15481c28e3b1a6c34c81f30ba2165407386e30c391966315869b0c8a196408083d303d6066c191471b8a5e07cc1ed86308e330f9c5f7471783da061a38ac0df063e126c04f85fe8e270e0412d47118b5a09c463585748e1f25bc0a5896a8e0b0cd43828b908e170f0c1f283a08e1328b414f89708e0f1694241470582962cba381c31101211bfe4aa813f123d1bf624782f68de7005c4f946eb843e281c10d8a0308ea277a1d9c02900d60eca36fc21f091e115a205c00108151b5e25383cb0639196e10f8009043a101a254c1db09511466333865b0c46079e0f385188d8b055409843238a6a0c8a35fc385037213c2292c11f024223a2250c1690941112e1e7844b0a4912a60d984a902d914b60f5852c8d770ffc206835a8d6f0f941f380608aeb122421d85748c370c3430d4309868a0c240e146a789161b1a155c2cf05ba016a152c2ab05491a8e012877f08e2070a34ec3cd06391a5e21e846a8d0b0ce40e143078f1a10141fe83070f051a060708c068ccb0f8c1d2466380da2a6a32fc29f0c831ca4114463f881a3012310c34b08db0bdc1798c230efe0f941e0846c8173065c04e80b8842f074c10b42cd87ca0b340e1461f870213ba305c4150d9917f60d3818703f605b22fdc179192d1796611823d06a6070a2f1c091034e0a4a2edc0bf022a108a2e4c02705ba096a2e3c1af04310a4e14980908b67081c106816c8b573254047458789161c9a1eac3db07a904ce1ed81328aff028c07e40218042031a28cc3e100a2118428c45778a6215fc0a8456980120fb41f480ae8a6f122c188869c8867055421986d489db10bc5fe44eb82ae11a207cc0a501f111ce19f82b288db0dec0e143d5897214b21a3c4a709dd068e0d189070286293a0dec1b9070a2fa20d6c3c903430b540e1414d870a06e42774133897e14b2095caf30286247a094c48f068e0bda093c15d05d2127427c403380220054432402f836606b40dc8007084200bc2fd8033024e0ffc1fe83e507da0fa42a282f7099e13b40948133085e04aa099c421099e04cc24d85f9013e181a099c133029a00742fe86130ad2181a0a6c5f70bda15a42f1413380320094106807704d2046426e89f31402283c0b4865c8257006421084cf004a107410685ff0cfa19c433b849b003a179403b846504d2117426e811f13f904a609383fd005e06b4019842107d2133c276800707ca0bdc0dc854507da06cc09482550bb504a609581290b0e0684442412b8bfe195424d861e824f00cc012808187020b3c0e140338066020409385fb005e00940d981ad037208341c085c7038604ac2a281bd07aa04cc2fe865b0cc6117c08c8a0d0132027431183eb0cb904ce0de8133029a04640a7899f02d226aa0a6c119029e262a099c133159a2b7c0bb89fc826704cc0908ba102d22dda099c133169500ce0408127005e06cc0d686550cda00cc0a68677037a117c5a58acd026705a458e4033835a19b40d980810266049c2fd802f004a06441c085c70386053433b81bd006604841ea845f0b750f5621083d5099d06f620e8462829b0834095cc130f0e120a040c42f010104a62398c89111902060d681b30bf604cc0948425032211b408c80338caa19dc01985b3010204440954129884a04cc2fd81ad03220534336842f0cee04a42bb85ab006505360a68127004a13ac0e184e3026600bc210841d036606b40dc8205041a07f429b8255085e06f41f184630376142434486cf017a158e351845d0d4d06f601281c30b921514001841d00c2119c2b185db041206f4305849b12d6053c506460b800e000c30145db804a001c39b4563804a108400385628b930094210800707d60f9c2b1c2f70e6d151600380ad07d602c229bc00700ee22ec195888501e602b20a6c1330bf600bc0db81b3035a06e4013814d0b0e18fc32a4473865605fc46a414d835a17ec0dc81b7004e04cc01781b3085e11b420e8467029a046433b446d823219b20a6c1190caa117c3104133824e00bc01281b7035a06e400c85c9038604cc0a685ff0c0a176c236842f0c1e151423985368a8b000c02e4537883a119c22f804f1351053609380250b92070c099814d003217ec0178007083a06b40dc801d0bca17ac23684e3085e17cc29b83eb08c617dc05685df08b6026408c8a0c8a6f00742f28007016217b404e8563097e17da236c4ed04c60d446114133841a049c00c8077000606dc0d681b9040a07f42a2820d024e006403b846d07aa17ec0a6802f004a1084003841d036e06b410281fd020a111c1f381bb05ee142429184770a6e182c35086ab0d76117c099460b8d9a047c369447783961a42236c20d024e006403b802f08ee0834093801900ee000c0db81ad037208140fe846d0a8b17fc0308421000e10741f583e703760bdc30584730a121b32236c4e3041a049c00c8077029a00bc0d681b9085e001c33b83d501621abc04e8563097e1b020a6c019024e17ec0178025036606b40dc820d0bfa05342f180770702070c23b846d085e198a236c65b0bfa1954003841d08da0f54058865d013a119c08c845f141911de1c084ed08ee098a093c127037206cc0db82110a8a06b432a85fb05ba18fe2f1865b0006017408c804f10e9084616e8026824f049c20e846a824f))))) (q (q (q (ReplayFast.packedGroup 6 0x6ac38b81870a02077c0ff809f0a3a078c09984a90cad04ce3498101038e04cc0f983230bae066c2b986430e7a04bc00f85e68267116405e845d0d06135c346409f807e001c05980af03561c5c043814d03c5022e003803f010e027c0458133016602bc0d5871703a6078e34984b90d1d074e20e84210a020cb40038385029a0d1c28e82f318922db2099c32d066a1084003817d1432064c179810906fa00bc2c384ee8117027c04380b7007e108420e813302fa022c0c98109005e032430f816309fe147438a806d1435064e25c84bd0cf9042636184bf0cf1022e0be8421000e285c08483310e2a19f45b084b905e619e404586bf09620532099c03f0842001c20e80b3015e06ac38b850903262c54012841d029605245b289b108d60ac415483c4813f021c01f8007013e04cc0c5c0b3015e06ac38b868682671acc2108007083a05f433884bb02121ac4064802f07022ff427f8347049612a43a44109942e05fc58a40c9870208b204fc6b3010e00fc003809f0192030405740c982fa19c425d83810d61027e04f86b3010e02dc1e9803f09ea03240f5899f029607cc2eb857301de025c0bf818a819300fc05b8087013e08ac0128421000e1074028804b0d3e17b415b82d303860f94284844f083a1194359817d0ce212ec358802f09d9027e11a8003052a0182043c0b7007e001c09981d30166287c24d8087013e181c1c180c901c204244dc419f85be118a084cb1f004a000c155825e819300fc0998a7a810f04cc01f8a7b007e02dc09981d3000e02cc50f866907a613d433e852d0ba630243388715084203844dc80870c2e032433a84fd032619ec5b383bf065e0c9c0848b71057e1bdc1044087804a000c0ea808701ba06ec32a81fd033e0af45f441d3807e04cc0be8ae1001e108c46a413382be001c210813305e602dc01f816f0166079c11b809f180600fc003816f016612920e6c09f0d0d064e1c1822c8267057c05b83d3020200fc003816f03c602cc09986b3013e28443e389ff02e204ec2c1856b017104ce27a81330132027c0bb860715a2022c32e816916a20c6c00b8b2a82670f4c29685d70ae6078c50880b9829203ba05bc03f09ea18c431e81d302fa18940f281330ba6156c05b85f906d602e205bc03f0c7a073431781d3016e07d431884f502fa18940f281330bb212fc29a808b0c46064c13e817715a2206c101427d82fa18940c987c513fe080e0b28c4283eb18c427a817d0c4a079409985d7097e14d41ed80071056287c24d85f906fe09f45b3832f064e080c5dc8209070e13f415f826d03ea18ea13ecb1f004a1dfc12fc199038508b6012859883a70734317863d0c620f6c01f8421000e107427a8097016602bc0d5837f03d21c5c2808509068e0e1c31c84b906d20f542e9859705d20cda0e6c63d0c6200fc2108007083a0be417981d3039a142431a82e3040611240be42038c62001c0598625097e2dc40f3cb3f02ee28d20e9c63d0c6200fc2108007083a13d4280863b03a600bc38b80b30c4a079425f81330ba2174c2ca855b03ce125424e828b0c45079e38b86250c760d9c17c842103ce12cc0738615010e02e42fc41d38c760be43188421000e12bc31c84970972074c0f384450165079e5c18b5102fa28fc0bb862483a7001c05785f902fa126c51f41cd800e000c27e862882c71afc12581bc80e7075c0dd403f80e6303401f8421004a10740b181d7040614220b1c073181a10842678025083a02041f28bed0a1101ce01f8421099e1074039822d0a1101ce606803f096e001c00184f509fa01cc0ef80610c520f4c20e846b09521a4c08085350a5a1734341805108c2265c4db865702ca058c2c140b7800e000c3144073800e10842678c0d005e061404b803f09fa000c0398629096e079c3414073807e13f4349403f981a00bc21084cf004a001c20e850109fe07b40c280af070a01cc1668c230dc60094166802f08420b540dd820703a600fc2798713044e12ca01fc2d5004a000c20e842f08a20a44146806104aa00fa039c421099e107428081ed039a02dc22c841d181a108427f8455004a01cc39081cf04070f9404040738842133c20e850103da02dc606802f040613fc0038185015e0e140398208839f158c230845f0d8101ce0018045012e12dc21086c70846073c169806100e5073e3bf8003008a116420e845500b20adc0e7862b0d36079c34a41cf88b2000c02c82b704be073c0a587f6839f052c4d340b7883a303401784210a0213fc26781ed08aa001c0c280af070a025c25b800309ea073c05b820903761dfc0ea80450e5213cc36382a705ba000c02c82b704be09f2153c47d0cfd097e12f804b009e18b213ec9d311ee09f44df425f8bbe17dc0f38264816f303420e84210a02133c0f6802f030a115400380af016e097c28781bb040e19fc60982d10d2d097e017838509e60626217867e816f1074606802f0842140427f84cf03da11540038185015e0e1404b84b70006097c11483b709e602dc3938255049a0a9c044808b07ca01140dd820700f2016428c818902221a664cb865982922b3212fcc0d083a108428084cf03da00bc0c28007015e0e1432c850f08461e3412f4659981a10742108501099e07b40178185000e02bc1c28025063a06ec0e981d50125073e017862b0d32073c38e8495016e) (ReplayFast.packedGroup 6 0x8601a8025038a008203ac14f029623c2039c3e908e6070a032c14b137d01160e38996804300fc01a8025004200c40228003007e01840458003007e0184075814b0c950116022804a809f076c280404586ea01ca018c035084210741f18508804300fc01a804f025200840e7800300c201940228075009600c447988f9179223ba032c025000e000c0ea81bb01ba07f4021828b05be04dc0e140218252013c01f83ff02b2073c0eb8707085e06ec0fe81cf00060ffc383813900c2009421084c900ca03740218261004202fc2a2402180060184125808b03a600840a7800300c21bbc09941d382f20662099c00300c218b430280990e1d01960018061008a01d4025803100c904a60278025025205640e781d7089a149a094c04f006a00940948375038504a616b81ce811311d4528404f807e022410381d703aa013c0f24089806a0dd4001803f00c2009400381bb03fa07fc14581e70112013c16a821516ea089c0d6844d063a04a41998c7d1816022c12d843701d6008c0254089806a000c01f8061004a1084003841d03ca0bb406e808909fe010c056852705ba114c241842f0992022c09981d301d5079e001803f00c200940038093012203740f3804305ba20b20f3c003007e018401e804f16ea0a24025831883cb000c03080450f92012c01888f683a7074c0eec17902f628320e9c62500a219b20e5c121100d071e0a5898a833b005c589419b806a00940e2419380b60ac438f418b88421074371850082c70cfc0e14159806a108420e83e309fd013e01a8421083a085427f404b809e18b402585ea825f070c147837905250426313804b0bcd03ae4ea8bc9132d00fe01a8375007e00d41f5802500e70b740e1406591e223cc0bc88fa807f01cc01a8065007e0294180407381d601cc0328035007e02940128421083a170406e8c91071103ae0398065006a00fc0528025000e0c041768c9480e700d4001802507d60dd40e182d50085019601a83eb004a0dd40e182d50006010c01a8003004a071402e8035007e029401281c507d6001c07d81fb03fa01940b680dd095a023a01fc035004a0714001805d098600d601f812f00e600d401281c3021205642108007099e3034051837d01d5056600385bd0881042601f842100e610741fc8509006a009408481c2827319b4230867c81d713841494073807e108420e83e701d613fc0f78072826709cc5a6412f807e081460780eb006a00940e18139004a00fc1028c0f01d6108420e8412821304e41d040eb884210741f38508806b0b6c01a40e783ba023201ac2dd006901962108003083a140427f805d0e3100d616a803500ca00bc206842101ce133c27780eb025e04cc0188109029b249c09f896082670094210841d01ba14840ea8500825f000c02140eb883a1522073c003059e017401f81f10dc9019620e82cf08c500d620e8465007e1084263803501d6019416e80e702130b3c0e740e7859e000c02e80e681d707c463c40e793ae05245a6406581ce0424358403585ba108426383ff007e001c03286dd016203ac12b803501fa07f40ff813081d70ffc01a80fd03fa07fc09740e783261acc25d867080cb1084263877f057e107427a8211059e0b5423180e701d6194c2f0864f0c92191c32283db0972116c2958b990baa0a7c03240eb84220b3c07384370842131c09986c10d5e17cc30784b9003a03ac45b8121118d04ce10882cf01ce107423184370842131c213815901d6184c099814d0c0903ae00e80ea82b317dc2f682650972053622d8ba281cf107423184370d861af42fa86110ca21a9400e845b01cd04ce303861309721842075c8eb01d617dc25c85ec81d7230447586ed057e03ac338817d012e05241b140eb8efe23741ff82bf007e064c19a81f106c6012407d40e791661494461403580060b3c02e4031806a00c407340358bba00d430e40e7806e17a2042c153075501962a3808500ca09ec07540c98552000c20e819f00b9013e028804f0bbd02e601784310d8902de00182aa816713740598b37065e2cfa059c331066a2cba04fc17902fe172a045c09f0116267a04fc149029e2c72045c14b136d021e4ef817913dd00fe01f80870116027c059815d02fa19c40bd817913e61084003841d02d2283c2c38a07016e31ec27f40b78a3a01b450540b3813e00fc003818a813f022c04380b7007e1084003809f02fa064c0848133029a12fc0ac8161016602e427e851d094e0bdc33a866f05c62f2c0368b3a817305f40c98109029a12fc0ac8161016612540f583d30842107427a84ff096619ec064837d0396039c24a80070b0e02e2073c56d0ae616542eb80e70a2a145c2978617087e110c1dd84590dc619dc33581ff0a0502e617c8387097e07ac0be84f501721654174816306520c9451540b982fa039c30b80890e2a02e426e4163897e07ac29a810109ea17442ac852f02c6162c1df8617011217fc0ce85a282c7116401282bf03860f943368705053203ba0acc4bf02b105360be8193021200bc2108007083a19f40bc817b029a199c14584a9095613fc17980c909b905364f9802f0842001c20e816102d2283c2c386fb09ba13c40b180c9047e024436b84fe82671a4c043803f013e05f425f8668816700bc00386fb09dd027e04380b707a600fc2108007083a13d404b80b3015e)) (q (ReplayFast.packedGroup 6 0x25ca075c2cf0089027e0228007083a040c1f680f7025e0294351809f01d60ada081c103008a00840df80250842001c12d8689021226241c981290db5042601081bf008a04240a482d304a6021c04f4129838a0b12081c04502060b3c04f4103808a021c1298021037e0f943448149072a1b6a04fc0250706070a028c3e500a1021e21080070b41014601080250842001c1d186f70385011604f802104f6015c0038003037e021c31486830116107423580bd00a201145e4801713aa17144df409f804206fc0038003010e0724314409d804206fc344808b0842001c297853109ee12dc0bc84bb0d221b34347812905e9021e01081bf0d06021c045842103a2027412981030382130c07a868703e219a401a8177013e1c22081c021037e07443448087013a1a4c3418421014a028c6118687099e19a437384bf041e040c1ca8b9e841f0a7c4c3409d8842001c10780a505ed021e01081bf000e000c20e808708d61a0c31480bd03a21a243678021037e052404e41d1804200941f383a4810f021c00380df015e09ec0e4c021037e1a0c20e846b017a014404ec98302062762043c021037e001c001841d013a083c30186830c52021c344827b0d0e026c23580510e1d021e01081bf0d06001c001820f0c520e1c13e81c90cd202640818086839300840df8683000e000c107862900a210740be81c908d6040c0e8427d8d060144010841d135a052c23589d8810f022c003808712ce0a7c0e489e484f700840128664841f1084003820f09860bda04ec41d04f6130c07a81f108d6094c01081bf000e000c30186870cd202740a4870e84f7008402b81bf000e000c344862904f60e641ca89d101c228da13dc021037e015c344825304f60e4c0a4897e84f705244c442538042015c0df8542835b000c35b419986fa13841c28292811709ec01081bf0842001c0cc825304b606b4162808b020629ba045c421000e0bd41b9802504d20a94045425b804200941f283a484a706642108007004206b41d882c4835b09ec1478bdd033300840cc81ad00ae094a0d6c1ad0332094e00b827c835b008401283a5066600840df8683033206b400b8ad6835b107414e801708d62b7a0ccc1ad04f600840df8025084210745368b130d06040c02b83a507c60ffc1fe83330d0e2d5414e8b5b08c6096c21781e3098e06620d6c1ad0516094c0108057001e09f20d0c02504520dd40d0425384f600840df84211126094c081428f87260e64538428b88421b1a0d6c021084206b4129c6c700ad06b612983fd04f6009421080030d8e090413e8013035a29c4537890907261a8414e829f14ee25e4035819301e60fac14589e0835b00840df81ac85170cbc355427d84f600840df8103148906b60d6868884a7009410bc253042d09ee01081bf08422b8c53e801716be1b1c0d680570d11045608a80ae84e7131c20084ce82af0e1c24c407980c2017c014815700f2092c242426580422b22113c237061e01f41e183e51835054e1a68c2300fe0d34113815305e109861e183c905e1097e0e1837706fa1e0a11bc30f046d093e186848b05dd08de03e82f0846b0b5412d422d891613141e78c4c82c70d440b14217849e070a10ac05d00f207fc456421180420802104c4910736323a04ac0790de2025410682968407080c49742078682070a101c937179224620fac48f0d8d07ce00b87fa83df005c1ec41e595ba07920f3c1e70026003445541e7923a003c4344141802e05020f2c1250855045e08b815c83b70c3c32f41d5804203fa07cc3eb01f1007e0da801f17d1074e10e8c1e839f155407b41c7801e004c43341c1898603dc1f68c22835b0e541cc8b72833f003c4444065833e01944d0419f8292053c593419b80420874244845683170fb408a415987861ec41d2415387ca013c38583c30f0505160f48576810f0514043414d88720ae20a2c0970a7d04e603d8314826707ac0994137890e143a097c1f10afd04a61be83468067005c0194077859e1bd203ac3c30599013e1bd81ac8097137c24384af03b6144a011c2dd004500fe539817714c100d626784c9058e1aec1f583770385008601a8375004100c658980171581008620e819b08d6000c01f819b00c2012c0108035004a011403b81c307c600c40278575025e01d40e7812880eb00d401083e30aea000c24082a100e904be0108575000600fc030812f039e1694281412f808a04a609f89d280ef000c01f819b00c2012c010871105aa000c03a82dd0085012e01f8035004a107403b80e70386012c075c2d108c9012e20e846705be012a073c3e908d501de0a480e7029e008438880ea8047054c011807681d704fc5a240e7829e196203ac04501ce04f403a40e793a605140a640678552067c0c94021804200d4012841d038a11aa027c15903ae00c2010c04f03fa00841028035004a0dd40e181bb006100860278205004a1074010852705aa04da010c04f03fa00840d58128809f00d4010804f004a001c07381ff040e019c0c38355014e0d0c0e1812f0a4e03aa097c41d08fe0b5422940e7804200d40128421000e107407381c103da00c428085090a4e04bc10a813785b6114a099c3e101dd039e010804f006a001c0fd8185014e039c01081fb006a06140538129809e001c075c18b0119013e210841d0b66069c10b804f02d9) (q (ReplayFast.packedGroup 6 0x2924045848914a629140bc8036816b293452281790482325c447408b815e022a02ac491015e1444527405180a20152057c00304362fc2052ca55014a292c11f80b4814b029452a40a381462a2c52d80af148d033e09f8a848193052c54340b98296227a051c0a3017102f60018bd4817703b444f40a38146161205cc01714a902de521801714b502d62148a48815f173c53640a980da29d2053ca95030229ba052c0030402022a051c0170135027e5398181154d027618f856481372f2c522408b80da293a043c13f1561021608f8c4e8103000c2bd40758006086c05f8bd500f60c6c1148c2b0122076400f40738636094412682290b3e0f3c0e18355026d019e0018c6e80a708dc2118c1107ce085a01cc003084602fc5ea856503e2009c2fe818700a602341068039074d01861f3842280ab093c626823d00ea308a028c34b068a0ce4186822d0476070a022c48f0c4100be0228533005e295a022c31f065e277402280510aca223a028c32f008a277418f8495084a08c41ce829514a20e2c0588a430152079420c84ca808b277424a816f0306290c64b888f071602fc14982f9005e1b8452b4037865a30da017c003005e291c10d839d0852294407f8a54805f0bfc1748025844a099c118402184e2141200fc3d10076037200ec34d00fe0bc2003c00f1149000e001801d008a0094003841d019211ac15881c3013600940018421038a131a001c01d008a022c01081bf004a1084003841d00061a4c2aa80c908d607a40e1805506ca096c2f38689020e007c33484cd0b7a1a1c1628191005e069c369868f03c600dc32b401f804206fc0018693003a1074235804504b61a241eb80550bce041c01285550192070c1b281e908ca14d422c808b003e05e40b881190a62190c2e985d9017205546048c430d1e136c26c842502ce04c40d78656803f00840df80030d26007420e846b008a096c34483d70192155422c8049004a001c0a282530976097c3474003804206fc3498007000600840df8629003a11640228049004a07ac00f80510cd205f404b81330ade15c42ad857d00c202dc15881c302a2019c34380af070a078a033c025003a011415881c306ca00840df825b0d12025c33480070006029c1bb833d0c061a3c36981a50a9e02ea028c007000600840df862903d60f8400e8459008a01240458025083a05ec25f84bb02661a1c347857306ee00bc2eb806703860f8c04e401f800e000c01081bf0c5207ac1f0801d08b20114024808b004a14c42eb85730266025c0be8669013205dc0e6860115a20de40c9801f0226190a00ec045003a111c01081bf00a21a4c03986870102078c25f802f0b7a19a2040c0df00a2008400e81bf0d06022c05e8ab717522c3400b8bc9171a2e9c04f80cd072e2e72028c01d00e6108402884cf008a111c07980a480a301cc21084c7008a0074012800300ba0b741c081c2803b01cc210801d099e00840df801d0cd201cc3438693097e01cc01081bf0842001c12d82c504a6040c34440378a7205a40b28540803b00dc01081bf00e61a1c022808b000e000c028805503e202942f380a30d26180c29a81e90102061c2c7802f034e190c013868f03c6195c00e80cf02ca22da040c07300a20fb401284210101014601b8021037e01cc34380450092108400380030c520f74028869303d604cc2b985d7010a12dc29882c50296094a042c00718e205f2028c021037e01cc3438007000618a41ee8037008a012421081df03f607f40ff80ef0d2602dc2b585730bae02140be80af00a20bdc34480c1008a0084012826904a61b9c081814b065a1c6c1cc8a9c810b1a4c29a868707ba04040108025084212dc263853108ba1a343bb80b9026e190c0b685230cae11dc3644037804206fc0398687008a022c0128421000e000c04b808502ee19a40be80a5010e111c0d5829504b60b1426381850d120e140de81fb04d20164373814b00d60cbc06e895f0c3200dc13540a582fa10840f884c7005e061204dc02f033102160108073008a0094210800704a60bdc0d683a480e701140248021037e001c0018085099a1a4c314809b06ca0de41bb86030d1e0694039817d012e04cc074856e80e702140228003099a018405b802500e502160228021037e009405a860106f2021404d83eb01ee070a04dc0250006018405b83e90385021601081bf016a180433480450116000c0bb81190136190c05281b5010a016205ac021037e19a40f0808b004a02d4082819701d61514349853506ea070c07b83a502f21a241eb8103069e1b4c0a585310bb204ec62141038042052c5d48399156d03ae01081bf0cd2022c0128007000603ac04c817702f618a41f5825301ee070c1b9833b0342163459540f7804206fc3498025074a1a2436780bd08ba1a0c168868c81d7022c04d815d13e602d40458169141e094c00381610e05026e18f814b0135027e21080070805026e0108421147a27f44f58017144e12d43638a30810f001c001809b0c05011604f8045004a001c075808704a603dc081818b015d040e1f482070569021e0228021004a10840038087058a1a1415a40f781d6011404f808b004206fc07b8177000e000c301866902fa040c1f483ed01371a1c04d86288207009421082b502c6020604084c681ef011412d8021037e1a240a489670732) (ReplayFast.packedGroup 6 0x22741c7889e8117086c0a581d514a1021e5268aa714e605a40ad816f007e27a41ab80d080e7019c01b80250096121c04f807305c2015c04d80a50116021c00380b901460e4c06740b994fa0e4c009814904de0fdc4844007824206fc07180c9000d022e24380b900ea022a052c2e114ae1b4c136814b14a2021c2078a4e81372a4455583930ed2052c55280871546050c04d835d016a243a039c0af020601cc05280b9020a0dc403a80e8820b04fc53a409f804a00dc033804b0482038c120848705c2027c02b81050212048408980bb06e2152c4f840b9801e02e2084c1bf00ae223c36981250e4504160df8a4d11362aac08f80c987261c8a04fc241090e02bc0818073013e048406480bb06e203a60a589ea81930d5c1c88c0c813f223c5278a51024a0e3a04dca9115560c5c4c0408b8242022a017ca49005e294a045c11b02de022c299831f0231022e54b89f10b122ae2039ca4d027e2a8a033c04b00ce01cc5258a99151e29c4090811b02de05dc4f3800f113231142b24073806e07d40124067804a00dc04f806704820412033c04b004a00dc028834b091e08f4139404b80e6022c01b802500ce012c11f809b01460e4c12a810f01762f242078aae8177003c44940a3827e2aca04dc0a301922f2405d809a8193028c537839d14ee02ee08782710299028e00780ba8097019c10d80e9076e0c6c025844b0b3d01ce0458037004a019c17086d3148a019c52b8073024e294a039c26d04e20eda033c21b091a0754057806700e608fc03b80c903f20e7405140c980f608bc1ce8983016a004c4894077827e2a4a039c21b03aa019c11f807300ee0954164800f112d026e0a58ab48117009401b809f03ea026c076808a813f07d4525407793ca0e744f5406794a208fc1ce8a48804b00940338077013e291c54680c914d9027e00b809e80ef019c0128077006e121c0848a47151a2a0c0908533063e2f340b781198722132a089c3910af1042601b848700ce009400b82e114ae1b4c52280cf85d20be424c409f85c21b4c2ab4077804a019c01b8077148e2a34536809f01932a240b4815b02de05dc29989e3063e159463b409f813e2a32051ca77026a27aa04fc533063e04da03bc067004a005c52b810f04461b82033c03700ce2a0452380cf091e087c07780c880cf019c00b8a4f04ea0044447826b02920a544ba8bbb0345019e01b80171496041c0524025806e027c0848067150a04fc0124067804a019c5418a6d00260524485897b06e2278c5e6800f02de22542b280771775019e21d848d00ce29fc051839d150d042e0098149122a03fc4c24109806e027c00b80248007000c5f5410780061b7a081c00309a90406001810a81ff000c2d840e58006039207bc003176103be001845681d7000c40940e980061c0205ac0031829002e001800a804b291c0128a4f04ea004400a888f120e02d452487d904d61fc44ba40b58006087407f80a582962942012c0a505d202d40128a48816b000c21d848d18dd029617f871114a5027e04f8037014a000c10f8923002e0322052ca47014a293c13a80b51492000c10f89230a0a294205ac48d0696097423640a58006087c0fb40a39906035204fc55f1501026e09f8a9a806f00dc534809b14be027c2148a5c813f00dc051809f01d1026e01b8a69014a298452180a3016a29ac0758a5d001e224404d8a6709a629640b482790942128c4ef850d05f201fc531822904e20a141368217070e0d24178409b813629a2075c00f01d3090444840b5892202bc531806d14d1029601b80a3013e0954448409f806e003c521409b8466011c18f89df00fe171201bc0a3006e026c55f8a5514f603a4554837113de105c04f8aa107260ba429982f9063e003c45180bf00ea178c2b2409f94aa2aa453d8371082e02045e48aba813700dc051809b014a02d407580f7013e048408080ef030210a454a41018202060412088a08203090444940f7813e04842fd80ef900e29e205ac0ef01ee02d408081030242046c21684bd0a65040e44d8a9100ea0b244f4410188522a5a07bc241016a226c6208892816b02d418d822904e2043a077c23f01de14cc19680f704aa225a07bc54f085205e453740ef816a02ee12a88a4816b021453e40a7821e319437040a5813600dc05180a5014e02d45e68a7318e62a9a05ac17914e6072c53c40a982a62f12053c0a3006e026c05280a71532310453840a78d4e028a052c23f014a03bc001800f04aa225c03e830f03b608cc118822910e20c7c14e8c15046e02ec0ac40a58d4e29c404280b4810f000c10d845681030c342e2861b045a199201bc0a3006e02940408abb14f604d400180130292245c4c384171829020610d8081010d02960518037014a04040548429014d02a6051803701520404120809f0242201c07b41018006086c26a80810201029601b80a3014a040c0578663015e01b4001821b1246159a082c00f1131040e24880ef953e060453840a581462f7c05240a9806e028c05480e9801e095445140a9814600dc07480ef04aa040c07b81810151040e00184d5020301b42b340f79142021453c40ef84360204075c25501de060407540ef847e10a453740eb801e2282074cbdf001e02d612a8898814b000c26a808b82962a7202ac23b041500de0518a55014a293402a8a4b016a)))) (q (q (ReplayFast.packedGroup 6 0x2e42b285370dba00e2099c077015203260a48c748147028c00b87fc8147028c56a40778266032403b8969002e09044b640c980ee090409980c9131a23444cd40c98266005c08b89ae8103262c00b89a080ef04cc03e807702b62f1411f8271000e02040b0800f019221da0b0c7711339056e0ad8873002e21e20adc00f0022263a03bc07702b608f45e282c305061c340e18345046d056e45e898a80ef056c007807682b721cc00688ee82b31bcc5014155925e00541208b1282a72d7400888d4828b051446d801510dd0516006801112a104e6464800d127504ce099813913ea005c0078a150482221a09cc149022e27ca099c14902722b0409c813302a6003c120814511a5054e0a9814f15bd054e00b814f16b504e60998138828b0a8c63f4139822e04e40a78b0e82670524099413b801a22e2099c13302762b040078241178a09c4003877111ad04ee08b88d115a104ce099813b02722d7a09dc01715c604e63408006826708740998139091603bc0af817b15da04fc5c5413991a22bb45e48b8e8267005c00380e111a2301c588412f88c213ea094c2710ee1048614a87b8823f087c1134119860a0c22019c03303cd009619c802482172ef44d340eb873230ea04fc00b013e02ba074c8af001a248204fc00b013e03660a48992813f002c04f821d04720c7c06c81d5160903660058ad9013e05e461b806d1606066c57f409f80162bc404f822f1325027e005809f15ce05040f78c8515e1027e005809f015f052c580409f80162b640808bcb160901560368afe807f31a4003402f843e00fa005c117005e02bc0058055075e01f404f80d382962dba04fc121001207545e38b70805f00bc04f821f0922005c00986c7019f03dc49e40af80160ee4057809f043e00bc00980f711fd02be04f8013005e124410f801702061b1c49e409f801600bc0098941016a034a02ec59d00b9002e04f87d5013e002c02a80af14e60024628814b14f6075453b40af815e0fcc04f40af813e002c0578121178e0b9c004814b01d2033c06c81d50482003c46940d9801e0362067cc51019d03a6173800916b607546288b5c815f027c005805514e604640a580ae813f045c04f40af80122de40ea8b76813f002c0858c690821002e08b800b00aa00bc057821b002603a4075812102962f1c07b8949013e251a075c0f7128503a610d80f7002624fc12081c6815f002c02a802f002e004c074814b16b2048408d817f015d02ee10e80ee8017004c05d812101d6002c0a5802f016a251c214809f129102ee0058055005e02d40098942801703ac11582e100aa00bc0098017127a00a4005841f08522d7439887450742052c5ad80d70b86105438980ba815f02bc5ae40eb805e004c00780eb023e03fc1208866823f03ac10d800f002601540178129016a21ac0a5895700ea075408f412981ee240208fc0b512b6254c0e5895881d7004c00b802f01d303a45aa408b872a001a043c18f000d015608b805501d60ee4045809700fa0954043411380262502045c0eb0116015608982c9022603ac02a8410822703ac089811f047e29bc11f81190296033a08fc0eb05ce2d54007824b119504661988c02822703ac085823f0b4d042e17383ac804b0d1401240878436052c5b781d5010d039e07381d281d703ac017810b09221b1c0178017002603ac085821f01ee052c132894e8217003c009810b04aa02d4436410b802e042608b8b56810f23345b880871431041650d8945020700a405e40eb822e00bc0758255016a071a075c007005e004c00b800f072a24f4465826d04e230fa074c0ff127902ee0eb8bed099101de0098862805f001c017807d00ed01562c080bb00a9036646a824116b9033e0048b6503aa2d9a02ac0090a52075429d402f802e01540a4807709221b1c4d7802f17922702017c4910d8e087c075802f137d032643f81811101015600b814900ee087c067800b0192015403240cf802e124436389ba819312442b040c1843e075202ac30f00a902e61a6842280ef005c0078149017226f443d89b30482270c10d8bc9179627344e7807703aa0a744e540bb865a300a05cc1170292005c63489ae816f09b413782e905820a6c1da823306420c0a057cb5b16b2048404f40a5811a1a7404840a3801e232a04dcae9002a2492045c017073d021e08f8bc680ef0c6c320407384e2019e6358236803f0c6c03d800300ea08a416a8263080a030409c85ab01b2007a025c23f00a1011603e8044807f00a401bc07d001500be14e86f904dd009612181c2800f001c01b8025005e029c5354037800e00dc2468025015e298c09f8a42805f001c01b802503ea297a012c0b7000f019c170804b006e01cc03b8057004a00fc017803f0242001c05c8371010e14cc18f8bc913da0f7c08d408797922af2003c007007f29345538aab14e605a41c9815b02de00fc4f482eb063e1594043402580e6012c012809b0116090405d837117920dbc085409b806e0094025806700ee022c5228a570482223c64b817713ba154c204408b949a0904043c00f113501de0338073004a00dc24680af010e022c0178121013601dc04fc43d023605bc06883b108d5026e24680af027e159a045c073009629345538bc914e5021e01280370436075401b8025009601cc24680af010e022c1208121001e) (ReplayFast.packedGroup 6 0x23d202ec3e702a5011611c80bb0476058c249401f82ee27fa006c00d0232047c00f805d014e0364369804504dd017608c854b00b9007e57f89fb078e152c579400d82320034064811f0436040c369805700f2007c03a823d0476046c0a281c304d203cc1a983ee80f3001c04b8079028a01fc63380d908721dc4138850b09f101fe064807f0a9602ba03fc2af0476179203cc80315fe2c2437087710b520bf417d8078801b053411f800d029601fa006c255023e04ec0aa8129047e038c36980b9024e24a400688b481c70424094891b04aa038a0aac0c9047e086c57f8af3078e27ec0818255023504ee11f811f15f62c2c0018129125a095409d411f823e05361db82710da609b208fc119014e2c0c369880e82332c1c3698c6681d3047c5e240b9823203a202ec01b00b90106014804080ef07cc03b4031806202e2097c07b185503260aa812f029a264c10f80c90922006c4c880ef0005055609780c9029a264c00d89910006087c4ca806d03aa266a064c12f019205344c9801b1322000c10f8155091603ba0aac12f132a03240a689930d4e1de44c7838717790326097899d131a0554097814d1326006c4c880031316041c0644155825e26644ca880f073225d20a9c3e308450536097814d131e11d44ba414d825e31a44ba412f825e08bc0a6805d15e105360a4822f010e2b12026c4c3009905161428c5882030404001413384a2070a097c01b045e0524562412985120532034c17500d22f02092c30f06c104861c18262823b005c009894a823722c400689248233004c007886c8213000c56b40eb85120eda072c1210f0d038e00688a880bb017456c40d980062bc203fc00315e9014e03f80d88007000c03e80528007000c1ce80530d322bac10f80f7002a249a06fc0f70065028610f81028113005448d405381422c04001808915d5008623a80068007037c03e80df0042038c56f80030aba27f2001c00308160c3c06680bf00a630ac14980910692036c2e340e3804222cc56685bb016a003449340df80422c046348a5081b30d3c37e40cd80fe0c3c05f8c2b0b560f44114402181420c3c0108228814302840a58ac68153086c08140a1853a022c137409f81ee247a01bc21f006d0276043805c80f30b94066405d803a006c003805d115e01e400d8011047e2b9a03ccac7115e2bf40718039024a1b4402b809c80bb01740078078813b06fc3914079803a006c10e88bf1792052c5e588e511c60394473405d8036014600e800f027e238200ec01d000d012e0b7809c8073027c0058afc803b09040c7803900362b6400b801c8073063c01c801b0096045c573404b8036154407f81ee808b0a543c34039803a063c00d801701b22b1a00ec01b003a063c573401d831e042400dc045048e006c6168295007200741344045808a012c01c801b00fe0d34611823d04d209845e2404b803601fc1a68306808b006c1a68c23007209241348295003b09bc1c3801c8063005c00a89188037011400d402580fa000a00dc0250062006c11f824b02a500c60128031003608fc50a824b0022221a018c01b006200e402582af01aa00e411c831f04860abc0bf811b098204742688437093e01e2025c01b004a00c411f804b00a2092c62a4051829600c2025c14b16b500c600d823f0062009601c801b009608fc1258239004a0144161814480970144025801b047e052c5c68017161901465e5804b803601440258b5314d20e6411f8b2b0b7e24e40b0803880971244108823f1692012c59540518036234411f815880970974054846c80370144025805d04ca288401c82af13c2006c50a8399177a1e1c50d405d8096014401c82af04ca006c02e8a7b16ba2e141cc8bbd0f0e2dea02ec05100720abc0258265003601740bf8239063e0abc23584390142037c02f846909d6121202ecb1314b22c841cc8bbd0f0e2c6a025c05101d6012c02e811900720abc5e58a4113de28fc1cc880f0f0e28e208cc7d500b9006e01c8239068a0ce4157823b048204640e18287042a000400d841908d50176075804b00720144157805d13be283c5098399101e04cc21c8a0a80bb00e411c833911a229a45a9839900ba08ec08c8129045101761578b2b0b7e24e4014846f00b9012e02880eb043a122c077812f00961f545e58a29148227bc1098a38825f012c01c815911a229a45958b53073216fc008812e826728445048c8d141d04be49c846f118d03ae132805180a204bc0aa80eb029628745bb8b7f02fe046c092824111a503ae58e8b1f01d62962028c05102662f2c3ea8a3a82ab2f7c097413382960146097813302aa01445074155979227ca099c12f0d4e23445a88bc915a104be097813316b62c7453b803902b6002c56f4133829604bc5898011026622ea075c0eb164104ce01c807d01fe0552097c12f026628345e58a3a826704bc0a58158825f04bc09987d5169904ce0ee815e825f04bc0a588d109222cac0af8011065601f41048132825f23440a58b5314d20e64097826e82c301f407f415b97021dc4008827104ee234c61f894681530824012401d86160072026c0f503e2133a01cc039009a01f4054803904121244099c46d06720d1412240c99796266a05ccac3002624c2054c0c902b501de0cf8c528073011403b803900ee02a40ad8077026600e603f834d043a)) (q (ReplayFast.packedGroup 6 0xd6c01a83f9074202cc28486cd0d59008e011806b004f032400b821b00c9008e01e821b043a001405c80050086009c21a8257004600f42198055003e087c10d802d009e0f2418e828d043e086c10e80050032017c176805d07ce04dc37580590166022c064809900d1017e10f85750d9a1ad435c860d057617c202ac027003e087c004821b083e0874002802d00320a4c05c8257086a12bc02f872500ae1b3435a86b90c1a1aa42f882cb00a9017e002804280ab06941b685b6807b008c00f821f0012107c10e8005080a10341fe82b3070200f41bd802705260dd412c8007074212bc09881ff0e9e010c08a8725014500f600f821f0012086c10e841b00de01ac1bd8259011e1b5401e40238012008c2da802307fa101410f807103fa007c004841f043a017c0d781a7043211c426586eb01fa02cc02a808a80bf008c004837b0121008e038805f004501c60fe8009043a00140358bbb012e01641f682d9038a1ba202fc21f0012086c0d98085014900f601e845300bd008e10d821d000a01c40968023017101c600f821f01920834004821b043a009c2e48071086e120403f808d01220f3401e831d0b5a015c366809e80ff07f410281bb000e007c10f8009083e08740b581a7012a023c06d81c30992101c03f80b30c121bac07a80890ce502560fe821f0012086c20f841b063a0fec1e083cb01f6141c04a80a38d9a0202042c21b043a06dc0dc84e709d21722040c0690dd603d42d7407f818607f400480b1015a196c07d4039883e060c05184c8805702cc319401f808a02bc040802b003e087c10e800b00fe00e406c8259010a00140558189181901fe5df807e815701ac055805880ff001c040802b003e086c10e8565063e01fc1a18085817e02ec1c6407f801613d4001808500fe312c3888af68177086c20f821d01ae1dd42644081805602ec00f405b80d600241c6805b0e8602c405e8081030d016e00280f300b502ee035821f043a001405f838d01760dd428f835900b715a402d40bd8012030c0d480b08177159436e8422817308d402140a3843608740db81b909ca138c2e4401f815e028c005804502be2f2c00f40a3806a00ae064802b014500d610f841f043a001403583b300b2020401a40a3843e015c00381bf0d16087c10d80a2815f001c10f821b00ae06fc34586d10147005c36c409f8cc2044432640998b72005c5914097835606a41c64081800a07c402c4069810201a44d28c6912ed01a64bb899f003601a44d68097013e02644d5409f9792032204cc069135a0e6410f848b0d4e03bc08589a0812f1bbc3dc406980fa00ac00d89a30922099403489a8812b069c3654093801a2362045c09702fa2c5c52f89a5031a2cfa044c0990c6502160058af309ea003403f8c5f01b2020e10f807d006d01fe572800b170d00de00b803680f3045c0224075940e10a45084073813a2812033c0a71425018609f8b3080bf017c02ac0551352268c2c0897680ab022c02a405f965e2cec59287d9134901565ed85911665014603e8068808b00a400e800d014500de0648015013d00a60228017008a03240288029148a11d401b8ad880a30224022c045001a05244d7404580a201540068b5500162d7c411882116ae043c1c9801305d214cc1da8321008a02da02ac07d043e0034067813d15a901460068ad4808b0e4c08785a905820a6c2cd8593101e09fa020c0530a7a0d3c0308c868077035c15a400d801a2f7c01d800d007e00e201dc00d001600ec11f803f15e100ee01d800d0016000c022803f160a00e40208054808b003400581008083051412681330562035201dc00d0057002c064400d801a01f401580b500820034015801b008a1b1c0a28bc50502123c138803b04c60dd4033403b8d4e09440998095007501160068073063e0144187801b045209c4022800680a30104006830f00fa006c02f8051028a2f1414081210b5501460068073063e010400d805080e72f1416a807e80bf0104006802b0d4e094412681f5012a01cc0a281c300770c3c03e85ab0076031c079834901d2017a039c00d049a010400d807f063e014611986ff028601e2020c00d0036001c5e282710082019c18f804584da08cc1cc8afa8083003403e821b005603dc00d8bc504e2033400386a7008201cc006403b840a16ac06e81b1012500ae006830f00760d84015403b8192003401d807505062f1201dc083001a0114064830f00fa01440478075004a00ec5e24083801a2f14006802b061e086c1388085001a01cc0648083000d021605e803b025d020e006801b0d4e010618f877104660102039c073178901fe5e28291046d00ae015802480a3006c09040458192003418781f504aa04fc00d804516c608bc4da40458192011432f88df010a2e5a022c0c9001e21f2020cb69173604d4517400d801a014401f8045008203ac041404180fe010410d80830206034c0af8bc902ee28ca020c07f0082020e08b811280ff045c0a489b2808b00fc006804504aa052c00788e2808b03b402840418872051410d8361051203ac1898453008a11ec13180f701060102028c00d027e01441db8271015e043c08b8b7c80a30034028813f00fe02be08b8b6c80ff086c009814900fe045c4da8105078e2d8a03fcb7d17922e9203cc00f11bd0146006808700a101d609f81490026) (q (ReplayFast.packedGroup 6 0xfc5634003805a00040018ae700020f6400080c9000a0502001c021000e0024455801d000601141ca8bd70ed22bb44fb801f002a2bba004c04501920064003839500260044007800900062f5c576801582be05bc068831f1805004e0008007072a015c0df868b0032013c064400f801a00ca005c001001e002c0438002801708ac0058001001f045c58b400b822e004c001892f14b20e540058bdb00d1000e001801700aa003c00a8022802f003c09e8022801f000c006800f00362b92007c003002e017c002800f11b1008e499800d023a247a00dc0c9000a048a001c00100762cba000c001027e006a000c003004e006c0008117136900060a48001000608bc03440018002006e0648003804a04fc014801b008a000c27a8023005e00c448e4003804a00bc0018029125a01b4060892a8053050c012c01b001a009c012802f0135009609e8023005e009c00b894c8047003400dc027005e006c0118aca803700bc01281431231002e00280348007009c00d800300162e540a58b30801704fc0058221000600e2005c003001600a400d8b65043e010c0a780368053002c001802700362d8c0a1893e801700ac01e8003004e006c0058b310142050c499400b807a000c013801b0082002c014812a8083006c0158003008e01640204047807a0d3c029853d0782057c0b78bd101e60e92015c003003600ac4e38149166500ae00180270036053c4e2813f0191000e015800300c6053c034402b8296000e0018027005604fc0068b448057019402d8b26804f009c015801b008e2b9403c8b22808f009c02e4041958a2f2c57c4029843e040c06440278052009c0158211000600b4018806715dd00c600a803d0192087c027810300822f2c495402d80620322014c01b005200b458f802b1626087c1178069002a011c4978103009900b600d8029020e2c742478050804f01e4015819d042200b45e4802709160182015c00d005601ac024804b045e01a4002813d125d0126015800d00360122035c02b00d6003401a406b801a012c015c00d005600f4108802d019202a448c80070732032c3b8406781ca001a031c00300b60092030c31102ae1de2012c01300621a9c012820280b701e400140598036087c021811c807b016400d805b158a016c02c80018036087c0008013164624cc01e806080b7016402d80670036087c000800f01260014006801b00c5019e02c801b043e000401c405b80b2006c10f8001001a047401c405980b21f54033845900b60164013822f022e057c0ae87f30fde07840a881730751019e08b800280cb005c001405980b2005c064801111060054032405980b227cc501804b8d4e012a02cc11700b1019600288fc8073006c17080550071016e353805b01920194022819c80cb045c06440639646017e0a489ba80bb006c041405b80b6087c00d8001188a14da02dc6a700b62b5456187d513ed016e35380790061016600689f680ab00345724037803626c2018cc75000a00c2000c001006d013e00080de8087000407b400580020012016c001008600b400d8b39045e01a4002893b027a2b4a021c001005a006c59c88c900222cb41178069016a04e2016cad3009e00b459c822f00d20094021402d805a013e5968b4108ea29aa016ca6b003631a45a04025800202d2004c0ff000300b404e804f004a00240008b38809f00040128ac500c20004016871100972f2401340098002009400482e7014e2c8a024c03d002624ca021c0131275000600087d5005b00241738043005a2b52021c045001231a452c402d808a009458a804500120b8401682410069009600482c90001002603e82ad022e011458b400180f6002400080251446007403b40258086002600482e70779002600080090f7e1ef44fb83f513c60e545e480b68013000450a82e7077100060068001009227ca000c04b00020094006800913be281c2c0851a809b011450040098012012e006807314010026000800d004a01d4004810703aa019c5034049827e282a021c2e70086043423c40439432006c50b403b958a00ec52e403d824a051c597403b802e31a45914039958e006c5624035801e22ea016cb1705ce2c4a015c02b178a09c4590877114b100ae0158265163900ae00d839d1629009e5678027002e004c594893706c2086c015830f166a2cf41648a0f045e040c034402b801e09044624027827e2d1a011c13f0329007e25a804b02bd001607b841b004611ac00f8005017e00f2002c01f0046107c002841b004e01ac15882a900b203c4232802b068603e426681c3071a132421887448057086c20f821d08361194263842f0e25009e00f80230836305c01385550845009e00485da803f00ac0038023003e087420d86eb004e00d4034863f01c200e4073802c8073107c026821f043a106c0c281ed08ca0b4415a83e50c1618da016c41f099d009e003802308b2007c016801902fa00e4024806b004d00e610e821f01660d7c375841b00d203840e786328057001c011801f043e08740fe8205037600e437583b300d203d4070803b06be00aa01dc21f043a010c1f2803b00ad010e10f860b010100e60618039007b15a4004805b0e8e0452013c21f043a0d7c05985ef0ce6018c0f083f10a99008e00f8023017e0314013806b043e107c10e800508362eec02c82d907da) (ReplayFast.packedGroup 0 0x181170001000e022800b0003000c00680010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20931 : (runProg 6 (evenMask 217) (s20931,get4 s20931 0) p20931).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [63] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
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
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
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
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h29 h37 h50 h51 h53 h57 h66 h67 h74 h77 h82 h83 h85 h89 h100 h101 h114 h115 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u36 := (R u100 Z1818 100)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u33 := (R u49 (R u37 (R u1 Z1678 1) 37) 49)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u202 := (R u177 Z3773 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u201 := (R u202 Z3326 202)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u22 := (R (R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u29 29) u53 53) u149 149)
  have u23 := (R (R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u29 29) u53 53) u149 149)
  have u86 := (R u22 Z1095 22)
  have u87 := (R u23 Z1148 23)
  have u24 := (R u32 (R u23 (R u22 Z1203 22) 23) 32)
  have u129 := (R Z3325 u201 201)
  have u2 := (R (R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33) u129 129)
  have good : Claims4 f s20931 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),(R Z6378 u82 82),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1646 96),(R (R Z7321 u83 83) u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u112 Z2475 112),(R Z4078 u29 29)⟩,⟨⟨(R u74 Z489 74),Z6746,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1962,(R Z7446 u77 77),Z1962,Z1962⟩,Z2890,(R Z4518 u29 29)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6923,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z2159 u10 10),(R Z7548 u82 82),(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R Z3153 u127 127),(R (R Z5147 u29 29) u127 127)⟩,⟨⟨Z1385,(R Z7076 u77 77),Z1385,Z1385⟩,⟨(R u112 (R u100 Z2285 100) 112),(R Z7729 u89 89),(R u112 (R u100 Z2285 100) 112),(R u112 (R u100 Z2285 100) 112)⟩,Z3572,(R Z5837 u127 127)⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z6493 u89 89),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z1712,(R Z7352 u89 89),Z1712,Z1712⟩,(R u113 Z2519 113),Z4182⟩,⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),(R Z6790 u77 77),(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨(R u37 Z1991 37),(R Z7472 u77 77),(R u37 Z1991 37),(R u37 Z1991 37)⟩,(R (R (R Z2968 u50 50) u57 57) u186 186),Z4630⟩,⟨⟨Z993,(R Z6952 u82 82),Z993,Z993⟩,⟨Z2191,(R (R Z7587 u83 83) u89 89),Z2191,Z2191⟩,Z3191,(R Z5362 u127 127)⟩,⟨⟨(R u32 Z1430 32),(R Z7097 u83 83),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R Z2343 u77 77) u101 101),Z7837,(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,Z3762,Z6084⟩⟩,⟨⟨⟨(R Z295 u66 66),Z6636,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u100 Z1848 100),Z7397,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z2748,Z4266⟩,⟨⟨(R u74 Z595 74),(R Z6812 u83 83),(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u48 Z2032 48),(R (R (R Z7490 u82 82) u83 83) u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R (R (R Z3023 u51 51) u57 57) u187 187),(R Z4718 u127 127)⟩,⟨⟨(R u22 (R u21 Z1104 21) 22),(R Z6985 u89 89),(R u22 (R u21 Z1104 21) 22),(R u22 (R u21 Z1104 21) 22)⟩,⟨Z2224,(R Z7617 u83 83),Z2224,Z2224⟩,(R u112 (R u96 Z3310 96) 112),(R Z5697 u127 127)⟩,⟨⟨(R (R Z1516 u77 77) u85 85),Z7134,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,(R u112 Z2375 112),Z3874,Z6276⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u87 87),Z6712,(R (R Z352 u67 67) u87 87),(R (R Z352 u67 67) u87 87)⟩,⟨(R u100 Z1868 100),(R (R Z7417 u77 77) u83 83),(R u100 Z1868 100),(R u100 Z1868 100)⟩,(R u23 Z2807 23),Z4452⟩,⟨⟨Z735,Z6864,Z735,Z735⟩,⟨Z2083,(R (R Z7520 u82 82) u89 89),Z2083,Z2083⟩,Z3081,(R Z5001 u127 127)⟩,⟨⟨Z1307,Z7027,Z1307,Z1307⟩,⟨Z2240,(R Z7698 u89 89),Z2240,Z2240⟩,Z3439,(R Z5744 u29 29)⟩,⟨⟨(R u32 (R u23 Z1577 23) 32),(R (R Z7296 u77 77) u89 89),(R u32 (R u23 Z1577 23) 32),(R u32 (R u23 Z1577 23) 32)⟩,(R u48 Z2411 48),Z3986,(R Z6332 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6388 u82 82),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1650 96),(R Z7326 u83 83),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u112 Z2479 112),Z4100⟩,⟨⟨(R u74 Z498 74),Z6769,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1969,(R Z7450 u77 77),Z1969,Z1969⟩,(R u113 Z2924 113),(R Z4534 u29 29)⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6935 u77 77) u89 89),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z2167,(R Z7558 u82 82),Z2167,Z2167⟩,(R Z3157 u127 127),Z5241⟩,⟨⟨(R Z1409 u89 89),(R Z7081 u77 77),(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u37 Z2300 37),Z7753,(R u37 Z2300 37),(R u37 Z2300 37)⟩,Z3617,Z5943⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z6520 u89 89),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1763 u66 66) u114 114),Z7360,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,(R (R (R (R Z2649 u36 36) u50 50) u51 51) u180 180),(R Z4212 u29 29)⟩,⟨⟨Z550,(R (R Z6795 u82 82) u89 89),Z550,Z550⟩,⟨Z2013,(R Z7477 u77 77),Z2013,Z2013⟩,Z2985,Z4656⟩,⟨⟨(R Z1014 u24 24),(R Z6956 u82 82),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z2199,(R Z7594 u83 83),Z2199,Z2199⟩,Z3222,(R Z5396 u127 127)⟩,⟨⟨(R u96 Z1444 96),(R Z7103 u83 83),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R Z2347 u77 77) u101 101),Z7851,(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,Z3827,Z6100⟩⟩,⟨⟨⟨Z300,Z6656,Z300,Z300⟩,⟨(R u100 Z1853 100),(R (R Z7402 u77 77) u82 82),(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z2763,Z4290⟩,⟨⟨Z622,(R Z6817 u83 83),Z622,Z622⟩,⟨(R u48 Z2045 48),(R (R Z7495 u82 82) u83 83),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R (R Z3047 u115 115) u127 127),(R Z4773 u29 29)⟩,⟨⟨(R u23 (R u21 Z1160 21) 23),(R Z6990 u89 89),(R u23 (R u21 Z1160 21) 23),(R u23 (R u21 Z1160 21) 23)⟩,⟨Z2228,(R Z7625 u83 83),Z2228,Z2228⟩,Z3337,(R Z5706 u127 127)⟩,⟨⟨(R u32 Z1531 32),Z7143,(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2385 112),Z3878,Z6288⟩⟩,⟨⟨⟨(R Z379 u24 24),Z6721,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R (R (R u37 (R Z1892 u33 33) 37) u53 53) u165 165),(R (R Z7421 u77 77) u83 83),(R (R (R u37 (R Z1892 u33 33) 37) u53 53) u165 165),(R (R (R u37 (R Z1892 u33 33) 37) u53 53) u165 165)⟩,(R (R (R Z2838 u87 87) u115 115) u127 127),(R Z4470 u29 29)⟩,⟨⟨Z740,Z6870,Z740,Z740⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z7526 u82 82),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,Z3094,(R Z5035 u127 127)⟩,⟨⟨Z1316,(R Z7054 u82 82),Z1316,Z1316⟩,⟨(R u48 Z2248 48),(R Z7704 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3456,(R (R Z5749 u29 29) u127 127)⟩,⟨⟨(R u32 (R u23 Z1581 23) 32),(R Z7301 u77 77),(R u32 (R u23 Z1581 23) 32),(R u32 (R u23 Z1581 23) 32)⟩,(R u112 Z2432 112),Z4014,(R Z6342 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),(R Z6412 u83 83),(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R u96 Z1654 96),(R Z7330 u83 83),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u112 Z2483 112),Z4110⟩,⟨⟨(R u74 (R Z509 u66 66) 74),(R (R Z6780 u77 77) u83 83),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R Z1974 u101 101),(R Z7455 u77 77),(R Z1974 u101 101),(R Z1974 u101 101)⟩,(R u113 Z2936 113),(R Z4546 u29 29)⟩,⟨⟨(R u22 Z894 22),(R Z6941 u77 77),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R u74 Z2172 74),(R Z7566 u82 82),(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3176,(R Z5259 u29 29)⟩,⟨⟨Z1413,(R Z7086 u82 82),Z1413,Z1413⟩,⟨(R u37 Z2310 37),Z7778,(R u37 Z2310 37),(R u37 Z2310 37)⟩,Z3672,Z6026⟩⟩,⟨⟨⟨(R u22 Z261 22),Z6548,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R (R (R (R (R Z1788 u3 3) u33 33) u36 36) u51 51) u163 163),Z7379,(R (R (R (R (R Z1788 u3 3) u33 33) u36 36) u51 51) u163 163),(R (R (R (R (R Z1788 u3 3) u33 33) u36 36) u51 51) u163 163)⟩,Z2672,Z4230⟩,⟨⟨(R Z562 u67 67),(R Z6801 u82 82),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z2023,(R Z7481 u77 77),Z2023,Z2023⟩,(R Z2996 u114 114),Z4682⟩,⟨⟨(R (R Z1037 u82 82) u83 83),(R Z6961 u83 83),(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨Z2205,(R Z7600 u83 83),Z2205,Z2205⟩,Z3236,(R Z5624 u127 127)⟩,⟨⟨(R u96 Z1451 96),(R Z7119 u89 89),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2351 48),Z3831,Z6152⟩⟩,⟨⟨⟨(R u23 Z320 23),Z6680,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u100 Z1858 100),(R (R Z7407 u77 77) u82 82),(R u100 Z1858 100),(R u100 Z1858 100)⟩,(R (R Z2782 u86 86) u114 114),Z4302⟩,⟨⟨Z680,(R Z6834 u89 89),Z680,Z680⟩,⟨(R u112 Z2064 112),(R (R Z7499 u82 82) u83 83),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3052,(R Z4857 u29 29)⟩,⟨⟨(R (R u23 Z1173 23) u24 24),Z6999,(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨Z2232,(R Z7630 u83 83),Z2232,Z2232⟩,Z3395,(R Z5723 u29 29)⟩,⟨⟨(R u32 Z1535 32),Z7157,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2389 112),Z3882,(R (R Z6306 u77 77) u89 89)⟩⟩,⟨⟨⟨Z392,(R Z6733 u77 77),Z392,Z392⟩,⟨Z1924,(R (R Z7437 u77 77) u89 89),Z1924,Z1924⟩,(R Z2862 u24 24),Z4490⟩,⟨⟨Z767,(R Z6888 u83 83),Z767,Z767⟩,⟨Z2131,(R Z7532 u82 82),Z2131,Z2131⟩,Z3103,(R Z5127 u29 29)⟩,⟨⟨Z1362,Z7066,Z1362,Z1362⟩,⟨(R u48 Z2261 48),(R Z7716 u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3464,Z5792⟩,⟨⟨(R u96 Z1604 96),(R Z7306 u77 77),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u48 Z2458 48),Z4032,(R (R Z6350 u82 82) u83 83)⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z6436 u83 83),Z141,Z141⟩,⟨(R u96 Z1658 96),(R Z7346 u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u113 Z2515 113),(R Z4146 u29 29)⟩,⟨⟨Z518,(R Z6786 u77 77),Z518,Z518⟩,⟨Z1987,(R Z7468 u77 77),Z1987,Z1987⟩,Z2959,Z4614⟩,⟨⟨(R u23 Z941 23),(R (R Z6946 u82 82) u83 83),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u74 Z2181 74),(R (R Z7582 u83 83) u89 89),(R u74 Z2181 74),(R u74 Z2181 74)⟩,Z3182,(R Z5264 u29 29)⟩,⟨⟨(R u32 Z1420 32),(R Z7092 u82 82),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u37 Z2315 37),Z7792,(R u37 Z2315 37),(R u37 Z2315 37)⟩,Z3758,(R Z6048 u82 82)⟩⟩,⟨⟨⟨Z275,Z6584,Z275,Z275⟩,⟨(R (R Z1817 u67 67) u115 115),Z7390,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,(R u113 Z2708 113),Z4242⟩,⟨⟨(R Z588 u10 10),(R Z6805 u82 82),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R Z2027 u101 101),(R Z7485 u77 77),(R Z2027 u101 101),(R Z2027 u101 101)⟩,Z3005,Z4700⟩,⟨⟨(R Z1041 u82 82),(R Z6969 u83 83),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z2217,(R Z7604 u83 83),Z2217,Z2217⟩,(R u48 (R u32 Z3283 32) 48),(R (R Z5662 u29 29) u127 127)⟩,⟨⟨(R u96 Z1458 96),(R Z7126 u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2361 48),Z3861,(R Z6244 u83 83)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u87 87),Z6692,(R (R Z347 u67 67) u87 87),(R (R Z347 u67 67) u87 87)⟩,⟨(R u100 Z1864 100),(R (R (R Z7412 u77 77) u83 83) u89 89),(R u100 Z1864 100),(R u100 Z1864 100)⟩,Z2787,Z4434⟩,⟨⟨(R u74 Z714 74),Z6839,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u112 Z2071 112),(R (R Z7515 u82 82) u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3075,Z4924⟩,⟨⟨(R (R (R (R Z1275 u9 9) u17 17) u29 29) u153 153),Z7006,(R (R (R (R Z1275 u9 9) u17 17) u29 29) u153 153),(R (R (R (R Z1275 u9 9) u17 17) u29 29) u153 153)⟩,⟨Z2236,(R Z7691 u89 89),Z2236,Z2236⟩,Z3433,(R Z5732 u29 29)⟩,⟨⟨(R u96 Z1557 96),Z7169,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u48 Z2405 48),Z3886,(R Z6324 u77 77)⟩⟩,⟨⟨⟨Z405,Z6738,Z405,Z405⟩,⟨(R u37 Z1932 37),(R (R Z7441 u77 77) u89 89),(R u37 Z1932 37),(R u37 Z1932 37)⟩,Z2867,Z4502⟩,⟨⟨(R Z773 u77 77),Z6898,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z2136,(R Z7537 u82 82),Z2136,Z2136⟩,(R (R (R (R Z3130 u29 29) u53 53) u57 57) u189 189),(R Z5143 u29 29)⟩,⟨⟨Z1375,(R (R Z7071 u77 77) u89 89),Z1375,Z1375⟩,⟨(R u112 Z2275 112),(R Z7721 u89 89),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3515,(R Z5816 u127 127)⟩,⟨⟨(R u32 (R Z1642 u24 24) 32),(R Z7313 u82 82),(R u32 (R Z1642 u24 24) 32),(R u32 (R Z1642 u24 24) 32)⟩,(R u48 Z2471 48),Z4054,(R Z6363 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),(R Z6383 u82 82),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z1647 96),(R Z7322 u83 83),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R u112 Z2476 112),(R Z4080 u29 29)⟩,⟨⟨(R u74 Z492 74),(R Z6765 u82 82),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1963,(R Z7447 u77 77),Z1963,Z1963⟩,Z2891,(R Z4522 u29 29)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6927,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z2162 u10 10),(R Z7549 u82 82),(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R Z3154 u127 127),(R Z5197 u29 29)⟩,⟨⟨Z1396,(R Z7078 u77 77),Z1396,Z1396⟩,⟨(R u112 (R u100 Z2286 100) 112),(R Z7730 u89 89),(R u112 (R u100 Z2286 100) 112),(R u112 (R u100 Z2286 100) 112)⟩,Z3614,(R Z5871 u127 127)⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z6495 u89 89),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u2 Z1730 2),Z7353,(R u2 Z1730 2),(R u2 Z1730 2)⟩,(R (R (R u113 Z2521 113) u114 114) u115 115),Z4202⟩,⟨⟨Z544,(R Z6791 u77 77),Z544,Z544⟩,⟨(R u37 Z1993 37),(R Z7474 u77 77),(R u37 Z1993 37),(R u37 Z1993 37)⟩,(R (R (R Z2970 u50 50) u57 57) u186 186),Z4634⟩,⟨⟨Z997,(R Z6953 u82 82),Z997,Z997⟩,⟨Z2192,(R Z7588 u83 83),Z2192,Z2192⟩,Z3207,(R Z5368 u29 29)⟩,⟨⟨(R u32 Z1431 32),(R Z7098 u83 83),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2344 u77 77),Z7838,(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3763,Z6088⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),Z6640,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,⟨(R u100 Z1850 100),(R (R (R Z7398 u77 77) u82 82) u83 83),(R u100 Z1850 100),(R u100 Z1850 100)⟩,(R u22 Z2749 22),(R Z4270 u29 29)⟩,⟨⟨Z599,(R Z6814 u83 83),Z599,Z599⟩,⟨(R u48 Z2038 48),(R (R Z7491 u82 82) u83 83),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3029,(R Z4726 u127 127)⟩,⟨⟨(R u22 (R u21 Z1105 21) 22),(R Z6986 u89 89),(R u22 (R u21 Z1105 21) 22),(R u22 (R u21 Z1105 21) 22)⟩,⟨Z2225,(R Z7619 u83 83),Z2225,Z2225⟩,Z3331,Z5702⟩,⟨⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z7138,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,(R u112 Z2376 112),Z3875,Z6280⟩⟩,⟨⟨⟨(R Z374 u24 24),Z6713,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u100 Z1869 100),(R (R Z7418 u77 77) u83 83),(R u100 Z1869 100),(R u100 Z1869 100)⟩,(R (R Z2834 u115 115) u127 127),Z4454⟩,⟨⟨Z736,Z6865,Z736,Z736⟩,⟨Z2084,(R (R Z7521 u82 82) u89 89),Z2084,Z2084⟩,Z3087,(R Z5007 u29 29)⟩,⟨⟨Z1309,Z7028,Z1309,Z1309⟩,⟨Z2241,(R Z7700 u89 89),Z2241,Z2241⟩,Z3451,(R Z5745 u29 29)⟩,⟨⟨(R u32 Z1578 32),(R Z7297 u77 77),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2428 112),Z3998,(R Z6334 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R Z6398 u82 82),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u96 Z1651 96),(R Z7327 u83 83),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u112 Z2480 112),Z4102⟩,⟨⟨(R u74 Z501 74),Z6776,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1970,(R Z7451 u77 77),Z1970,Z1970⟩,(R u113 Z2927 113),(R Z4536 u29 29)⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6936 u77 77),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u74 Z2169 74),(R Z7560 u82 82),(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3158,(R Z5247 u29 29)⟩,⟨⟨(R (R Z1410 u83 83) u89 89),(R (R Z7082 u82 82) u83 83),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2302,Z7761,Z2302,Z2302⟩,Z3618,(R Z5970 u77 77)⟩⟩,⟨⟨⟨(R (R (R Z244 u77 77) u85 85) u101 101),(R Z6525 u89 89),(R (R (R Z244 u77 77) u85 85) u101 101),(R (R (R Z244 u77 77) u85 85) u101 101)⟩,⟨Z1765,Z7363,Z1765,Z1765⟩,(R (R (R (R Z2651 u36 36) u50 50) u51 51) u180 180),Z4218⟩,⟨⟨Z557,(R Z6796 u82 82),Z557,Z557⟩,⟨Z2020,(R Z7478 u77 77),Z2020,Z2020⟩,Z2988,Z4674⟩,⟨⟨(R Z1015 u24 24),(R Z6957 u82 82),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z2201,(R Z7595 u83 83),Z2201,Z2201⟩,Z3232,Z5592⟩,⟨⟨(R u96 Z1445 96),(R Z7104 u83 83),(R u96 Z1445 96),(R u96 Z1445 96)⟩,Z2348,Z3828,Z6108⟩⟩,⟨⟨⟨(R u23 Z308 23),Z6660,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u100 Z1854 100),(R (R Z7404 u77 77) u82 82),(R u100 Z1854 100),(R u100 Z1854 100)⟩,Z2768,Z4294⟩,⟨⟨(R (R (R (R Z643 u5 5) u9 9) u29 29) u141 141),(R Z6829 u89 89),(R (R (R (R Z643 u5 5) u9 9) u29 29) u141 141),(R (R (R (R Z643 u5 5) u9 9) u29 29) u141 141)⟩,⟨(R u48 Z2050 48),(R (R Z7496 u82 82) u83 83),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z3049 u115 115),(R Z4827 u29 29)⟩,⟨⟨(R u23 (R u21 Z1161 21) 23),Z6992,(R u23 (R u21 Z1161 21) 23),(R u23 (R u21 Z1161 21) 23)⟩,⟨Z2229,(R Z7627 u83 83),Z2229,Z2229⟩,Z3339,(R Z5707 u127 127)⟩,⟨⟨(R u32 Z1532 32),Z7154,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2386 112),Z3879,Z6292⟩⟩,⟨⟨⟨Z380,Z6722,Z380,Z380⟩,⟨(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165),(R (R Z7422 u77 77) u83 83),(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1894 u5 5) u33 33) 37) u53 53) u165 165)⟩,(R (R (R Z2839 u87 87) u115 115) u127 127),Z4478⟩,⟨⟨Z747,Z6872,Z747,Z747⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z7527 u82 82),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,Z3098,(R Z5062 u29 29)⟩,⟨⟨(R u74 Z1349 74),(R Z7055 u83 83),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u48 Z2249 48),(R Z7712 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3460,(R Z5750 u29 29)⟩,⟨⟨(R u32 Z1582 32),(R Z7303 u77 77),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2434 112),Z4018,(R Z6346 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),(R Z6415 u83 83),(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R u96 Z1655 96),(R Z7331 u83 83),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u112 Z2484 112),(R Z4118 u127 127)⟩,⟨⟨(R u74 (R Z510 u66 66) 74),(R (R Z6782 u77 77) u89 89),(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨Z1976,(R Z7456 u77 77),Z1976,Z1976⟩,(R Z2942 u89 89),(R (R Z4550 u29 29) u127 127)⟩,⟨⟨(R u22 (R u2 Z895 2) 22),(R Z6942 u77 77),(R u22 (R u2 Z895 2) 22),(R u22 (R u2 Z895 2) 22)⟩,⟨(R u74 Z2177 74),(R (R Z7578 u83 83) u89 89),(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3179,(R Z5261 u29 29)⟩,⟨⟨(R u32 Z1414 32),(R Z7088 u82 82),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u37 Z2312 37),Z7781,(R u37 Z2312 37),(R u37 Z2312 37)⟩,Z3675,Z6028⟩⟩,⟨⟨⟨Z262,Z6552,Z262,Z262⟩,⟨(R (R (R (R (R Z1789 u3 3) u33 33) u36 36) u51 51) u163 163),Z7380,(R (R (R (R (R Z1789 u3 3) u33 33) u36 36) u51 51) u163 163),(R (R (R (R (R Z1789 u3 3) u33 33) u36 36) u51 51) u163 163)⟩,(R u100 Z2673 100),Z4232⟩,⟨⟨(R Z564 u67 67),(R Z6802 u82 82),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R Z2024 u101 101),(R Z7482 u77 77),(R Z2024 u101 101),(R Z2024 u101 101)⟩,(R Z2997 u114 114),(R Z4690 u127 127)⟩,⟨⟨(R (R Z1038 u82 82) u83 83),(R Z6962 u83 83),(R (R Z1038 u82 82) u83 83),(R (R Z1038 u82 82) u83 83)⟩,⟨Z2206,(R Z7601 u83 83),Z2206,Z2206⟩,Z3264,(R Z5658 u29 29)⟩,⟨⟨(R u96 Z1452 96),(R Z7121 u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2352 48),Z3832,Z6156⟩⟩,⟨⟨⟨Z328,Z6684,Z328,Z328⟩,⟨(R u100 Z1859 100),(R (R Z7408 u77 77) u82 82),(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R (R Z2783 u86 86) u114 114),(R Z4310 u127 127)⟩,⟨⟨(R Z694 u10 10),(R Z6835 u89 89),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u112 Z2065 112),(R (R Z7500 u82 82) u83 83),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3054,(R (R Z4858 u29 29) u127 127)⟩,⟨⟨(R u96 Z1244 96),Z7003,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2233,(R Z7632 u83 83),Z2233,Z2233⟩,Z3397,(R Z5727 u29 29)⟩,⟨⟨(R u96 Z1546 96),Z7163,(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u112 Z2390 112),Z3883,(R Z6310 u77 77)⟩⟩,⟨⟨⟨Z400,(R Z6734 u82 82),Z400,Z400⟩,⟨(R u37 Z1927 37),(R (R Z7438 u77 77) u89 89),(R u37 Z1927 37),(R u37 Z1927 37)⟩,(R Z2864 u24 24),Z4492⟩,⟨⟨Z768,(R Z6890 u89 89),Z768,Z768⟩,⟨Z2133,(R Z7534 u82 82),Z2133,Z2133⟩,Z3104,(R Z5137 u127 127)⟩,⟨⟨Z1363,Z7067,Z1363,Z1363⟩,⟨(R u112 Z2269 112),(R Z7717 u89 89),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3465,Z5794⟩,⟨⟨(R u32 Z1627 32),(R (R Z7307 u82 82) u83 83),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u48 Z2461 48),Z4034,(R (R Z6351 u82 82) u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),(R Z6441 u83 83),(R u2 Z152 2),(R u2 Z152 2)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7348 u89 89),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2516 113),(R Z4148 u29 29)⟩,⟨⟨Z519,(R Z6787 u77 77),Z519,Z519⟩,⟨(R u37 Z1988 37),(R Z7469 u77 77),(R u37 Z1988 37),(R u37 Z1988 37)⟩,Z2962,(R Z4618 u127 127)⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R Z6948 u82 82) u89 89),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R u74 Z2182 74),(R (R Z7583 u83 83) u89 89),(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3184,(R Z5265 u29 29)⟩,⟨⟨(R u32 Z1424 32),(R Z7093 u82 82),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2327,Z7795,Z2327,Z2327⟩,Z3759,Z6062⟩⟩,⟨⟨⟨Z282,Z6588,Z282,Z282⟩,⟨(R u100 Z1845 100),Z7393,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u113 Z2712 113),Z4246⟩,⟨⟨Z590,(R (R Z6807 u83 83) u89 89),Z590,Z590⟩,⟨Z2028,(R Z7486 u77 77),Z2028,Z2028⟩,Z3006,(R Z4706 u127 127)⟩,⟨⟨(R u22 (R u21 Z1100 21) 22),(R Z6970 u83 83),(R u22 (R u21 Z1100 21) 22),(R u22 (R u21 Z1100 21) 22)⟩,⟨Z2218,(R Z7613 u83 83),Z2218,Z2218⟩,(R u48 (R u32 Z3284 32) 48),(R Z5679 u127 127)⟩,⟨⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z7128,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,(R u48 Z2362 48),Z3863,(R Z6252 u89 89)⟩⟩,⟨⟨⟨(R Z348 u67 67),Z6696,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u100 Z1865 100),(R (R Z7413 u77 77) u83 83),(R u100 Z1865 100),(R u100 Z1865 100)⟩,Z2795,Z4438⟩,⟨⟨(R u74 Z715 74),Z6846,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u112 (R u100 Z2073 100) 112),(R (R Z7516 u82 82) u89 89),(R u112 (R u100 Z2073 100) 112),(R u112 (R u100 Z2073 100) 112)⟩,Z3077,(R Z4926 u29 29)⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z7007,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨Z2237,(R Z7693 u89 89),Z2237,Z2237⟩,Z3434,(R Z5733 u29 29)⟩,⟨⟨(R u96 Z1558 96),Z7172,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u48 Z2407 48),Z3974,(R Z6326 u77 77)⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),Z6741,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u37 Z1934 37),(R (R Z7442 u77 77) u89 89),(R u37 Z1934 37),(R u37 Z1934 37)⟩,Z2869,Z4506⟩,⟨⟨(R Z774 u77 77),Z6899,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z2139,(R Z7538 u82 82),Z2139,Z2139⟩,(R (R (R (R Z3131 u29 29) u53 53) u57 57) u189 189),(R Z5144 u29 29)⟩,⟨⟨Z1376,(R Z7072 u77 77),Z1376,Z1376⟩,⟨(R u112 (R u100 Z2279 100) 112),(R Z7725 u89 89),(R u112 (R u100 Z2279 100) 112),(R u112 (R u100 Z2279 100) 112)⟩,Z3536,Z5832⟩,⟨⟨(R u96 Z1643 96),(R Z7315 u82 82),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 Z2472 112),Z4058,(R Z6365 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),(R Z6384 u82 82),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z1648 96),(R Z7323 u83 83),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u112 Z2477 112),Z4090⟩,⟨⟨(R u74 Z495 74),(R Z6766 u83 83),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1967,(R Z7448 u77 77),Z1967,Z1967⟩,Z2892,(R Z4526 u29 29)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6930,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z2164,(R Z7550 u82 82),Z2164,Z2164⟩,(R Z3155 u127 127),Z5235⟩,⟨⟨(R (R Z1407 u83 83) u89 89),(R Z7079 u77 77),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R u112 Z2287 112),(R Z7732 u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3615,(R Z5895 u77 77)⟩⟩,⟨⟨⟨(R u100 Z187 100),(R Z6508 u89 89),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R (R (R (R Z1733 u33 33) u36 36) u50 50) u162 162),Z7355,(R (R (R (R Z1733 u33 33) u36 36) u50 50) u162 162),(R (R (R (R Z1733 u33 33) u36 36) u50 50) u162 162)⟩,Z2628,Z4206⟩,⟨⟨Z545,(R Z6792 u77 77),Z545,Z545⟩,⟨Z2009,(R Z7475 u77 77),Z2009,Z2009⟩,(R (R (R Z2971 u50 50) u57 57) u186 186),Z4638⟩,⟨⟨Z999,(R Z6954 u82 82),Z999,Z999⟩,⟨Z2197,(R Z7590 u83 83),Z2197,Z2197⟩,Z3208,(R Z5371 u29 29)⟩,⟨⟨(R u32 Z1432 32),(R Z7100 u83 83),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R (R Z2345 u77 77) u101 101),Z7847,(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,Z3764,Z6090⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),Z6650,(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,⟨(R u100 Z1851 100),(R (R (R Z7400 u77 77) u82 82) u89 89),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u22 Z2750 22),Z4278⟩,⟨⟨(R u74 Z606 74),(R Z6815 u83 83),(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u48 Z2039 48),(R (R Z7492 u82 82) u83 83),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3035,(R Z4730 u127 127)⟩,⟨⟨(R u22 Z1114 22),(R Z6987 u89 89),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2226,(R Z7623 u83 83),Z2226,Z2226⟩,Z3333,(R Z5704 u127 127)⟩,⟨⟨(R (R (R Z1518 u77 77) u85 85) u89 89),Z7140,(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,(R u112 Z2377 112),Z3876,Z6285⟩⟩,⟨⟨⟨(R Z377 u24 24),(R Z6717 u82 82),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u100 Z1870 100),(R (R Z7419 u77 77) u83 83),(R u100 Z1870 100),(R u100 Z1870 100)⟩,(R (R (R Z2835 u87 87) u115 115) u127 127),Z4462⟩,⟨⟨Z737,Z6866,Z737,Z737⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z7522 u82 82),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,Z3088,(R Z5010 u29 29)⟩,⟨⟨Z1312,Z7030,Z1312,Z1312⟩,⟨Z2242,(R Z7701 u89 89),Z2242,Z2242⟩,Z3452,(R (R Z5746 u29 29) u127 127)⟩,⟨⟨(R u32 Z1579 32),(R Z7298 u77 77),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u112 Z2429 112),Z4002,(R Z6336 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),(R Z6400 u82 82),(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R u96 Z1652 96),(R Z7328 u83 83),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u112 Z2481 112),Z4104⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z6777,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R Z1971 u101 101),(R Z7452 u77 77),(R Z1971 u101 101),(R Z1971 u101 101)⟩,(R u113 Z2930 113),(R Z4538 u29 29)⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6939 u77 77),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z2170,(R Z7562 u82 82),Z2170,Z2170⟩,Z3163,Z5252⟩,⟨⟨(R Z1411 u83 83),(R (R Z7084 u82 82) u89 89),(R Z1411 u83 83),(R Z1411 u83 83)⟩,⟨Z2305,Z7764,Z2305,Z2305⟩,Z3619,Z6012⟩⟩,⟨⟨⟨Z247,(R Z6528 u89 89),Z247,Z247⟩,⟨(R (R (R (R Z1786 u33 33) u36 36) u51 51) u163 163),Z7368,(R (R (R (R Z1786 u33 33) u36 36) u51 51) u163 163),(R (R (R (R Z1786 u33 33) u36 36) u51 51) u163 163)⟩,(R (R (R (R Z2652 u36 36) u50 50) u51 51) u180 180),Z4222⟩,⟨⟨(R Z559 u67 67),(R Z6797 u82 82),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z2021,(R Z7479 u77 77),Z2021,Z2021⟩,Z2991,Z4676⟩,⟨⟨Z1035,(R Z6958 u82 82),Z1035,Z1035⟩,⟨Z2203,(R Z7596 u83 83),Z2203,Z2203⟩,Z3234,(R Z5597 u127 127)⟩,⟨⟨(R u96 Z1446 96),(R Z7106 u83 83),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2349 48),Z3829,(R Z6120 u83 83)⟩⟩,⟨⟨⟨Z309,Z6670,Z309,Z309⟩,⟨(R u100 Z1856 100),(R (R Z7405 u77 77) u82 82),(R u100 Z1856 100),(R u100 Z1856 100)⟩,Z2774,Z4296⟩,⟨⟨(R (R (R (R Z644 u5 5) u9 9) u29 29) u141 141),(R Z6832 u89 89),(R (R (R (R Z644 u5 5) u9 9) u29 29) u141 141),(R (R (R (R Z644 u5 5) u9 9) u29 29) u141 141)⟩,⟨(R u112 Z2058 112),(R (R Z7497 u82 82) u83 83),(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R (R Z3050 u115 115) u127 127),(R Z4848 u127 127)⟩,⟨⟨(R u23 (R u21 Z1163 21) 23),Z6996,(R u23 (R u21 Z1163 21) 23),(R u23 (R u21 Z1163 21) 23)⟩,⟨Z2230,(R Z7628 u83 83),Z2230,Z2230⟩,Z3392,(R Z5720 u29 29)⟩,⟨⟨(R u32 (R u22 Z1533 22) 32),Z7155,(R u32 (R u22 Z1533 22) 32),(R u32 (R u22 Z1533 22) 32)⟩,(R u112 Z2387 112),Z3880,(R (R Z6294 u77 77) u82 82)⟩⟩,⟨⟨⟨Z383,Z6724,Z383,Z383⟩,⟨(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165),(R (R Z7434 u77 77) u89 89),(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1896 u5 5) u33 33) 37) u53 53) u165 165)⟩,Z2840,Z4482⟩,⟨⟨Z748,Z6878,Z748,Z748⟩,⟨Z2110,(R Z7529 u82 82),Z2110,Z2110⟩,Z3099,(R Z5077 u29 29)⟩,⟨⟨(R (R Z1355 u82 82) u89 89),Z7058,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u48 Z2254 48),(R Z7713 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3462,(R (R Z5751 u29 29) u127 127)⟩,⟨⟨(R u96 Z1599 96),(R Z7304 u77 77),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2436 112),Z4026,(R Z6348 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),(R Z6428 u83 83),(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R u96 Z1656 96),(R Z7343 u89 89),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R u112 Z2485 112),Z4122⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R Z6783 u77 77),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1977,(R Z7458 u77 77),Z1977,Z1977⟩,Z2946,Z4590⟩,⟨⟨(R u2 Z897 2),(R Z6943 u77 77),(R u2 Z897 2),(R u2 Z897 2)⟩,⟨(R u74 Z2178 74),(R (R Z7579 u83 83) u89 89),(R u74 Z2178 74),(R u74 Z2178 74)⟩,Z3180,(R Z5262 u29 29)⟩,⟨⟨(R u32 Z1418 32),(R Z7090 u82 82),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u37 Z2313 37),Z7787,(R u37 Z2313 37),(R u37 Z2313 37)⟩,Z3708,(R Z6042 u77 77)⟩⟩,⟨⟨⟨(R u22 Z263 22),Z6568,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),Z7381,(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,(R u100 Z2674 100),Z4234⟩,⟨⟨Z565,(R Z6803 u82 82),Z565,Z565⟩,⟨(R Z2025 u101 101),(R Z7483 u77 77),(R Z2025 u101 101),(R Z2025 u101 101)⟩,(R Z2998 u114 114),Z4696⟩,⟨⟨(R (R Z1039 u82 82) u83 83),(R Z6966 u83 83),(R (R Z1039 u82 82) u83 83),(R (R Z1039 u82 82) u83 83)⟩,⟨Z2209,(R Z7602 u83 83),Z2209,Z2209⟩,(R u48 (R u32 Z3274 32) 48),(R Z5660 u29 29)⟩,⟨⟨(R u96 Z1456 96),(R Z7123 u89 89),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u48 Z2359 48),Z3859,Z6168⟩⟩,⟨⟨⟨Z335,Z6686,Z335,Z335⟩,⟨(R u100 Z1860 100),(R (R Z7409 u77 77) u82 82),(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R (R Z2785 u86 86) u114 114),Z4422⟩,⟨⟨Z695,(R Z6837 u89 89),Z695,Z695⟩,⟨(R u112 (R u100 Z2067 100) 112),(R (R Z7512 u82 82) u89 89),(R u112 (R u100 Z2067 100) 112),(R u112 (R u100 Z2067 100) 112)⟩,Z3060,(R Z4882 u127 127)⟩,⟨⟨(R u96 Z1245 96),Z7004,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2234,(R Z7688 u89 89),Z2234,Z2234⟩,Z3399,(R Z5728 u29 29)⟩,⟨⟨(R u96 Z1548 96),Z7167,(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2399,Z3884,(R Z6312 u77 77)⟩⟩,⟨⟨⟨Z403,(R Z6735 u83 83),Z403,Z403⟩,⟨(R u37 Z1930 37),(R (R Z7439 u77 77) u89 89),(R u37 Z1930 37),(R u37 Z1930 37)⟩,(R Z2865 u24 24),Z4494⟩,⟨⟨(R Z771 u77 77),Z6896,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z2134,(R Z7535 u82 82),Z2134,Z2134⟩,Z3105,(R Z5139 u29 29)⟩,⟨⟨Z1369,(R (R Z7068 u77 77) u82 82),Z1369,Z1369⟩,⟨(R u112 (R u100 Z2273 100) 112),(R Z7718 u89 89),(R u112 (R u100 Z2273 100) 112),(R u112 (R u100 Z2273 100) 112)⟩,Z3467,(R Z5813 u127 127)⟩,⟨⟨(R u32 Z1628 32),(R (R Z7309 u82 82) u89 89),(R u32 Z1628 32),(R u32 Z1628 32)⟩,(R u48 Z2462 48),Z4038,(R (R Z6352 u82 82) u83 83)⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z6444 u83 83),Z158,Z158⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7349 u89 89),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2517 113),Z4154⟩,⟨⟨Z522,(R Z6788 u77 77),Z522,Z522⟩,⟨(R u37 Z1989 37),(R Z7470 u77 77),(R u37 Z1989 37),(R u37 Z1989 37)⟩,Z2965,(R Z4620 u127 127)⟩,⟨⟨Z989,(R Z6949 u82 82),Z989,Z989⟩,⟨Z2183,(R (R Z7584 u83 83) u89 89),Z2183,Z2183⟩,Z3189,(R Z5266 u29 29)⟩,⟨⟨(R u32 Z1425 32),(R Z7094 u82 82),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2333,Z7828,Z2333,Z2333⟩,Z3760,Z6064⟩⟩,⟨⟨⟨Z288,Z6600,Z288,Z288⟩,⟨(R u100 Z1846 100),Z7394,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u113 Z2718 113),(R Z4250 u127 127)⟩,⟨⟨(R Z591 u10 10),(R Z6808 u83 83),(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R Z2029 u101 101),(R Z7487 u77 77),(R Z2029 u101 101),(R Z2029 u101 101)⟩,Z3009,Z4710⟩,⟨⟨(R u22 (R u21 Z1101 21) 22),(R Z6982 u89 89),(R u22 (R u21 Z1101 21) 22),(R u22 (R u21 Z1101 21) 22)⟩,⟨Z2219,(R Z7615 u83 83),Z2219,Z2219⟩,(R u112 (R u96 Z3306 96) 112),(R Z5686 u127 127)⟩,⟨⟨(R (R Z1514 u85 85) u89 89),Z7130,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u48 Z2363 48),Z3864,Z6253⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u87 87),Z6698,(R (R Z349 u67 67) u87 87),(R (R Z349 u67 67) u87 87)⟩,⟨(R u100 Z1866 100),(R (R Z7414 u77 77) u83 83),(R u100 Z1866 100),(R u100 Z1866 100)⟩,(R u23 Z2796 23),Z4446⟩,⟨⟨(R Z721 u77 77),Z6850,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u112 (R u100 Z2074 100) 112),(R (R Z7517 u82 82) u89 89),(R u112 (R u100 Z2074 100) 112),(R u112 (R u100 Z2074 100) 112)⟩,Z3078,Z4979⟩,⟨⟨(R (R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57) u153 153),Z7017,(R (R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57) u153 153),(R (R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57) u153 153)⟩,⟨Z2238,(R Z7695 u89 89),Z2238,Z2238⟩,Z3436,(R Z5738 u29 29)⟩,⟨⟨(R u96 Z1561 96),(R (R Z7293 u77 77) u82 82),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u48 Z2408 48),Z3978,(R Z6328 u77 77)⟩⟩,⟨⟨⟨(R u74 (R u65 Z441 65) 74),Z6743,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1943,(R (R Z7443 u77 77) u89 89),Z1943,Z1943⟩,Z2872,(R Z4510 u127 127)⟩,⟨⟨Z775,(R Z6918 u82 82),Z775,Z775⟩,⟨Z2142,(R Z7546 u82 82),Z2142,Z2142⟩,Z3141,(R Z5145 u29 29)⟩,⟨⟨Z1378,(R Z7073 u77 77),Z1378,Z1378⟩,⟨(R u112 Z2280 112),(R Z7726 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3540,Z5833⟩,⟨⟨(R u96 Z1644 96),(R Z7316 u82 82),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u112 Z2473 112),Z4070,(R Z6367 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R Z6386 u82 82),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z1649 96),(R Z7325 u83 83),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u112 Z2478 112),Z4098⟩,⟨⟨(R u74 Z497 74),(R Z6768 u89 89),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1968,(R Z7449 u77 77),Z1968,Z1968⟩,(R u113 Z2921 113),(R Z4530 u29 29)⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z6932 u77 77) u82 82),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u74 Z2166 74),(R Z7551 u82 82),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3156,(R Z5236 u29 29)⟩,⟨⟨(R (R Z1408 u83 83) u89 89),(R Z7080 u77 77),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2295,Z7740,Z2295,Z2295⟩,Z3616,Z5934⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z6516 u89 89),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u100 Z1749 100),Z7358,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2646,(R Z4210 u29 29)⟩,⟨⟨Z548,(R (R Z6793 u82 82) u83 83),Z548,Z548⟩,⟨Z2010,(R Z7476 u77 77),Z2010,Z2010⟩,Z2984,(R Z4646 u127 127)⟩,⟨⟨Z1005,(R Z6955 u82 82),Z1005,Z1005⟩,⟨Z2198,(R Z7593 u83 83),Z2198,Z2198⟩,Z3210,(R (R Z5372 u29 29) u127 127)⟩,⟨⟨(R u96 Z1440 96),(R Z7102 u83 83),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R Z2346 u77 77) u101 101),Z7849,(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,Z3826,Z6096⟩⟩,⟨⟨⟨(R (R Z299 u66 66) u86 86),Z6652,(R (R Z299 u66 66) u86 86),(R (R Z299 u66 66) u86 86)⟩,⟨(R u100 Z1852 100),(R (R Z7401 u77 77) u82 82),(R u100 Z1852 100),(R u100 Z1852 100)⟩,(R u22 Z2754 22),Z4282⟩,⟨⟨Z616,(R Z6816 u83 83),Z616,Z616⟩,⟨(R u48 Z2044 48),(R (R Z7494 u82 82) u83 83),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R (R Z3046 u115 115) u127 127),(R Z4757 u29 29)⟩,⟨⟨(R u23 (R u21 Z1159 21) 23),(R Z6988 u89 89),(R u23 (R u21 Z1159 21) 23),(R u23 (R u21 Z1159 21) 23)⟩,⟨Z2227,(R Z7624 u83 83),Z2227,Z2227⟩,Z3335,Z5705⟩,⟨⟨(R u32 (R u22 Z1530 22) 32),Z7141,(R u32 (R u22 Z1530 22) 32),(R u32 (R u22 Z1530 22) 32)⟩,(R u112 Z2378 112),Z3877,Z6287⟩⟩,⟨⟨⟨(R Z378 u24 24),(R Z6720 u89 89),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u37 Z1873 37),(R (R Z7420 u77 77) u83 83),(R u37 Z1873 37),(R u37 Z1873 37)⟩,(R (R Z2836 u87 87) u115 115),(R Z4466 u127 127)⟩,⟨⟨Z739,Z6867,Z739,Z739⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z7524 u82 82),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,Z3093,(R (R Z5011 u29 29) u127 127)⟩,⟨⟨Z1314,(R Z7053 u77 77),Z1314,Z1314⟩,⟨(R u48 Z2243 48),(R Z7703 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3454,(R Z5748 u29 29)⟩,⟨⟨(R u32 (R u23 Z1580 23) 32),(R Z7300 u77 77),(R u32 (R u23 Z1580 23) 32),(R u32 (R u23 Z1580 23) 32)⟩,(R u112 Z2431 112),(R Z4006 u29 29),(R Z6338 u77 77)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),(R (R Z6408 u83 83) u89 89),(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨(R u96 Z1653 96),(R Z7329 u83 83),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u112 Z2482 112),Z4106⟩,⟨⟨(R u74 (R Z507 u66 66) 74),(R (R Z6779 u77 77) u82 82),(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R Z1972 u101 101),(R Z7454 u77 77),(R Z1972 u101 101),(R Z1972 u101 101)⟩,(R u113 Z2933 113),(R Z4542 u29 29)⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6940 u77 77),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u74 Z2171 74),(R Z7563 u82 82),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3165,(R Z5257 u127 127)⟩,⟨⟨(R (R Z1412 u83 83) u89 89),(R Z7085 u82 82),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨(R u37 Z2306 37),Z7766,(R u37 Z2306 37),(R u37 Z2306 37)⟩,Z3620,Z6016⟩⟩,⟨⟨⟨(R u22 (R u2 Z259 2) 22),(R Z6532 u89 89),(R u22 (R u2 Z259 2) 22),(R u22 (R u2 Z259 2) 22)⟩,⟨(R (R (R (R Z1787 u3 3) u33 33) u36 36) u163 163),Z7369,(R (R (R (R Z1787 u3 3) u33 33) u36 36) u163 163),(R (R (R (R Z1787 u3 3) u33 33) u36 36) u163 163)⟩,(R u100 Z2671 100),Z4226⟩,⟨⟨(R Z560 u67 67),(R Z6799 u82 82),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z2022,(R Z7480 u77 77),Z2022,Z2022⟩,(R Z2993 u114 114),Z4678⟩,⟨⟨(R (R Z1036 u82 82) u83 83),(R (R Z6960 u83 83) u89 89),(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z2204,(R Z7598 u83 83),Z2204,Z2204⟩,Z3235,(R Z5603 u29 29)⟩,⟨⟨(R u96 Z1450 96),(R Z7118 u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2350 48),Z3830,Z6136⟩⟩,⟨⟨⟨(R u23 Z310 23),Z6676,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u100 Z1857 100),(R (R Z7406 u77 77) u82 82),(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R Z2781 u114 114),Z4298⟩,⟨⟨Z679,(R Z6833 u89 89),Z679,Z679⟩,⟨(R u112 (R u100 Z2061 100) 112),(R (R Z7498 u82 82) u83 83),(R u112 (R u100 Z2061 100) 112),(R u112 (R u100 Z2061 100) 112)⟩,(R (R Z3051 u115 115) u127 127),(R Z4854 u29 29)⟩,⟨⟨(R u23 (R u21 Z1164 21) 23),Z6997,(R u23 (R u21 Z1164 21) 23),(R u23 (R u21 Z1164 21) 23)⟩,⟨Z2231,(R Z7629 u83 83),Z2231,Z2231⟩,Z3394,(R Z5721 u29 29)⟩,⟨⟨(R u32 (R u22 Z1534 22) 32),Z7156,(R u32 (R u22 Z1534 22) 32),(R u32 (R u22 Z1534 22) 32)⟩,(R u112 Z2388 112),Z3881,(R (R Z6298 u77 77) u83 83)⟩⟩,⟨⟨⟨Z391,Z6729,Z391,Z391⟩,⟨(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165),(R (R Z7435 u77 77) u89 89),(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165),(R (R (R u37 (R (R Z1897 u5 5) u33 33) 37) u53 53) u165 165)⟩,Z2841,Z4486⟩,⟨⟨Z749,(R Z6887 u82 82),Z749,Z749⟩,⟨Z2130,(R Z7530 u82 82),Z2130,Z2130⟩,Z3101,(R Z5116 u29 29)⟩,⟨⟨Z1360,Z7064,Z1360,Z1360⟩,⟨(R u48 Z2255 48),(R Z7714 u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3463,(R (R Z5752 u29 29) u127 127)⟩,⟨⟨(R u96 Z1601 96),(R Z7305 u77 77),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R Z2453 u127 127),Z4028,(R (R Z6349 u82 82) u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),(R Z6432 u83 83),(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R u96 Z1657 96),(R Z7344 u89 89),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u112 Z2487 112),Z4142⟩,⟨⟨Z512,(R Z6784 u77 77),Z512,Z512⟩,⟨(R u37 Z1980 37),(R Z7460 u77 77),(R u37 Z1980 37),(R u37 Z1980 37)⟩,Z2958,Z4602⟩,⟨⟨(R u22 (R u2 Z900 2) 22),(R Z6944 u77 77),(R u22 (R u2 Z900 2) 22),(R u22 (R u2 Z900 2) 22)⟩,⟨(R u74 Z2180 74),(R (R Z7581 u83 83) u89 89),(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3181,(R Z5263 u29 29)⟩,⟨⟨(R u32 Z1419 32),(R Z7091 u82 82),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2314,Z7789,Z2314,Z2314⟩,Z3719,(R Z6046 u82 82)⟩⟩,⟨⟨⟨(R u22 Z267 22),Z6582,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u100 Z1796 100),Z7382,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R (R Z2676 u114 114) u115 115),Z4236⟩,⟨⟨(R Z586 u10 10),(R Z6804 u82 82),(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R Z2026 u101 101),(R Z7484 u77 77),(R Z2026 u101 101),(R Z2026 u101 101)⟩,Z2999,Z4698⟩,⟨⟨(R Z1040 u83 83),(R Z6968 u83 83),(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨Z2212,(R Z7603 u83 83),Z2212,Z2212⟩,(R u48 (R u32 Z3280 32) 48),(R Z5661 u29 29)⟩,⟨⟨(R u96 Z1457 96),(R Z7124 u89 89),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2360 48),Z3860,(R Z6234 u77 77)⟩⟩,⟨⟨⟨Z341,Z6688,Z341,Z341⟩,⟨(R u100 Z1863 100),(R (R Z7410 u77 77) u82 82),(R u100 Z1863 100),(R u100 Z1863 100)⟩,(R (R Z2786 u86 86) u114 114),(R Z4426 u29 29)⟩,⟨⟨(R Z697 u10 10),(R Z6838 u89 89),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u112 Z2070 112),(R (R Z7513 u82 82) u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3061,(R Z4910 u29 29)⟩,⟨⟨(R u96 Z1247 96),Z7005,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2235,(R Z7690 u89 89),Z2235,Z2235⟩,Z3432,(R (R Z5731 u29 29) u127 127)⟩,⟨⟨(R u96 Z1549 96),Z7168,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u48 Z2404 48),Z3885,(R Z6322 u77 77)⟩⟩,⟨⟨⟨Z404,(R Z6737 u89 89),Z404,Z404⟩,⟨(R u37 Z1931 37),(R (R Z7440 u77 77) u89 89),(R u37 Z1931 37),(R u37 Z1931 37)⟩,(R Z2866 u24 24),Z4498⟩,⟨⟨(R Z772 u77 77),Z6897,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z2135,(R Z7536 u82 82),Z2135,Z2135⟩,Z3108,(R Z5141 u29 29)⟩,⟨⟨Z1374,(R (R Z7069 u77 77) u83 83),Z1374,Z1374⟩,⟨(R u112 Z2274 112),(R Z7719 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3510,(R Z5815 u127 127)⟩,⟨⟨(R u32 Z1638 32),(R Z7310 u82 82),(R u32 Z1638 32),(R u32 Z1638 32)⟩,(R u48 Z2466 48),(R Z4046 u127 127),(R Z6361 u82 82)⟩⟩⟩,⟨⟨⟨⟨Z184,(R Z6448 u83 83),Z184,Z184⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7351 u89 89),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2518 113),Z4170⟩,⟨⟨Z531,(R Z6789 u77 77),Z531,Z531⟩,⟨(R u37 Z1990 37),(R Z7471 u77 77),(R u37 Z1990 37),(R u37 Z1990 37)⟩,(R (R (R Z2967 u50 50) u57 57) u186 186),Z4626⟩,⟨⟨Z992,(R Z6950 u82 82),Z992,Z992⟩,⟨Z2189,(R (R Z7586 u83 83) u89 89),Z2189,Z2189⟩,Z3190,(R (R Z5267 u29 29) u127 127)⟩,⟨⟨(R u32 Z1426 32),(R (R Z7096 u83 83) u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2342 u101 101),Z7832,(R Z2342 u101 101),(R Z2342 u101 101)⟩,Z3761,Z6068⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u86 86),Z6632,(R (R Z294 u66 66) u86 86),(R (R Z294 u66 66) u86 86)⟩,⟨(R u100 Z1847 100),Z7395,(R u100 Z1847 100),(R u100 Z1847 100)⟩,Z2734,Z4262⟩,⟨⟨(R u74 Z593 74),(R Z6811 u83 83),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z2030,(R Z7488 u77 77),Z2030,Z2030⟩,Z3018,Z4714⟩,⟨⟨(R u22 (R u21 Z1102 21) 22),(R Z6983 u89 89),(R u22 (R u21 Z1102 21) 22),(R u22 (R u21 Z1102 21) 22)⟩,⟨Z2223,(R Z7616 u83 83),Z2223,Z2223⟩,(R u112 (R u96 Z3309 96) 112),(R Z5692 u127 127)⟩,⟨⟨(R (R Z1515 u77 77) u89 89),Z7133,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,(R u48 Z2364 48),Z3873,Z6255⟩⟩,⟨⟨⟨(R (R Z351 u67 67) u87 87),Z6700,(R (R Z351 u67 67) u87 87),(R (R Z351 u67 67) u87 87)⟩,⟨(R u100 Z1867 100),(R (R Z7416 u77 77) u83 83),(R u100 Z1867 100),(R u100 Z1867 100)⟩,(R u23 Z2797 23),Z4450⟩,⟨⟨Z724,Z6851,Z724,Z724⟩,⟨(R u112 Z2076 112),(R (R Z7518 u82 82) u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3080,Z4985⟩,⟨⟨(R (R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57) u153 153),Z7018,(R (R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57) u153 153),(R (R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57) u153 153)⟩,⟨Z2239,(R Z7696 u89 89),Z2239,Z2239⟩,Z3437,(R Z5743 u29 29)⟩,⟨⟨Z1572,(R (R Z7294 u77 77) u83 83),Z1572,Z1572⟩,(R u48 Z2410 48),Z3982,(R Z6330 u77 77)⟩⟩,⟨⟨⟨(R u65 Z447 65),Z6745,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1950,(R Z7444 u77 77),Z1950,Z1950⟩,Z2882,(R Z4512 u127 127)⟩,⟨⟨Z777,(R Z6921 u89 89),Z777,Z777⟩,⟨Z2144,(R Z7547 u82 82),Z2144,Z2144⟩,(R Z3152 u127 127),(R Z5146 u29 29)⟩,⟨⟨Z1380,(R Z7075 u77 77),Z1380,Z1380⟩,⟨(R u112 Z2281 112),(R Z7728 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3543,(R Z5836 u127 127)⟩,⟨⟨(R u96 Z1645 96),(R Z7318 u82 82),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u112 Z2474 112),Z4074,(R Z6368 u82 82)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20931 ok20931)
