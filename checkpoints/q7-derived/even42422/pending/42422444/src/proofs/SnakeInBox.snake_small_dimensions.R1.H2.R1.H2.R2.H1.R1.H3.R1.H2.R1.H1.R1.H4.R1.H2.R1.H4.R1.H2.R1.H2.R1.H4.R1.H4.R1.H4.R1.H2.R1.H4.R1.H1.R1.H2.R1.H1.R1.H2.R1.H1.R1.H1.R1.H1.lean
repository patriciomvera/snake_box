import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s44945 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3514795) (lf 1071965570347876402) (lf 2113540)) (node (lf 11611234445) (lf 981902379597906006) (lf 11611234445) (lf 11611234445)) (node (lf 61028197556239) (lf 108862456250388) (lf 61028197556239) (lf 61028197556239)) (node (lf 16913399980) (lf 1071934784559497230) (lf 16913399980) (lf 16913399980))) (node (node (lf 1171471) (lf 963859940119330832) (lf 1171471) (lf 1171471)) (node (lf 16376103093) (lf 7895909108658213191704) (lf 16376103093) (lf 16376103093)) (node (lf 1744981) (lf 111061479538738) (lf 1744981) (lf 1744981)) (node (lf 16711884985) (lf 111060741341206) (lf 16711884985) (lf 16711884985))) (node (node (lf 118209782161559) (lf 954852741804097566) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094124077) (lf 8043591149838238384156) (lf 4094124077) (lf 4094124077)) (node (lf 1794139) (lf 891787497707978760) (lf 1794139) (lf 1794139)) (node (lf 3227907) (lf 1071941381091803162) (lf 3227907) (lf 3227907))) (node (node (lf 990895282853224588) (lf 1116991674574110772) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 630857) (lf 7896161326730020814902) (lf 630857) (lf 630857)) (node (lf 6376054815) (lf 134149948211214) (lf 6376054815) (lf 6376054815)) (node (lf 3440941) (lf 13556957258) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1122313) (lf 3252619) (lf 909835984299442246) (lf 1122313)) (node (lf 97318524510351) (lf 1144050655733727352) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609439694991) (lf 10335035418) (lf 122609439694991) (lf 122609439694991)) (node (lf 140203773452463) (lf 1071941381091704852) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 927837191354318991) (lf 810737553325326360) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12752183446) (lf 9150296712871999160344) (lf 12752183446) (lf 12752183446)) (node (lf 48934106488855) (lf 111061479899210) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204578660539) (lf 7305676347593705472022) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 119307280507017) (lf 927833893154439208) (lf 119307280507017) (lf 119307280507017)) (node (lf 12684992669) (lf 9150566931048665137180) (lf 12684992669) (lf 12684992669)) (node (lf 121510733439131) (lf 891787500929466376) (lf 121510733439131) (lf 121510733439131)) (node (lf 3211535) (lf 7748524308352129875994) (lf 3211535) (lf 3211535))) (node (node (lf 122608365592731) (lf 1135007172595253302) (lf 122608365592731) (lf 122608365592731)) (node (lf 1035941177416278210) (lf 725162012505718792) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 778273) (lf 7305604285601620901902) (lf 778273) (lf 778273)) (node (lf 3506491) (lf 93466407551014) (lf 3506491) (lf 3506491)))) (node (node (node (lf 92919001391241) (lf 3342715) (lf 1126034063234121838) (lf 92919001391241)) (node (lf 3288719377) (lf 5829873768000938803216) (lf 3288719377) (lf 3288719377)) (node (lf 5436465169) (lf 1318962) (lf 5436465169) (lf 5436465169)) (node (lf 1974481) (lf 93461844148244) (lf 1974481) (lf 1974481))) (node (node (lf 114908697059465) (lf 878288799225069596) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416622745) (lf 7896026202248525037592) (lf 12416622745) (lf 12416622745)) (node (lf 122609976631495) (lf 6272532570977943535624) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980599005) (lf 1098987170796453910) (lf 16980599005) (lf 16980599005))) (node (node (lf 1270064576834289691) (lf 963864889196724268) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 12819325103) (lf 7379535385880762466334) (lf 12819325103) (lf 12819325103)) (node (lf 9224371956933029609626) (lf 1125976880844013580) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3424537) (lf 409638) (lf 3424537) (lf 3424537))) (node (node (lf 1319065) (lf 954873083104755784) (lf 1319065) (lf 1319065)) (node (lf 972891882211819656) (lf 725162012774154252) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 2105561) (lf 78068681326606) (lf 2105561) (lf 2105561)) (node (lf 3293511) (lf 134154512121894) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9887797121270329483268) (lf 878285499884830736) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16174686377) (lf 7527055287578597376016) (lf 16174686377) (lf 16174686377)) (node (lf 16174948497) (lf 1319030) (lf 16174948497) (lf 16174948497)) (node (lf 69827109511255) (lf 130849803452436) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 29139004465157) (lf 1134996726765027356) (lf 29139004465157) (lf 29139004465157)) (node (lf 67623924883483) (lf 7600770212876601507868) (lf 67623924883483) (lf 67623924883483)) (node (lf 8120901717) (lf 675614718815289352) (lf 8120901717) (lf 8120901717)) (node (lf 140204578693311) (lf 1126034057328541718) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 51129237069845) (lf 981880387217866798) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564857) (lf 7379481348182792060968) (lf 1564857) (lf 1564857)) (node (lf 16980353243) (lf 16375709708) (lf 16980353243) (lf 16980353243)) (node (lf 3522847) (lf 13288128562) (lf 3522847) (lf 3522847))) (node (node (lf 32438747504683) (lf 963883583041880142) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027432139) (lf 10805690382) (lf 14027432139) (lf 14027432139)) (node (lf 16711999657) (lf 909805195020877838) (lf 16711999657) (lf 16711999657)) (node (lf 3277139) (lf 9224263843047671382058) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1335443) (lf 3260783) (lf 1071967769371164722) (lf 1335443)) (node (lf 1433647) (lf 1117010368419266646) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465358) (lf 16374833172) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 82465922400276) (lf 1957999) (lf 1957999))) (node (node (lf 43433863667727) (lf 1116982327450206224) (lf 43433863667727) (lf 43433863667727)) (node (lf 34638307680295) (lf 6198817661073102192664) (lf 34638307680295) (lf 34638307680295)) (node (lf 12544200349672429731860) (lf 10805493810) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 69827377979451) (lf 10067296278) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 819742003801809042) (lf 981874339568369694) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4094074909) (lf 7896044218846057807900) (lf 4094074909) (lf 4094074909)) (node (lf 51133398212635) (lf 134149545705480) (lf 51133398212635) (lf 51133398212635)) (node (lf 3318163) (lf 7305676349792728727578) (lf 3318163) (lf 3318163))) (node (node (lf 52228882915343) (lf 900819991971561526) (lf 52228882915343) (lf 52228882915343)) (node (lf 598021) (lf 9371864826031473524794) (lf 598021) (lf 598021)) (node (lf 14967070935) (lf 6272568603073497448462) (lf 14967070935) (lf 14967070935)) (node (lf 3457327) (lf 14093828178) (lf 3457327) (lf 3457327)))) (node (node (node (lf 22541666230281) (lf 3375481) (lf 1071965570885075014) (lf 22541666230281)) (node (lf 131404458746027) (lf 6198790635077291409424) (lf 131404458746027) (lf 131404458746027)) (node (lf 131405532684431) (lf 891801247240732698) (lf 131405532684431) (lf 131405532684431)) (node (lf 1080995317645164718) (lf 13288128532) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 26939175854089) (lf 900809545872900120) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825655833) (lf 7527046284777389129752) (lf 3825655833) (lf 3825655833)) (node (lf 65426781003847) (lf 1126015363751493665) (lf 65426781003847) (lf 65426781003847)) (node (lf 1144052860663316666) (lf 1098971777633435670) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 972865490711134344) (lf 1080956280485314600) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1564735) (lf 6862963501421172195358) (lf 1564735) (lf 1564735)) (node (lf 138003676356819) (lf 9224443968341068857352) (lf 138003676356819) (lf 138003676356819)) (node (lf 3440913) (lf 9224281848650087874586) (lf 3440913) (lf 3440913))) (node (node (lf 7010483411371519295630) (lf 927843788759089210) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 5436416071) (lf 88519813152776) (lf 5436416071) (lf 5436416071)) (node (lf 663585) (lf 693632415859687438) (lf 663585) (lf 663585)) (node (lf 3440961) (lf 16374972454) (lf 3440961) (lf 3440961)))) (node (node (node (lf 900803498022609028) (lf 3441021) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 7583703085) (lf 7600761199080276983824) (lf 7583703085) (lf 7583703085)) (node (lf 7583965257) (lf 13288611910) (lf 7583965257) (lf 7583965257)) (node (lf 16846315731) (lf 130849266090004) (lf 16846315731) (lf 16846315731))) (node (node (lf 114910844559497) (lf 878297595318222876) (lf 114910844559497) (lf 114910844559497)) (node (lf 16711622809) (lf 7600896311467144855576) (lf 16711622809) (lf 16711622809)) (node (lf 999917878962176198) (lf 7748272096877392019464) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 139104664395965) (lf 8781559988681230073878) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 102814874558611) (lf 1135001675037114412) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819292319) (lf 8855274911780210950174) (lf 12819292319) (lf 12819292319)) (node (lf 6241869909) (lf 675616917838544908) (lf 6241869909) (lf 6241869909)) (node (lf 3277083) (lf 15972810790) (lf 3277083) (lf 3277083))) (node (node (lf 161631296618535) (lf 1117002669690388552) (lf 161631296618535) (lf 161631296618535)) (node (lf 181424653697099) (lf 17248124940) (lf 181424653697099) (lf 181424653697099)) (node (lf 1990887) (lf 1071934784022036494) (lf 1990887) (lf 1990887)) (node (lf 3195211) (lf 130849803452454) (lf 3195211) (lf 3195211)))) (node (node (node (lf 112709673787525) (lf 756694357259911184) (lf 112709673787525) (lf 112709673787525)) (node (lf 1378133375436881971) (lf 7822320286348798918672) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 185823237144659) (lf 108862456250406) (lf 185823237144659) (lf 185823237144659)) (node (lf 1684415537923154006) (lf 693636808537489430) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 10182981059645553156100) (lf 878296495940796446) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 103916399583387) (lf 9150296715071022415900) (lf 103916399583387) (lf 103916399583387)) (node (lf 8120901657) (lf 9127116808) (lf 8120901657) (lf 8120901657)) (node (lf 9445881521099197104318) (lf 10335174682) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 85837127537679366701088780) (lf 1116988376039227438) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1548465) (lf 9372062974519473537064) (lf 1548465) (lf 1548465)) (node (lf 14832803997) (lf 76973733101580) (lf 14832803997) (lf 14832803997)) (node (lf 3309863) (lf 1998898) (lf 3309863) (lf 3309863))) (node (node (lf 102816082665643) (lf 1135020366734786638) (lf 102816082665643) (lf 102816082665643)) (node (lf 13758980237) (lf 909815644944941070) (lf 13758980237) (lf 13758980237)) (node (lf 16174882985) (lf 7748524301755060109326) (lf 16174882985) (lf 16174882985)) (node (lf 3539285) (lf 909820591136653354) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 872488965) (lf 3375473) (lf 1071972167417741362) (lf 872488965)) (node (lf 34637770743847) (lf 1080983768276009050) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912858300559) (lf 10805755926) (lf 114912858300559) (lf 114912858300559)) (node (lf 69826438094895) (lf 909809593067159572) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1216014783430770703) (lf 878287699444989976) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 34638307581975) (lf 6862900447727854010392) (lf 34638307581975) (lf 34638307581975)) (node (lf 120960776315090) (lf 945864784204152902) (lf 120960776315090) (lf 120960776315090)) (node (lf 1702428837122097210) (lf 891795194289373206) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 963870386419851410) (lf 1144003926154002462) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8389107741) (lf 9297996768450533867548) (lf 8389107741) (lf 8389107741)) (node (lf 67626072694859) (lf 8781415865796572561416) (lf 67626072694859) (lf 67626072694859)) (node (lf 3482023) (lf 1098971777901871130) (lf 3482023) (lf 3482023))) (node (node (lf 86441664369572614550798358) (lf 954863187500105782) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 696325) (lf 9150566947541339553850) (lf 696325) (lf 696325)) (node (lf 14967038159) (lf 7748308128972945932302) (lf 14967038159) (lf 14967038159)) (node (lf 3277107) (lf 137454926381166) (lf 3277107) (lf 3277107)))) (node (node (node (lf 9740061028098951421956) (lf 3473785) (lf 945866980341727306) (lf 9740061028098951421956)) (node (lf 1071961176731410602) (lf 6862873421732043227152) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 8781587041621250719886) (lf 134151224377370) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1657395039200723024) (lf 1998868) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 82209907356971112272592904) (lf 963859940656201752) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 8120639541) (lf 8043555118842196099096) (lf 8120639541) (lf 8120639541)) (node (lf 65427317907479) (lf 76974940848136) (lf 65427317907479) (lf 65427317907479)) (node (lf 1711438235534573660) (lf 909809593067388950) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 1269787) (lf 783720904101576748) (lf 1269787) (lf 1269787)) (node (lf 8523341883) (lf 8043555122140730982430) (lf 8523341883) (lf 8523341883)) (node (lf 138003676356763) (lf 1098956383799328780) (lf 138003676356763) (lf 138003676356763)) (node (lf 3178773) (lf 9224317877447106904090) (lf 3178773) (lf 3178773))) (node (node (lf 8191210140627843072142) (lf 981891933633462330) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12101460473106039095304) (lf 891801246032773128) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1827025) (lf 9529868302) (lf 1827025) (lf 1827025)) (node (lf 3547567) (lf 1071965570347876390) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155085) (lf 3359103) (lf 1155085) (lf 1155085)) (node (lf 11879702701) (lf 6862900443329807499280) (lf 11879702701) (lf 11879702701)) (node (lf 14027448521) (lf 14094180434) (lf 14027448521) (lf 14027448521)) (node (lf 139104933028021) (lf 1071965570347876372) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7674638256168252833928) (lf 900809546141335580) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 67624059232307) (lf 7896107267041817853976) (lf 67624059232307) (lf 67624059232307)) (node (lf 999917878962077846) (lf 5682272789415183171592) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 69827243728991) (lf 8781596017478249103382) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 120409073901723) (lf 837765199141748782) (lf 120409073901723) (lf 120409073901723)) (node (lf 17114325151) (lf 7896107270340352737310) (lf 17114325151) (lf 17114325151)) (node (lf 6241820749) (lf 9224065668171392303116) (lf 6241820749) (lf 6241820749)) (node (lf 3391773) (lf 11408916522) (lf 3391773) (lf 3391773))) (node (node (lf 26940786663433) (lf 963882481382768716) (lf 26940786663433) (lf 26940786663433)) (node (lf 981897982156300482) (lf 909815644810723340) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1990819) (lf 765690005334343694) (lf 1990819) (lf 1990819)) (node (lf 3342667) (lf 137447141720102) (lf 3342667) (lf 3342667)))) (node (node (node (lf 95118293049477) (lf 810737552788455440) (lf 95118293049477) (lf 95118293049477)) (node (lf 1482805) (lf 5829873772398985314328) (lf 1482805) (lf 1482805)) (node (lf 120410819158163) (lf 137449758998566) (lf 120410819158163) (lf 120410819158163)) (node (lf 2039929) (lf 7748326147769501958166) (lf 2039929) (lf 2039929))) (node (node (lf 47832447000599) (lf 819744752982736926) (lf 47832447000599) (lf 47832447000599)) (node (lf 138001260044443) (lf 7379454319987958022172) (lf 138001260044443) (lf 138001260044443)) (node (lf 14564384921) (lf 111059801817096) (lf 14564384921) (lf 14564384921)) (node (lf 1056889) (lf 130852219371546) (lf 1056889) (lf 1056889))) (node (node (lf 103914386186381) (lf 837768497676632116) (lf 103914386186381) (lf 103914386186381)) (node (lf 1515681) (lf 8043618180232095678508) (lf 1515681) (lf 1515681)) (node (lf 9298154428528259072156) (lf 76973733199884) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3457321) (lf 115462009143366) (lf 3457321) (lf 3457321))) (node (node (lf 1417261) (lf 981901277938794580) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 88521021014036) (lf 1695823) (lf 1695823)) (node (lf 131956832010408) (lf 8781559984283183562766) (lf 131956832010408) (lf 131956832010408)) (node (lf 3359067) (lf 945849388155682858) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 106501) (lf 3482023) (lf 1126030756914511922) (lf 106501)) (node (lf 61026049810447) (lf 1117024659922944112) (lf 61026049810447) (lf 61026049810447)) (node (lf 122609439695047) (lf 891795198249058326) (lf 122609439695047) (lf 122609439695047)) (node (lf 1648386740299874350) (lf 82471291109396) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 113811198828687) (lf 774708756306296856) (lf 113811198828687) (lf 113811198828687)) (node (lf 12752191671) (lf 7822131139562495524888) (lf 12752191671) (lf 12752191671)) (node (lf 134155184308437) (lf 1126008769299300422) (lf 134155184308437) (lf 134155184308437)) (node (lf 140204713140411) (lf 134150485229590) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 84628054252200188107210772) (lf 819747502097350696) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 16980091067) (lf 9298077833243826683932) (lf 16980091067) (lf 16980091067)) (node (lf 104576584825608357357961290) (lf 1071931485487251464) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3211529) (lf 134150753763354) (lf 3211529) (lf 3211529))) (node (node (lf 105014032031895) (lf 981884785264377910) (lf 105014032031895) (lf 105014032031895)) (node (lf 179225630408775) (lf 8855419057754612645974) (lf 179225630408775) (lf 179225630408775)) (node (lf 14966972575) (lf 84671925010446) (lf 14966972575) (lf 14966972575)) (node (lf 3424565) (lf 909820588183601190) (lf 3424565) (lf 3424565)))) (node (node (node (lf 92918464454789) (lf 3219847) (lf 134154512416850) (lf 92918464454789)) (node (lf 1071961176664260750) (lf 7822104113566684741648) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1712209) (lf 1318950) (lf 1712209) (lf 1712209)) (node (lf 1974511) (lf 130849265991700) (lf 1974511) (lf 1974511))) (node (node (lf 79724190736521) (lf 1116982327987077144) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639145) (lf 7600842268271616311320) (lf 12416639145) (lf 12416639145)) (node (lf 103367511432038939215052822) (lf 5534662808028219293704) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1711438235534327868) (lf 82471291338774) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 50031738740763) (lf 900814494413422636) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228243487) (lf 6862999530218191224862) (lf 4228243487) (lf 4228243487)) (node (lf 138003407790235) (lf 76968364245004) (lf 138003407790235) (lf 138003407790235)) (node (lf 3293463) (lf 134150754320410) (lf 3293463) (lf 3293463))) (node (node (lf 270361) (lf 1144016570873266234) (lf 270361) (lf 270361)) (node (lf 119310502125705) (lf 88519813808136) (lf 119310502125705) (lf 119310502125705)) (node (lf 1810641) (lf 130851414065166) (lf 1810641) (lf 1810641)) (node (lf 3162439) (lf 1071967769371164710) (lf 3162439) (lf 3162439)))) (node (node (node (lf 42334217707533) (lf 3473791) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879686313) (lf 8043492064049366286352) (lf 11879686313) (lf 11879686313)) (node (lf 16174948557) (lf 1999009) (lf 16174948557) (lf 16174948557)) (node (lf 1135043461982863540) (lf 1071972167417741332) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 115459056910483) (lf 963859940924637212) (lf 115459056910483) (lf 115459056910483)) (node (lf 67624193450027) (lf 6641539521041959993372) (lf 67624193450027) (lf 67624193450027)) (node (lf 5973401673) (lf 675614714251886600) (lf 5973401673) (lf 5973401673)) (node (lf 115457138711704186097745982) (lf 1099009161029337110) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 981886983818403986) (lf 954858789453594670) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 466977) (lf 8855419026968287068190) (lf 466977) (lf 466977)) (node (lf 6241755165) (lf 108861046964236) (lf 6241755165) (lf 6241755165)) (node (lf 3359007) (lf 130853293113386) (lf 3359007) (lf 3359007))) (node (node (lf 11879653513) (lf 1135019267223158860) (lf 11879653513) (lf 11879653513)) (node (lf 1679437) (lf 88520082243596) (lf 1679437) (lf 1679437)) (node (lf 1892551) (lf 1098971777096564750) (lf 1892551) (lf 1892551)) (node (lf 3457359) (lf 134151827505194) (lf 3457359) (lf 3457359)))) (node (node (node (lf 918820095555379332) (lf 918823943845543952) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1387141674337476628) (lf 6862891440528599253016) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 8043744303020015894674) (lf 945849391041364010) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1693423836756377656) (lf 10066640918) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 1252047979033116695) (lf 900827138461597726) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1126003273486385306) (lf 9297933718055750565916) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 16711885001) (lf 9127772168) (lf 16711885001) (lf 16711885001)) (node (lf 2105593) (lf 765696601867206682) (lf 2105593) (lf 2105593))) (node (node (lf 846764701413228684) (lf 954862087988478004) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1630403) (lf 7527109351664846848054) (lf 1630403) (lf 1630403)) (node (lf 8523604059) (lf 134149814796300) (lf 8523604059) (lf 8523604059)) (node (lf 3260715) (lf 137452242026566) (lf 3260715) (lf 3260715))) (node (node (lf 97318390292621) (lf 1135023665269669972) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232104534087) (lf 93461307203604) (lf 52232104534087) (lf 52232104534087)) (node (lf 16980517037) (lf 1098993767329447950) (lf 16980517037) (lf 16980517037)) (node (lf 3408225) (lf 134151828062250) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 1204357) (lf 3539297) (lf 134153706717234) (lf 1204357)) (node (lf 11879686285) (lf 1080981569252753494) (lf 11879686285) (lf 11879686285)) (node (lf 61029271330887) (lf 111055640731668) (lf 61029271330887) (lf 61029271330887)) (node (lf 16107798700) (lf 9224443971639603740686) (lf 16107798700) (lf 16107798700))) (node (node (lf 25840603766799) (lf 963877532305375248) (lf 25840603766799) (lf 25840603766799)) (node (lf 1499191) (lf 8043483061248158040088) (lf 1499191) (lf 1499191)) (node (lf 48933972369429) (lf 115459526115378) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153058410180837560) (lf 115458787917846) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 100615985488019) (lf 954870333990141982) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094124061) (lf 7896026204447548293148) (lf 4094124061) (lf 4094124061)) (node (lf 51133398278219) (lf 909801896485896200) (lf 51133398278219) (lf 51133398278219)) (node (lf 3260675) (lf 134150753665050) (lf 3260675) (lf 3260675))) (node (node (lf 1302559) (lf 1135006073083625524) (lf 1302559) (lf 1302559)) (node (lf 5167980549) (lf 9371909859828724056118) (lf 5167980549) (lf 5167980549)) (node (lf 8523604047) (lf 5682272792713718054926) (lf 8523604047) (lf 8523604047)) (node (lf 3457325) (lf 137452510462026) (lf 3457325) (lf 3457325)))) (node (node (node (lf 22541129293829) (lf 3277175) (lf 9224281872839343685702) (lf 22541129293829)) (node (lf 131403519221931) (lf 1144052854756982908) (lf 131403519221931) (lf 131403519221931)) (node (lf 131405532717199) (lf 10805788698) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773255855) (lf 311316) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 113261375897743) (lf 819744752580083736) (lf 113261375897743) (lf 113261375897743)) (node (lf 1515577) (lf 9297870665461944008728) (lf 1515577) (lf 1515577)) (node (lf 65426915254295) (lf 134154512121889) (lf 65426915254295) (lf 65426915254295)) (node (lf 138005018534075) (lf 7453250300183650320406) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 119309428007063) (lf 954855490918711336) (lf 119309428007063) (lf 119309428007063)) (node (lf 16980091053) (lf 9298140883638609985564) (lf 16980091053) (lf 16980091053)) (node (lf 138003542139083) (lf 9224263824355973709832) (lf 138003542139083) (lf 138003542139083)) (node (lf 3244303) (lf 891797396534116378) (lf 3244303) (lf 3244303))) (node (node (lf 105014031999119) (lf 1144014371850010678) (lf 105014031999119) (lf 105014031999119)) (node (lf 1035945575462789314) (lf 725164211529007112) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 761937) (lf 7453178238191565750286) (lf 761937) (lf 761937)) (node (lf 3350935) (lf 1125993373518610470) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110511187435657) (lf 3375485) (lf 1126030756914577518) (lf 110511187435657)) (node (lf 7583703087) (lf 6420169578360718196752) (lf 7583703087) (lf 7583703087)) (node (lf 5436448841) (lf 1056818) (lf 5436448841) (lf 5436448841)) (node (lf 1974449) (lf 1071950177184858132) (lf 1974449) (lf 1974449))) (node (node (lf 114910844559503) (lf 756694358065217564) (lf 114910844559503) (lf 114910844559503)) (node (lf 16711622837) (lf 8043600154838469885976) (lf 16711622837) (lf 16711622837)) (node (lf 122609976631447) (lf 639585917232857096) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980598973) (lf 891795197510860822) (lf 16980598973) (lf 16980598973))) (node (node (lf 87421711769747) (lf 981879287706239020) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819325087) (lf 7527109338470707314718) (lf 12819325087) (lf 12819325087)) (node (lf 9224362949183415074970) (lf 82472767504396) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3490073) (lf 13288128550) (lf 3490073) (lf 3490073))) (node (node (lf 1319057) (lf 963880282359513160) (lf 1319057) (lf 1319057)) (node (lf 1663051) (lf 675616918576742412) (lf 1663051) (lf 1663051)) (node (lf 1777825) (lf 891790796242862094) (lf 1777825) (lf 1777825)) (node (lf 3342663) (lf 115456640434214) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9887797121271134789636) (lf 734172510832263184) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 16174686353) (lf 7379517363785671557136) (lf 16174686353) (lf 16174686353)) (node (lf 8855378520966094717072) (lf 1056886) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 69827109511223) (lf 16375529492) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 46731190509573) (lf 1144003926019784732) (lf 46731190509573) (lf 46731190509573)) (node (lf 94905178124558541550665770) (lf 7822131141761518780444) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 5973385241) (lf 9224047651573859532808) (lf 5973385241) (lf 5973385241)) (node (lf 1153061709118554334) (lf 1125982378402955286) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 33537051025421) (lf 981891932828155950) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564849) (lf 7379508369780556333096) (lf 1564849) (lf 1564849)) (node (lf 14832853149) (lf 9396207628) (lf 14832853149) (lf 14832853149)) (node (lf 3211559) (lf 13556596786) (lf 3211559) (lf 3211559))) (node (node (lf 163830319906859) (lf 981897979403911246) (lf 163830319906859) (lf 163830319906859)) (node (lf 114912724082829) (lf 765700456868823054) (lf 114912724082829) (lf 114912724082829)) (node (lf 15503794345) (lf 1071934784022134798) (lf 15503794345) (lf 15503794345)) (node (lf 3293523) (lf 7748542331546732412970) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1597587) (lf 3285391) (lf 134153975185458) (lf 1597587)) (node (lf 26941189349415) (lf 1135024764781297750) (lf 26941189349415) (lf 26941189349415)) (node (lf 100949364644900102929432590) (lf 10805493780) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826572574799) (lf 765694402843820052) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1215997190170869775) (lf 1134996725959720976) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 30239992635415) (lf 6346391613663047041048) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704738771155) (lf 137449758998578) (lf 134704738771155) (lf 134704738771155)) (node (lf 68727731871803) (lf 137449020801046) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 963857191877664914) (lf 1080953531370700830) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8389107765) (lf 8043618171436002656284) (lf 8389107765) (lf 8389107765)) (node (lf 67626206978075) (lf 74774709846024) (lf 67626206978075) (lf 67626206978075)) (node (lf 3326211) (lf 7453250302382673575962) (lf 3326211) (lf 3326211))) (node (node (lf 52231030431771) (lf 918834390481076278) (lf 52231030431771) (lf 52231030431771)) (node (lf 696397) (lf 8043735281518988918842) (lf 696397) (lf 696397)) (node (lf 14967070927) (lf 675618012786769934) (lf 14967070927) (lf 14967070927)) (node (lf 3522863) (lf 137453047332946) (lf 3522863) (lf 3522863)))) (node (node (node (lf 40133852274697) (lf 3408249) (lf 134153707110470) (lf 40133852274697)) (node (lf 131403384971407) (lf 6346364587667236257808) (lf 131403384971407) (lf 131403384971407)) (node (lf 131406606491791) (lf 909815645750247450) (lf 131406606491791) (lf 131406606491791)) (node (lf 1144046262788145326) (lf 13556596756) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 44531361898505) (lf 918823944382414872) (lf 44531361898505) (lf 44531361898505)) (node (lf 8120639543) (lf 7600833261072361553944) (lf 8120639543) (lf 8120639543)) (node (lf 47834326425623) (lf 1126015366369067090) (lf 47834326425623) (lf 47834326425623)) (node (lf 1135045111048782010) (lf 765694407944257558) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 972878685320454294) (lf 1116985077504344104) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4228341815) (lf 7379472335485979164702) (lf 4228341815) (lf 4228341815)) (node (lf 122610245066907) (lf 1125974681821560840) (lf 122610245066907) (lf 122610245066907)) (node (lf 3457297) (lf 8781596019677272358938) (lf 3457297) (lf 3457297))) (node (node (lf 8191075032088930599054) (lf 954865386523361338) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 5973286983) (lf 765700456466169864) (lf 5973286983) (lf 5973286983)) (node (lf 106390194915959185433296928) (lf 9224065669270903930894) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3473729) (lf 7919255590) (lf 3473729) (lf 3473729)))) (node (node (node (lf 900812294115631236) (lf 3473789) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 3288670225) (lf 8043483056850111528976) (lf 3288670225) (lf 3288670225)) (node (lf 5436416017) (lf 13556596769) (lf 5436416017) (lf 5436416017)) (node (lf 137455330025682) (lf 16374972436) (lf 137455330025682) (lf 137455330025682))) (node (node (lf 7674566190327676371080) (lf 810737553593761820) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 9150418326558640242840) (lf 7822257240352062128152) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8191327264458147414166) (lf 8781289765007005958152) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445872513900345000124) (lf 1098989369819742230) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 120407060603027) (lf 1144008874291871788) (lf 120407060603027) (lf 120407060603027)) (node (lf 17114325175) (lf 9150422816960100646942) (lf 17114325175) (lf 17114325175)) (node (lf 6241869901) (lf 84671790792716) (lf 6241869901) (lf 6241869901)) (node (lf 3293467) (lf 1998886) (lf 3293467) (lf 3293467))) (node (node (lf 161631833489447) (lf 1135017068199903304) (lf 161631833489447) (lf 161631833489447)) (node (lf 181425459003467) (lf 88520081588236) (lf 181425459003467) (lf 181425459003467)) (node (lf 1892547) (lf 134149948358670) (lf 1892547) (lf 1892547)) (node (lf 3244363) (lf 1126030756914511910) (lf 3244363) (lf 3244363)))) (node (node (node (lf 95118293082253) (lf 774708755769425936) (lf 95118293082253) (lf 95118293082253)) (node (lf 168228903354419) (lf 7896107262643771342864) (lf 168228903354419) (lf 168228903354419)) (node (lf 185823505580115) (lf 115459526115366) (lf 185823505580115) (lf 185823505580115)) (node (lf 1684415537923153974) (lf 6272586621870053474326) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1237015) (lf 783715955963707422) (lf 1237015) (lf 1237015)) (node (lf 138001394393259) (lf 9297870667660967264284) (lf 138001394393259) (lf 138001394393259)) (node (lf 14564384981) (lf 93467615510536) (lf 14564384981) (lf 14564384981)) (node (lf 1153061708313116862) (lf 108861986488346) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 85837127663781805736280084) (lf 1135014320159031342) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548449) (lf 7527055302971760164908) (lf 1548449) (lf 1548449)) (node (lf 16980353229) (lf 765688905822715916) (lf 16980353229) (lf 16980353229)) (node (lf 3326247) (lf 966706) (lf 3326247) (lf 3326247))) (node (node (lf 95669055742114) (lf 1144027565989544014) (lf 95669055742114) (lf 95669055742114)) (node (lf 14027432077) (lf 945844441963970574) (lf 14027432077) (lf 14027432077)) (node (lf 16711753897) (lf 8781541969884674048014) (lf 16711753897) (lf 16711753897)) (node (lf 3359063) (lf 9224281857446180896810) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1409359877) (lf 3408241) (lf 115456640434226) (lf 1409359877)) (node (lf 25841409253391) (lf 1117012565295038554) (lf 25841409253391) (lf 25841409253391)) (node (lf 131405666967751) (lf 88520752676886) (lf 131405666967751) (lf 131405666967751)) (node (lf 1648386740367253582) (lf 945838390622994452) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 96217938927759) (lf 734173610880778264) (lf 96217938927759) (lf 96217938927759)) (node (lf 65424633159703) (lf 7379409281792660979736) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269854716114) (lf 1071965573770756166) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1702429936633724986) (lf 909809593067290646) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1253401) (lf 774711505823563816) (lf 1253401) (lf 1253401)) (node (lf 12685107381) (lf 9371783744745506291740) (lf 12685107381) (lf 12685107381)) (node (lf 50033349713947) (lf 765686711362863112) (lf 50033349713947) (lf 50033349713947)) (node (lf 3514795) (lf 9224137733462011756570) (lf 3514795) (lf 3514795))) (node (node (lf 86441664369572614550798350) (lf 954870335600754742) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1459212463857270788) (lf 9298140900131284402234) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 17114587351) (lf 8781325797102559870990) (lf 17114587351) (lf 17114587351)) (node (lf 3309875) (lf 1998966) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9740205143287027277828) (lf 3506553) (lf 1071967769908330570) (lf 9740205143287027277828)) (node (lf 1071953480082866318) (lf 7379382255796850196496) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 8781650092566125297806) (lf 88521021767706) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1657395039200722992) (lf 966676) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 82209907429036952849072140) (lf 963877532842246168) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825541145) (lf 6862972505321892069400) (lf 3825541145) (lf 3825541145)) (node (lf 65426780905495) (lf 630578717172793352) (lf 65426780905495) (lf 65426780905495)) (node (lf 1711438235534573628) (lf 945838390623223830) (lf 1711438235534573628) (lf 1711438235534573628))) (node (node (lf 32437673631771) (lf 810742501865848876) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228309039) (lf 7379481342685233922078) (lf 4228309039) (lf 4228309039)) (node (lf 138003407855819) (lf 639588120819515404) (lf 138003407855819) (lf 138003407855819)) (node (lf 3277077) (lf 1099009161297772570) (lf 3277077) (lf 3277077))) (node (node (lf 1318945) (lf 1080966176089964602) (lf 1318945) (lf 1318945)) (node (lf 14027399367) (lf 909815644542287880) (lf 14027399367) (lf 14027399367)) (node (lf 2105567) (lf 108861181181966) (lf 2105567) (lf 2105567)) (node (lf 3178821) (lf 108859570569254) (lf 3178821) (lf 3178821)))) (node (node (node (lf 24740152582149) (lf 3383707) (lf 24740152582149) (lf 24740152582149)) (node (lf 11879702697) (lf 7379409277394614468624) (lf 11879702697) (lf 11879702697)) (node (lf 16174948559) (lf 14093918290) (lf 16174948559) (lf 16174948559)) (node (lf 136905641074869) (lf 134153706717204) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10403111059) (lf 918823944650850332) (lf 10403111059) (lf 10403111059)) (node (lf 67624059232299) (lf 9298122867041077215256) (lf 67624059232299) (lf 67624059232299)) (node (lf 999917328870719638) (lf 82472499068936) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 69826975227999) (lf 1098993767866318870) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 837756402579759250) (lf 900815593925050414) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9371806279240076607646) (lf 7600977379558972555294) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8389369941) (lf 9395552268) (lf 8389369941) (lf 8389369941)) (node (lf 3440925) (lf 108863060230186) (lf 3440925) (lf 3440925))) (node (node (lf 31338833174537) (lf 981896879892283468) (lf 31338833174537) (lf 31338833174537)) (node (lf 113263389532354) (lf 945844441829752844) (lf 113263389532354) (lf 113263389532354)) (node (lf 1597603) (lf 7453250295785603809294) (lf 1597603) (lf 1597603)) (node (lf 3391821) (lf 891806189405749290) (lf 3391821) (lf 3391821)))) (node (node (node (lf 112710479093893) (lf 819744752043212816) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339638579221) (lf 6198808653873847435288) (lf 31339638579221) (lf 31339638579221)) (node (lf 120410953375891) (lf 93469293297706) (lf 120410953375891) (lf 120410953375891)) (node (lf 1693423836756623416) (lf 8781343815899115896854) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 47832447049751) (lf 837759151492251678) (lf 47832447049751) (lf 47832447049751)) (node (lf 855787295844155546) (lf 8043537106642709839900) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14564368585) (lf 115457848393736) (lf 14564368585) (lf 14564368585)) (node (lf 1056881) (lf 16375824410) (lf 1056881) (lf 1056881))) (node (node (lf 121506572230797) (lf 900818892459933748) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105529) (lf 9298113870836938735660) (lf 2105529) (lf 2105529)) (node (lf 1826911) (lf 1125976880844259340) (lf 1826911) (lf 1826911)) (node (lf 3522857) (lf 130855172161606) (lf 3522857) (lf 3522857))) (node (node (lf 1351112876781576234) (lf 981901280086278228) (lf 1351112876781576234) (lf 1351112876781576234)) (node (lf 44535523139655) (lf 270356) (lf 44535523139655) (lf 44535523139655)) (node (lf 136354878521512) (lf 909805197973864462) (lf 136354878521512) (lf 136354878521512)) (node (lf 3391835) (lf 9224317886243199926314) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 172037) (lf 3506545) (lf 16375529522) (lf 172037)) (node (lf 61026049777679) (lf 1135039058432458864) (lf 61026049777679) (lf 61026049777679)) (node (lf 131405532717255) (lf 945844442500841494) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203907735759) (lf 10334978068) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 95668115996815) (lf 878296495538143256) (lf 95668115996815) (lf 95668115996815)) (node (lf 104465954168982) (lf 7895918115857467949080) (lf 104465954168982) (lf 104465954168982)) (node (lf 1761367) (lf 945866983227408458) (lf 1761367) (lf 1761367)) (node (lf 139105067229403) (lf 82471291240470) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 84628054252200188107210760) (lf 837761900606865448) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685058221) (lf 8043735265026314502172) (lf 12685058221) (lf 12685058221)) (node (lf 104576584825608357357895706) (lf 74774709944328) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3178765) (lf 84670314594330) (lf 3178765) (lf 3178765))) (node (node (lf 122606218076311) (lf 981891933365026870) (lf 122606218076311) (lf 122606218076311)) (node (lf 179226167279687) (lf 630578723279699976) (lf 179226167279687) (lf 179226167279687)) (node (lf 17114587295) (lf 693632410490978318) (lf 17114587295) (lf 17114587295)) (node (lf 3359031) (lf 945849385739436070) (lf 3359031) (lf 3359031)))) (node (node (node (lf 110510650499205) (lf 3244411) (lf 1126034061355073618) (lf 110510650499205)) (node (lf 1450033) (lf 7895891089861657165840) (lf 1450033) (lf 1450033)) (node (lf 5436465229) (lf 11408850977) (lf 5436465229) (lf 5436465229)) (node (lf 16175194321) (lf 16374874132) (lf 16175194321) (lf 16175194321))) (node (node (lf 97316511015053) (lf 1134996726496591896) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416639129) (lf 7822203197156533583896) (lf 12416639129) (lf 12416639129)) (node (lf 119311441748167) (lf 5682236760618164142088) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980599029) (lf 1125982378402398230) (lf 16980599029) (lf 16980599029))) (node (node (lf 1270046982769180699) (lf 918828892922937388) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 8523341871) (lf 8043591150937750011934) (lf 8523341871) (lf 8523341871)) (node (lf 9224371956933029675210) (lf 76969169551372) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326231) (lf 1126034057596977178) (lf 3326231) (lf 3326231))) (node (node (lf 270353) (lf 918844286085726280) (lf 270353) (lf 270353)) (node (lf 13490512009) (lf 1125988426656464904) (lf 13490512009) (lf 13490512009)) (node (lf 2105565) (lf 16375726094) (lf 2105565) (lf 2105565)) (node (lf 3211591) (lf 111058593857574) (lf 3211591) (lf 3211591)))) (node (node (node (lf 42334217805837) (lf 3506559) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879686289) (lf 6420223621556246741008) (lf 11879686289) (lf 11879686289)) (node (lf 14027432081) (lf 1998977) (lf 14027432081) (lf 14027432081)) (node (lf 1117027414004367540) (lf 134154512121876) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 29139004497941) (lf 981874339434151964) (lf 29139004497941) (lf 29139004497941)) (node (lf 32439015923739) (lf 6862900449926877265948) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120901719) (lf 7305586267904576503816) (lf 8120901719) (lf 8120901719)) (node (lf 115457138711701987074490430) (lf 1071939182606008342) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 981886983952621714) (lf 954870335063883822) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 401441) (lf 9150566932148176764958) (lf 401441) (lf 401441)) (node (lf 8389369885) (lf 111060070252556) (lf 8389369885) (lf 8389369885)) (node (lf 3440927) (lf 16375955498) (lf 3440927) (lf 3440927))) (node (node (lf 12416524425) (lf 1144026466477916236) (lf 12416524425) (lf 12416524425)) (node (lf 5167996941) (lf 1125988426924900364) (lf 5167996941) (lf 5167996941)) (node (lf 16040911047) (lf 765690009897746446) (lf 16040911047) (lf 16040911047)) (node (lf 3162451) (lf 93466407616554) (lf 3162451) (lf 3162451)))) (node (node (node (lf 918828891648401540) (lf 927831143100301328) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12617973941) (lf 7379400274593406222360) (lf 12617973941) (lf 12617973941)) (node (lf 8929188018558074372242) (lf 134151828414506) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712114393) (lf 93468555034646) (lf 16712114393) (lf 16712114393))) (node (node (lf 100615582834835) (lf 918823944785068062) (lf 100615582834835) (lf 100615582834835)) (node (lf 1126004372998013082) (lf 7527055294175667142684) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 14564270233) (lf 137448081276936) (lf 14564270233) (lf 14564270233)) (node (lf 3162371) (lf 84665751093274) (lf 3162371) (lf 3162371))) (node (node (lf 990879889489084556) (lf 963869287243235380) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1663171) (lf 8043618185729653817398) (lf 1663171) (lf 1663171)) (node (lf 6376087583) (lf 9529622542) (lf 6376087583) (lf 6376087583)) (node (lf 3309867) (lf 115462277578826) (lf 3309867) (lf 3309867))) (node (node (lf 11879686315) (lf 1144030864524427348) (lf 11879686315) (lf 11879686315)) (node (lf 61028197556295) (lf 93469293232148) (lf 61028197556295) (lf 61028197556295)) (node (lf 16174915757) (lf 945833994992893966) (lf 16174915757) (lf 16174915757)) (node (lf 3440993) (lf 1126034058670719018) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 1335429) (lf 3211631) (lf 108859570569266) (lf 1335429)) (node (lf 12684992653) (lf 1080981571400237142) (lf 12684992653) (lf 12684992653)) (node (lf 61028197523471) (lf 111061479538708) (lf 61028197523471) (lf 61028197523471)) (node (lf 16913105068) (lf 1125977980356444174) (lf 16913105068) (lf 16913105068))) (node (node (lf 43432789811215) (lf 981874338628845584) (lf 43432789811215) (lf 43432789811215)) (node (lf 31339772796967) (lf 8855139800492854706200) (lf 31339772796967) (lf 31339772796967)) (node (lf 51132995624981) (lf 16375881778) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056315) (lf 130851950936086) (lf 2056315) (lf 2056315))) (node (node (lf 118208171532435) (lf 963859941058854942) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389107771) (lf 7527109337371195686940) (lf 8389107771) (lf 8389107771)) (node (lf 51133398278171) (lf 945830694041731080) (lf 51133398278171) (lf 51133398278171)) (node (lf 3285391) (lf 84670314496026) (lf 3285391) (lf 3285391))) (node (node (lf 17044242358287) (lf 1144013272338382900) (lf 17044242358287) (lf 17044242358287)) (node (lf 696393) (lf 8043681238323460374586) (lf 696393) (lf 696393)) (node (lf 6375989279) (lf 82472901722126) (lf 6375989279) (lf 6375989279)) (node (lf 3522861) (lf 130855977467986) (lf 3522861) (lf 3522861)))) (node (node (node (lf 40133315338245) (lf 3309943) (lf 945864781318471750) (lf 40133315338245)) (node (lf 131403519221903) (lf 5756068777307456864272) (lf 131403519221903) (lf 131403519221903)) (node (lf 131406606491847) (lf 765700457674129434) (lf 131406606491847) (lf 131406606491847)) (node (lf 1144046262788341966) (lf 11408850964) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1187857) (lf 837759151089598488) (lf 1187857) (lf 1187857)) (node (lf 3825655861) (lf 6420223625954293252120) (lf 3825655861) (lf 3825655861)) (node (lf 52232641470535) (lf 134154512769106) (lf 52232641470535) (lf 52232641470535)) (node (lf 1144052860663513306) (lf 7748398205363540017174) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 119309428007049) (lf 963862690173468712) (lf 119309428007049) (lf 119309428007049)) (node (lf 16980091037) (lf 9371927859933582409756) (lf 16980091037) (lf 16980091037)) (node (lf 121510733373595) (lf 8781559980984648679432) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293455) (lf 9224263834251578359834) (lf 3293455) (lf 3293455))) (node (node (lf 122606218043535) (lf 900822190994817082) (lf 122606218043535) (lf 122606218043535)) (node (lf 1035945575865442498) (lf 10805641224) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 761889) (lf 7748326143371455447054) (lf 761889) (lf 761889)) (node (lf 3375425) (lf 108856349179942) (lf 3375425) (lf 3375425)))) (node (node (node (lf 110512261243017) (lf 3391869) (lf 137455329034358) (lf 110512261243017)) (node (lf 3288703017) (lf 6862891436130552741904) (lf 3288703017) (lf 3288703017)) (node (lf 7583965261) (lf 13288128545) (lf 7583965261) (lf 7583965261)) (node (lf 16846332147) (lf 134151827439636) (lf 16846332147) (lf 16846332147))) (node (node (lf 97316510998665) (lf 774708756574732316) (lf 97316510998665) (lf 97316510998665)) (node (lf 12416524441) (lf 7379535382582227583000) (lf 12416524441) (lf 12416524441)) (node (lf 118211661586583) (lf 7305550239107557474312) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980549853) (lf 9224263832052555104278) (lf 16980549853) (lf 16980549853))) (node (node (lf 102815008792731) (lf 1080958479508570156) (lf 102815008792731) (lf 102815008792731)) (node (lf 17114325179) (lf 7822257243650597011486) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956382669815962) (lf 7305586270103599759372) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522841) (lf 13556596774) (lf 3522841) (lf 3522841))) (node (node (lf 1400995) (lf 981894680869027912) (lf 1400995) (lf 1400995)) (node (lf 50033081294923) (lf 725164211797442572) (lf 50033081294923) (lf 50033081294923)) (node (lf 1712289) (lf 909805195020779534) (lf 1712289) (lf 1712289)) (node (lf 3457353) (lf 1126015363751493670) (lf 3457353) (lf 3457353)))) (node (node (node (lf 86321394720901) (lf 734173610343907344) (lf 86321394720901) (lf 86321394720901)) (node (lf 8855234388183685070992) (lf 7896026197850478526480) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1728595) (lf 16778215457) (lf 1728595) (lf 1728595)) (node (lf 66528440148023) (lf 137455329034260) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 46732801187861) (lf 756694358199435294) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124558541550665754) (lf 8043492070646436053020) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120901705) (lf 84671522357256) (lf 8120901705) (lf 8120901705)) (node (lf 1153061709118554302) (lf 10335076378) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 51129237069837) (lf 1080959579020197934) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564833) (lf 7379517376979811090472) (lf 1564833) (lf 1564833)) (node (lf 14832804045) (lf 137448349712396) (lf 14832804045) (lf 14832804045)) (node (lf 3227943) (lf 14093533234) (lf 3227943) (lf 3227943))) (node (node (lf 163831125213227) (lf 1080977171206242382) (lf 163831125213227) (lf 163831125213227)) (node (lf 14832738507) (lf 88520215904270) (lf 14832738507) (lf 14832738507)) (node (lf 16712081609) (lf 134149948456974) (lf 16712081609) (lf 16712081609)) (node (lf 3342675) (lf 8781559999676346351658) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 106663500726404) (lf 3309935) (lf 111058593857586) (lf 106663500726404)) (node (lf 26941189349391) (lf 1144031964036055126) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912858300615) (lf 137449758998548) (lf 114912858300615) (lf 114912858300615)) (node (lf 69826572574767) (lf 82466727706644) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1216014782356914191) (lf 1144003925214478352) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 65424633258023) (lf 6420178589958019465240) (lf 65424633258023) (lf 65424633258023)) (node (lf 134705007206611) (lf 909835981346619425) (lf 134705007206611) (lf 134705007206611)) (node (lf 69827243499579) (lf 765694402843951126) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 963870386017198226) (lf 1116982328389730334) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4094009373) (lf 8855274910680699322396) (lf 4094009373) (lf 4094009373)) (node (lf 67626341195859) (lf 1125974681820905480) (lf 67626341195859) (lf 67626341195859)) (node (lf 3350935) (lf 7748398207562563272730) (lf 3350935) (lf 3350935))) (node (node (lf 86440483642843358226989070) (lf 927841589735833654) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 5704884229) (lf 9371900854828492554298) (lf 5704884229) (lf 5704884229)) (node (lf 17114587355) (lf 7305586271203111387150) (lf 17114587355) (lf 17114587355)) (node (lf 3195187) (lf 16376512622) (lf 3195187) (lf 3195187)))) (node (node (node (lf 40134926016521) (lf 3424633) (lf 1126008766682021958) (lf 40134926016521)) (node (lf 131404458745999) (lf 6420151563962208682000) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781650092566125297862) (lf 945844442769276954) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1144045712428351662) (lf 14093533204) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 44531361882121) (lf 927831143637172248) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825639465) (lf 7822194189957278826520) (lf 3825639465) (lf 3825639465)) (node (lf 65426781003799) (lf 16375881846) (lf 65426781003799) (lf 65426781003799)) (node (lf 1144052310303523002) (lf 9224137731262988501014) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 7969822190145161576584) (lf 1134999476013858856) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4228341807) (lf 7527046288075924013086) (lf 4228341807) (lf 4228341807)) (node (lf 138003676356811) (lf 78074720927756) (lf 138003676356811) (lf 138003676356811)) (node (lf 3490065) (lf 1098993768134754330) (lf 3490065) (lf 3490065))) (node (node (lf 8191210140627843104918) (lf 963872585778118714) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4899528713) (lf 88519813251080) (lf 4899528713) (lf 4899528713)) (node (lf 1827037) (lf 9529769998) (lf 1827037) (lf 1827037)) (node (lf 3506497) (lf 909835981346619430) (lf 3506497) (lf 3506497)))) (node (node (node (lf 900812294652502148) (lf 3506557) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 7583703081) (lf 6346391609265000529936) (lf 7583703081) (lf 7583703081)) (node (lf 7583965201) (lf 13557309514) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028083) (lf 7919255572) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 7674638256168252850316) (lf 819744752848519196) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1531963) (lf 7896044216647034552344) (lf 1531963) (lf 1531963)) (node (lf 999917878962176150) (lf 9224011622776840503304) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 2089087) (lf 909809596020375574) (lf 2089087) (lf 2089087))) (node (node (lf 120409073885339) (lf 810743601377476654) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819226783) (lf 9297996769550045495326) (lf 12819226783) (lf 12819226783)) (node (lf 8389369947) (lf 693631311784656908) (lf 8389369947) (lf 8389369947)) (node (lf 3326235) (lf 966694) (lf 3326235) (lf 3326235))) (node (node (lf 161631833538599) (lf 1144024267454660680) (lf 161631833538599) (lf 161631833538599)) (node (lf 181425459019851) (lf 765700456734605324) (lf 181425459019851) (lf 181425459019851)) (node (lf 1892515) (lf 78073244729358) (lf 1892515) (lf 1892515)) (node (lf 3260747) (lf 16375529510) (lf 3260747) (lf 3260747)))) (node (node (node (lf 112710479126669) (lf 783715955024183312) (lf 112710479126669) (lf 112710479126669)) (node (lf 168229171789875) (lf 8043681215233716191248) (lf 168229171789875) (lf 168229171789875)) (node (lf 185823505596499) (lf 130852689133606) (lf 185823505596499) (lf 185823505596499)) (node (lf 1684412239320891446) (lf 693636809342795798) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 30238650343447) (lf 878297595452440606) (lf 30238650343447) (lf 30238650343447)) (node (lf 138001394393243) (lf 9371657643955939688476) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564384969) (lf 9127215112) (lf 14564384969) (lf 14564384969)) (node (lf 1056895) (lf 111061009776666) (lf 1056895) (lf 1056895))) (node (node (lf 85837127663781805736280076) (lf 1144009973803499566) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 2105533) (lf 6862999537914772619308) (lf 2105533) (lf 2105533)) (node (lf 14832738461) (lf 765688910386118668) (lf 14832738461) (lf 14832738461)) (node (lf 3375401) (lf 16778215474) (lf 3375401) (lf 3375401))) (node (node (lf 102266125508770) (lf 963886879429279828) (lf 102266125508770) (lf 102266125508770)) (node (lf 14832738445) (lf 134151224279054) (lf 14832738445) (lf 14832738445)) (node (lf 136355549855944) (lf 891790799464349710) (lf 136355549855944) (lf 136355549855944)) (node (lf 3424599) (lf 8781596028473365381162) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 73733) (lf 3441009) (lf 134156391399474) (lf 73733)) (node (lf 61026049810471) (lf 1135026963804553306) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912858267791) (lf 88520752775190) (lf 114912858267791) (lf 114912858267791)) (node (lf 1648386740367253550) (lf 1071939182068416532) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 113810124972175) (lf 878288798956634136) (lf 113810124972175) (lf 113810124972175)) (node (lf 93696104730989123407757334) (lf 7526983234382605828120) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134154915848402) (lf 134153707462726) (lf 134154915848402) (lf 134154915848402)) (node (lf 140204713140467) (lf 945838390623125526) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 13745439023113) (lf 783718705078321192) (lf 13745439023113) (lf 13745439023113)) (node (lf 12685107373) (lf 7822338307344378200092) (lf 12685107373) (lf 12685107373)) (node (lf 67626072694811) (lf 9224137723566407106568) (lf 67626072694811) (lf 67626072694811)) (node (lf 3547567) (lf 891797393312727066) (lf 3547567) (lf 3547567))) (node (node (lf 86441664369572614550765582) (lf 963870386754863158) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1630279) (lf 9371927876426256826426) (lf 1630279) (lf 1630279)) (node (lf 14967038111) (lf 675618017350172686) (lf 14967038111) (lf 14967038111)) (node (lf 3326259) (lf 16779214970) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9740205152083120300036) (lf 3539321) (lf 1126010965705277514) (lf 9740205152083120300036)) (node (lf 8781505959783715651726) (lf 7526956208386795044880) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8781650092566125265038) (lf 1125988427864424474) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577380161132323012656) (lf 16778215444) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 82209907429036952849072136) (lf 981874339165716504) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8120639513) (lf 7379481339386699038744) (lf 8120639513) (lf 8120639513)) (node (lf 103366625961301253300994070) (lf 630578717978099720) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 14020102025499227422780) (lf 1071939182068645910) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 50029859676187) (lf 819749701120606252) (lf 50029859676187) (lf 50029859676187)) (node (lf 4228309023) (lf 7527055295275178770462) (lf 4228309023) (lf 4228309023)) (node (lf 120410684874907) (lf 675616911396077580) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211543) (lf 1071941381629263898) (lf 3211543) (lf 3211543))) (node (node (lf 270367) (lf 1116994973108994106) (lf 270367) (lf 270367)) (node (lf 114912455614601) (lf 945844441561317384) (lf 114912455614601) (lf 114912455614601)) (node (lf 1826977) (lf 111060204470286) (lf 1826977) (lf 1826977)) (node (lf 3293509) (lf 1126008766681628710) (lf 3293509) (lf 3293509)))) (node (node (node (lf 24740957921293) (lf 3408255) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879702673) (lf 7526983229984559317008) (lf 11879702673) (lf 11879702673)) (node (lf 14027448465) (lf 15973228654) (lf 14027448465) (lf 14027448465)) (node (lf 139104664330421) (lf 108859570569236) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14161207443) (lf 927831143905607708) (lf 14161207443) (lf 14161207443)) (node (lf 67624059232283) (lf 6198817663272125448220) (lf 67624059232283) (lf 67624059232283)) (node (lf 1777753) (lf 675614713446580232) (lf 1777753) (lf 1777753)) (node (lf 115457138711704186634747966) (lf 945838393039405078) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 981871590655615122) (lf 918829992434565166) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 516129) (lf 8043699237328807100446) (lf 516129) (lf 516129)) (node (lf 6241820701) (lf 93467883945996) (lf 6241820701) (lf 6241820701)) (node (lf 3473693) (lf 111062083518506) (lf 3473693) (lf 3473693))) (node (node (lf 10920724719606218145800) (lf 1080976071694614604) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 119860459299010) (lf 1157540562351046668) (lf 119860459299010) (lf 119860459299010)) (node (lf 133056343589026) (lf 7748398200965493506062) (lf 133056343589026) (lf 133056343589026)) (node (lf 3457357) (lf 945849385739501610) (lf 3457357) (lf 3457357)))) (node (node (node (lf 112711552966797) (lf 837759150552727568) (lf 112711552966797) (lf 112711552966797)) (node (lf 33538661834773) (lf 6346382606463792283672) (lf 33538661834773) (lf 33538661834773)) (node (lf 133605092909203) (lf 891806195512819754) (lf 133605092909203) (lf 133605092909203)) (node (lf 13872528070710259286072) (lf 693636813906198550) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1252030385236410391) (lf 878304192522305566) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1126004373065261226) (lf 6862963500321660567580) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 16711885013) (lf 130851011411976) (lf 16711885013) (lf 16711885013)) (node (lf 2105599) (lf 10335731738) (lf 2105599) (lf 2105599))) (node (node (lf 121508719730843) (lf 918833290969448500) (lf 121508719730843) (lf 121508719730843)) (node (lf 1450145) (lf 8043618184630142189620) (lf 1450145) (lf 1450145)) (node (lf 6376087639) (lf 891789699952721932) (lf 6376087639) (lf 6376087639)) (node (lf 3195179) (lf 16376184902) (lf 3195179) (lf 3195179))) (node (node (lf 11068316686594672508940) (lf 1080980469741125716) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 61028331806795) (lf 1318932) (lf 61028331806795) (lf 61028331806795)) (node (lf 136355549610152) (lf 9224281842053018107918) (lf 136355549610152) (lf 136355549610152)) (node (lf 3318163) (lf 1071950177722286122) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 9463472261) (lf 3539313) (lf 137447141720114) (lf 9463472261)) (node (lf 91277957943850287122169870) (lf 1144046257687216240) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 113813078204559) (lf 134151224344598) (lf 113813078204559) (lf 113813078204559)) (node (lf 140203907735727) (lf 84665750994964) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 113260302041231) (lf 783715955561054232) (lf 113260302041231) (lf 113260302041231)) (node (lf 12349530262) (lf 8043492068447412797464) (lf 12349530262) (lf 12349530262)) (node (lf 48934106587207) (lf 134153975185441) (lf 48934106587207) (lf 48934106587207)) (node (lf 139105067229371) (lf 1125982378402299926) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 84628054252200188107194376) (lf 900812295390167080) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12685058205) (lf 9298113862040845713436) (lf 12685058205) (lf 12685058205)) (node (lf 121510733439179) (lf 1125974681821003784) (lf 121510733439179) (lf 121510733439179)) (node (lf 3244301) (lf 1125984577425653786) (lf 3244301) (lf 3244301))) (node (node (lf 105014032031887) (lf 1080963977066709046) (lf 105014032031887) (lf 105014032031887)) (node (lf 179226167328839) (lf 725157614459142152) (lf 179226167328839) (lf 179226167328839)) (node (lf 9371950412022486253726) (lf 6272586617472006963214) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3359035) (lf 1071950177184858150) (lf 3359035) (lf 3359035)))) (node (node (node (lf 92919001325701) (lf 3277179) (lf 1126015363751788626) (lf 92919001325701)) (node (lf 3288719405) (lf 8043465042451602014224) (lf 3288719405) (lf 3288719405)) (node (lf 5436465225) (lf 11409825834) (lf 5436465225) (lf 5436465225)) (node (lf 16175194289) (lf 7919157268) (lf 16175194289) (lf 16175194289))) (node (node (lf 114908697059469) (lf 1144003925751349272) (lf 114908697059469) (lf 114908697059469)) (node (lf 16711622839) (lf 7379508360984463310872) (lf 16711622839) (lf 16711622839)) (node (lf 119311441748119) (lf 78074452492296) (lf 119311441748119) (lf 119311441748119)) (node (lf 139105067245789) (lf 7453376400973216923670) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1270064574955225115) (lf 927836092177694764) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 8523341855) (lf 7379517371482252951582) (lf 8523341855) (lf 8523341855)) (node (lf 8191345281055680184474) (lf 134149813993484) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3375385) (lf 1125984577426210842) (lf 3375385) (lf 3375385))) (node (node (lf 1319071) (lf 918844288233209928) (lf 1319071) (lf 1319071)) (node (lf 14027399305) (lf 725157614727577612) (lf 14027399305) (lf 14027399305)) (node (lf 1810593) (lf 9530425358) (lf 1810593) (lf 1810593)) (node (lf 3227975) (lf 1126010965704917030) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9887652997286160605188) (lf 3539327) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 16174686381) (lf 6420241635954756255760) (lf 16174686381) (lf 16174686381)) (node (lf 16174948553) (lf 2105588) (lf 16174948553) (lf 16174948553)) (node (lf 1135041812513849524) (lf 115456640434196) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 46731190542357) (lf 1080953531236483100) (lf 46731190542357) (lf 46731190542357)) (node (lf 67623924949035) (lf 7379409283991684235292) (lf 67623924949035) (lf 67623924949035)) (node (lf 5973401625) (lf 7453160220494521352200) (lf 5973401625) (lf 5973401625)) (node (lf 140204578824415) (lf 9224443976037650251798) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1286173) (lf 963865988708352046) (lf 1286173) (lf 1286173)) (node (lf 96718788214909369626001440) (lf 9298140884738121613342) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832853205) (lf 115458116829196) (lf 14832853205) (lf 14832853205)) (node (lf 3473695) (lf 11409473578) (lf 3473695) (lf 3473695))) (node (node (lf 101166882300040) (lf 954876381639639118) (lf 101166882300040) (lf 101166882300040)) (node (lf 51132458688525) (lf 725164211931660302) (lf 51132458688525) (lf 51132458688525)) (node (lf 16712081639) (lf 9224137726864941989902) (lf 16712081639) (lf 16712081639)) (node (lf 3195219) (lf 7748524317148222898218) (lf 3195219) (lf 3195219)))) (node (node (node (lf 918828892453732493) (lf 954852740864573456) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 134153036562613) (lf 7526974227183351070744) (lf 134153036562613) (lf 134153036562613)) (node (lf 8929206032956583854226) (lf 1125993376136511530) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712114361) (lf 10066739222) (lf 16712114361) (lf 16712114361))) (node (node (lf 100615985504407) (lf 918841536971112478) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548349) (lf 7600842270470639566876) (lf 1548349) (lf 1548349)) (node (lf 16711884953) (lf 765686706262556680) (lf 16711884953) (lf 16711884953)) (node (lf 3195139) (lf 909811792090546202) (lf 3195139) (lf 3195139))) (node (node (lf 990895282853224602) (lf 981883685752750132) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1728707) (lf 9371783759039157452854) (lf 1728707) (lf 1728707)) (node (lf 6376054863) (lf 78068681179150) (lf 6376054863) (lf 6376054863)) (node (lf 3326251) (lf 130855440597066) (lf 3326251) (lf 3326251))) (node (node (lf 103915460059277) (lf 1144030866671910996) (lf 103915460059277) (lf 103915460059277)) (node (lf 43435743043599) (lf 141298653020180) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980222125) (lf 9224317870850037137422) (lf 16980222125) (lf 16980222125)) (node (lf 3473761) (lf 1125993373519233066) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 1597573) (lf 3244399) (lf 1126008766681628722) (lf 1597573)) (node (lf 846773498580123788) (lf 1117010366271782998) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 100948774286038799349235726) (lf 115459526115348) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 138554572898476) (lf 10066509844) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 43433863553039) (lf 1080953530431176720) (lf 43433863553039) (lf 43433863553039)) (node (lf 65424767508531) (lf 9371648634557661675544) (lf 65424767508531) (lf 65424767508531)) (node (lf 5704933397) (lf 7919255585) (lf 5704933397) (lf 5704933397)) (node (lf 69827377979483) (lf 16375791638) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 118209782210711) (lf 963877533244899358) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094074925) (lf 7822257242551085383708) (lf 4094074925) (lf 4094074925)) (node (lf 67626206978123) (lf 1071931485487153160) (lf 67626206978123) (lf 67626206978123)) (node (lf 3293443) (lf 1125984577425555482) (lf 3293443) (lf 3293443))) (node (node (lf 52228882915351) (lf 837769597188259894) (lf 52228882915351) (lf 52228882915351)) (node (lf 5704851461) (lf 8043699252721969889338) (lf 5704851461) (lf 5704851461)) (node (lf 8523603999) (lf 675618011981463566) (lf 8523603999) (lf 8523603999)) (node (lf 3359023) (lf 16376283218) (lf 3359023) (lf 3359023)))) (node (node (node (lf 22541666164741) (lf 3342711) (lf 9224317901636362715206) (lf 22541666164741)) (node (lf 105015105904783) (lf 5829855753602429288464) (lf 105015105904783) (lf 105015105904783)) (node (lf 122609439662223) (lf 88521021210650) (lf 122609439662223) (lf 122609439662223)) (node (lf 1144046262788341934) (lf 409620) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 9346855575561) (lf 878304192119652376) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825655849) (lf 7379472332187444281368) (lf 3825655849) (lf 3825655849)) (node (lf 52232641470487) (lf 115459526410322) (lf 52232641470487) (lf 52232641470487)) (node (lf 1144052860663513274) (lf 8781415873493153955862) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 828750302635278472) (lf 981877088682983464) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9298010295745849426076) (lf 8043537107742221467678) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 122610245066955) (lf 945830696458010632) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375377) (lf 909811795043631130) (lf 3375377) (lf 3375377))) (node (node (lf 122608365592727) (lf 918836589504331834) (lf 122608365592727) (lf 122608365592727)) (node (lf 1646665) (lf 9127862280) (lf 1646665) (lf 1646665)) (node (lf 729121) (lf 8781343811501069385742) (lf 729121) (lf 729121)) (node (lf 3408193) (lf 130849266090022) (lf 3408193) (lf 3408193)))) (node (node (node (lf 756688309946753156) (lf 3416479) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 3288702993) (lf 7379400270195359711248) (lf 3288702993) (lf 3288702993)) (node (lf 5436448785) (lf 13288874054) (lf 5436448785) (lf 5436448785)) (node (lf 16443662547) (lf 108856349179924) (lf 16443662547) (lf 16443662547))) (node (node (lf 114908697043081) (lf 783715955829489692) (lf 114908697043081) (lf 114908697043081)) (node (lf 16711622825) (lf 7527109335172172431384) (lf 16711622825) (lf 16711622825)) (node (lf 122609976533143) (lf 7453124191697502322696) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549821) (lf 7748542320551616135190) (lf 16980549821) (lf 16980549821))) (node (node (lf 120407194837147) (lf 1116987276527599660) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819292335) (lf 8043618172535514284062) (lf 12819292335) (lf 12819292335)) (node (lf 1810525) (lf 7748308127873434304524) (lf 1810525) (lf 1810525)) (node (lf 3244315) (lf 14093533222) (lf 3244315) (lf 3244315))) (node (node (lf 30239724216359) (lf 1080973872671359048) (lf 30239724216359) (lf 30239724216359)) (node (lf 1486237360290627659) (lf 10805673996) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 9445732885817342951584) (lf 945833992576614414) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3539273) (lf 134156391399462) (lf 3539273) (lf 3539273)))) (node (node (node (lf 95117487743109) (lf 878288798419763216) (lf 95117487743109) (lf 95117487743109)) (node (lf 32439284441139) (lf 8043618164838932889616) (lf 32439284441139) (lf 32439284441139)) (node (lf 50033618231379) (lf 10804936742) (lf 50033618231379) (lf 50033618231379)) (node (lf 69826975031351) (lf 84672461881366) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10182981046451145187332) (lf 774708756708950046) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 94905178124558541550600218) (lf 8855148809891132719132) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973286937) (lf 693629111956094984) (lf 5973286937) (lf 5973286937)) (node (lf 1153061709118423230) (lf 93468823470106) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 85835946946058649289785356) (lf 1080971124630487086) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1548473) (lf 8043618178033072422952) (lf 1548473) (lf 1548473)) (node (lf 16980353237) (lf 76969169698828) (lf 16980353237) (lf 16980353237)) (node (lf 3260711) (lf 15972810802) (lf 3260711) (lf 3260711))) (node (node (lf 163831125229611) (lf 1117005968225271886) (lf 163831125229611) (lf 163831125229611)) (node (lf 121509793849485) (lf 891801246435426318) (lf 121509793849485) (lf 121509793849485)) (node (lf 16712081577) (lf 78073244827662) (lf 16712081577) (lf 16712081577)) (node (lf 3391829) (lf 1098989371161919530) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1089541) (lf 3342703) (lf 1126010965704917042) (lf 1089541)) (node (lf 61026184060971) (lf 1144031966183538774) (lf 61026184060971) (lf 61026184060971)) (node (lf 131405666967755) (lf 10066599958) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129856700463) (lf 891795194289242132) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1216014783430656015) (lf 734172511369134104) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 65424633258007) (lf 6641539518842936737816) (lf 65424633258007) (lf 65424633258007)) (node (lf 1098999269854716114) (lf 909835987185123398) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1702429936701104186) (lf 82466727837718) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 963870386419859607) (lf 1134996726899245086) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8389107757) (lf 9150422815860589019164) (lf 8389107757) (lf 8389107757)) (node (lf 67626341195803) (lf 765686706799460360) (lf 67626341195803) (lf 67626341195803)) (node (lf 3449251) (lf 8781415875692177211418) (lf 3449251) (lf 3449251))) (node (node (lf 86441664234464075638292494) (lf 927848737836482614) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 630789) (lf 8855419042361449857082) (lf 630789) (lf 630789)) (node (lf 14967070879) (lf 7453160223793056235534) (lf 14967070879) (lf 14967070879)) (node (lf 3227955) (lf 15972876398) (lf 3227955) (lf 3227955)))) (node (node (node (lf 40134926082057) (lf 3449251) (lf 8781596046065551425610) (lf 40134926082057)) (node (lf 855780697969082510) (lf 6715299469142098378768) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 8191291231262545068174) (lf 1157540563290570778) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1974385) (lf 15972810772) (lf 1974385) (lf 1974385))) (node (node (lf 82208726765350394861289480) (lf 954852741401444376) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 3825639449) (lf 7895981166252251250712) (lf 3825639449) (lf 3825639449)) (node (lf 65427317907527) (lf 630578715964833800) (lf 65427317907527) (lf 65427317907527)) (node (lf 2072701) (lf 891795194289471510) (lf 2072701) (lf 2072701))) (node (node (lf 972878685320454280) (lf 1144006675268616232) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4228341791) (lf 7822194193255813709854) (lf 4228341791) (lf 4228341791)) (node (lf 122610245001371) (lf 8781289767206029213708) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522833) (lf 945840592062660634) (lf 3522833) (lf 3522833))) (node (node (lf 8191210140627843104910) (lf 981886984287633466) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 48933166964745) (lf 74775448141832) (lf 48933166964745) (lf 48933166964745)) (node (lf 1827033) (lf 93468018163726) (lf 1827033) (lf 1827033)) (node (lf 3522881) (lf 945864778902454310) (lf 3522881) (lf 3522881)))) (node (node (node (lf 900812294652559497) (lf 3539325) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 7583703057) (lf 6420178585559972954128) (lf 7583703057) (lf 7583703057)) (node (lf 14027448525) (lf 14093533217) (lf 14027448525) (lf 14027448525)) (node (lf 139104933028053) (lf 909835981346619412) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7674638256168252850312) (lf 837759151358033948) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 33539064487979) (lf 8043618169236979400728) (lf 33539064487979) (lf 33539064487979)) (node (lf 972895731106496662) (lf 9126969352) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 69827243729007) (lf 9224281846451064619030) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 102815008776339) (lf 819750800632234030) (lf 102815008776339) (lf 102815008776339)) (node (lf 17114325167) (lf 9371783745845017919518) (lf 17114325167) (lf 17114325167)) (node (lf 6241869853) (lf 693631316348059660) (lf 6241869853) (lf 6241869853)) (node (lf 3375389) (lf 16778215462) (lf 3375389) (lf 3375389))) (node (node (lf 1384489) (lf 954875282128011340) (lf 1384489) (lf 1384489)) (node (lf 120410416455883) (lf 88520081686540) (lf 120410416455883) (lf 120410416455883)) (node (lf 1990851) (lf 1125977980355788814) (lf 1990851) (lf 1990851)) (node (lf 3293515) (lf 137455329034278) (lf 3293515) (lf 3293515)))) (node (node (node (lf 112711552868493) (lf 878297594512916496) (lf 112711552868493) (lf 112711552868493)) (node (lf 168229171806259) (lf 7600977371862391160848) (lf 168229171806259) (lf 168229171806259)) (node (lf 120410953392339) (lf 10805493798) (lf 120410953392339) (lf 120410953392339)) (node (lf 1684415537855774774) (lf 7453178242589612261398) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 47830836387863) (lf 810737553727979550) (lf 47830836387863) (lf 47830836387863)) (node (lf 138001528610971) (lf 6862945485923151052828) (lf 138001528610971) (lf 138001528610971)) (node (lf 16711885015) (lf 108860778528776) (lf 16711885015) (lf 16711885015)) (node (lf 1056893) (lf 115459056353306) (lf 1056893) (lf 1056893))) (node (node (lf 85837127663781805736230924) (lf 819754099167117364) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1515697) (lf 7822230229749414133804) (lf 1515697) (lf 1515697)) (node (lf 16980353181) (lf 9224137725765430362124) (lf 16980353181) (lf 16980353181)) (node (lf 3424553) (lf 111063962566726) (lf 3424553) (lf 3424553))) (node (node (lf 102266259726498) (lf 963886881576763476) (lf 102266259726498) (lf 102266259726498)) (node (lf 990906280989769868) (lf 1125988427059118094) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 136355549855912) (lf 7748542316153569624078) (lf 136355549855912) (lf 136355549855912)) (node (lf 3473751) (lf 1098993769208496170) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1409392645) (lf 3457393) (lf 130849803452466) (lf 1409392645)) (node (lf 61027123585067) (lf 1144034163059310682) (lf 61027123585067) (lf 61027123585067)) (node (lf 131405666967695) (lf 891801246972297238) (lf 131405666967695) (lf 131405666967695)) (node (lf 1648379043718479918) (lf 134150485098516) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 113811198713999) (lf 756694357796782104) (lf 113811198713999) (lf 113811198713999)) (node (lf 104465954168982) (lf 7600770210677578252312) (lf 104465954168982) (lf 104465954168982)) (node (lf 134155184283858) (lf 108862456643654) (lf 134155184283858) (lf 134155184283858)) (node (lf 140204713140443) (lf 1071939182068547606) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 84628054144109948558278664) (lf 810740302842593320) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 12685107357) (lf 8043699236229295472668) (lf 12685107357) (lf 12685107357)) (node (lf 67626072629275) (lf 891787497708077064) (lf 67626072629275) (lf 67626072629275)) (node (lf 3178761) (lf 945840589646479386) (lf 3178761) (lf 3178761))) (node (node (lf 87421577519247) (lf 963877534855512118) (lf 87421577519247) (lf 87421577519247)) (node (lf 47834058006599) (lf 9298113888429124780108) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587343) (lf 9224047654872394416142) (lf 17114587343) (lf 17114587343)) (node (lf 3391797) (lf 16778215542) (lf 3391797) (lf 3391797)))) (node (node (node (lf 84122371432581) (lf 3187075) (lf 1071972167954841682) (lf 84122371432581)) (node (lf 1071961176731410574) (lf 7600743184681767469072) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8781650092016033906830) (lf 311329) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657395039200477232) (lf 3355754516) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 82209907429036952849055752) (lf 1080953530968047640) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416639157) (lf 7527055291976643887128) (lf 12416639157) (lf 12416639157)) (node (lf 103367511432038939215151126) (lf 630578722541502472) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14020102025499227422780) (lf 134150485327894) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 50031738724379) (lf 837764099630121004) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341879) (lf 7822203200455068467230) (lf 8523341879) (lf 8523341879)) (node (lf 138003407855771) (lf 9395404812) (lf 138003407855771) (lf 138003407855771)) (node (lf 3277079) (lf 9224443978236673507354) (lf 3277079) (lf 3277079))) (node (node (lf 270365) (lf 1135009371618508858) (lf 270365) (lf 270365)) (node (lf 14564270279) (lf 1071945231127920648) (lf 14564270279) (lf 14564270279)) (node (lf 1810649) (lf 115458251046926) (lf 1810649) (lf 1810649)) (node (lf 3342661) (lf 945866977925742630) (lf 3342661) (lf 3342661)))) (node (node (node (lf 42333143965709) (lf 3441023) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686383) (lf 7822131135164449013776) (lf 16174686383) (lf 16174686383)) (node (lf 14027432137) (lf 1998881) (lf 14027432137) (lf 14027432137)) (node (lf 1135043461982863572) (lf 1071967769371164692) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 14161240211) (lf 954852741669879836) (lf 14161240211) (lf 14161240211)) (node (lf 34638576115755) (lf 6346391615862070296604) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973401685) (lf 6272568599774962565128) (lf 5973401685) (lf 5973401685)) (node (lf 115457138711704186634616894) (lf 9224317875248083648534) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 981886983952629915) (lf 927837191689322542) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 499745) (lf 8043744273325080887326) (lf 499745) (lf 499745)) (node (lf 8389369933) (lf 9395650572) (lf 8389369933) (lf 8389369933)) (node (lf 3490077) (lf 115460130095146) (lf 3490077) (lf 3490077))) (node (node (lf 1333096279248805896) (lf 1117004868713644108) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 119860593516738) (lf 134151224262668) (lf 119860593516738) (lf 119860593516738)) (node (lf 1958119) (lf 8781415869095107444750) (lf 1958119) (lf 1958119)) (node (lf 3359055) (lf 1071950177184923690) (lf 3359055) (lf 3359055)))) (node (node (node (lf 774704907479523460) (lf 900809545336029200) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11363464596172608782356) (lf 6420169582758764707864) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 133605361344659) (lf 945849385739436065) (lf 133605361344659) (lf 133605361344659)) (node (lf 13872528070710259286072) (lf 9224065673668950442006) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1252047979033067543) (lf 900809546275553310) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1126004373065261210) (lf 8043555121041219354652) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14564368537) (lf 16375676936) (lf 14564368537) (lf 14564368537)) (node (lf 2105597) (lf 137449289236506) (lf 2105597) (lf 2105597))) (node (node (lf 121508719730829) (lf 927840490224205876) (lf 121508719730829) (lf 121508719730829)) (node (lf 9445588753034933305504) (lf 9298113875234985246772) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6376087631) (lf 909804098462236684) (lf 6376087631) (lf 6376087631)) (node (lf 3244331) (lf 13288521798) (lf 3244331) (lf 3244331))) (node (node (lf 1351112876781576204) (lf 1117009266760155220) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 61028331806791) (lf 2105364) (lf 61028331806791) (lf 61028331806791)) (node (lf 16980517069) (lf 8781596013080202592270) (lf 16980517069) (lf 16980517069)) (node (lf 3375457) (lf 9224443987032766529578) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 9396355205) (lf 3211639) (lf 7748542346939895201862) (lf 9396355205)) (node (lf 91277957943850287122137102) (lf 1135043456478969976) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131406606491851) (lf 88520753332246) (lf 131406606491851) (lf 131406606491851)) (node (lf 132507191861423) (lf 891797393312530452) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 113261375783055) (lf 878297595049787416) (lf 113261375783055) (lf 113261375783055)) (node (lf 104465954168982) (lf 8855148807692109463576) (lf 104465954168982) (lf 104465954168982)) (node (lf 65426915254343) (lf 134153975898186) (lf 65426915254343) (lf 65426915254343)) (node (lf 139105067032763) (lf 765694403380854806) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 101715094462601) (lf 918826693899681832) (lf 101715094462601) (lf 101715094462601)) (node (lf 16980091061) (lf 8855419025868775440412) (lf 16980091061) (lf 16980091061)) (node (lf 138003542139091) (lf 8781541966586139164680) (lf 138003542139091) (lf 138003542139091)) (node (lf 3326221) (lf 7453376403172240179226) (lf 3326221) (lf 3326221))) (node (node (lf 122606218076303) (lf 1116992774085738550) (lf 122606218076303) (lf 122606218076303)) (node (lf 963883583378350274) (lf 88519813005320) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 778333) (lf 693632411296284686) (lf 778333) (lf 778333)) (node (lf 3391803) (lf 134151827439654) (lf 3391803) (lf 3391803)))) (node (node (node (lf 110511187370117) (lf 3309947) (lf 134156391465070) (lf 110511187370117)) (node (lf 3288719401) (lf 9297843639466133225488) (lf 3288719401) (lf 3288719401)) (node (lf 7583965263) (lf 409633) (lf 7583965263) (lf 7583965263)) (node (lf 16175194321) (lf 137447141064724) (lf 16175194321) (lf 16175194321))) (node (node (lf 97316511015049) (lf 734173611149213724) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416622761) (lf 7379517368183718068248) (lf 12416622761) (lf 12416622761)) (node (lf 119311441649815) (lf 639585916427550728) (lf 119311441649815) (lf 119311441649815)) (node (lf 139105067245757) (lf 7748524306153106620438) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1270064576834273307) (lf 954857689941966892) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 12819325111) (lf 7896026205547059920926) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956933029675162) (lf 76973732954124) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3408153) (lf 11408850982) (lf 3408153) (lf 3408153))) (node (node (lf 1319069) (lf 927851485340483656) (lf 1319069) (lf 1319069)) (node (lf 14564270217) (lf 88520081440780) (lf 14564270217) (lf 14564270217)) (node (lf 1777873) (lf 137448483930126) (lf 1777873) (lf 1777873)) (node (lf 3260743) (lf 1071972167417741350) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9887797112474236461060) (lf 734170311808974864) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11879653521) (lf 7600833256674315042832) (lf 11879653521) (lf 11879653521)) (node (lf 14027399313) (lf 966689) (lf 14027399313) (lf 14027399313)) (node (lf 1135043461982617780) (lf 134156391399444) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 46732801155093) (lf 1116982328255512604) (lf 46732801155093) (lf 46732801155093)) (node (lf 67623924949019) (lf 7526983236581629083676) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973385289) (lf 8781325793804024987656) (lf 5973385289) (lf 5973385289)) (node (lf 140204578824383) (lf 134150485884950) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 15944730714125) (lf 963877534318641198) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564861) (lf 9371927861033094037534) (lf 1564861) (lf 1564861)) (node (lf 14832853197) (lf 130851279847436) (lf 14832853197) (lf 14832853197)) (node (lf 3490079) (lf 137450362978346) (lf 3490079) (lf 3490079))) (node (node (lf 1400875) (lf 963883580894396494) (lf 1400875) (lf 1400875)) (node (lf 12249052440094493458444) (lf 693632416597884942) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16711999689) (lf 891790796242960398) (lf 16711999689) (lf 16711999689)) (node (lf 3227987) (lf 891806192627138602) (lf 3227987) (lf 3227987)))) (node (node (node (lf 918828892453707908) (lf 954870333050617872) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16376070325) (lf 7600761203478323494936) (lf 16376070325) (lf 16376070325)) (node (lf 8929206034056095482002) (lf 108862456250418) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905641107641) (lf 108861718052886) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 118208171548823) (lf 927831144039825438) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094124085) (lf 6862999529118679597084) (lf 4094124085) (lf 4094124085)) (node (lf 9150562459341049888920) (lf 74770146443272) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3219847) (lf 945840589646381082) (lf 3219847) (lf 3219847))) (node (node (lf 8117414157133615939724) (lf 1080962877555081268) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5704884297) (lf 7896107283534492270646) (lf 5704884297) (lf 5704884297)) (node (lf 8523604055) (lf 1071934784021889038) (lf 8523604055) (lf 8523604055)) (node (lf 3391789) (lf 16376217674) (lf 3391789) (lf 3391789))) (node (node (lf 12684992683) (lf 981902377450422358) (lf 12684992683) (lf 12684992683)) (node (lf 61029271330891) (lf 10804936724) (lf 61029271330891) (lf 61029271330891)) (node (lf 16913400012) (lf 1099009160492466190) (lf 16913400012) (lf 16913400012)) (node (lf 3490145) (lf 909835981346619442) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p44945 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7348d0c7070ed1467e1048762a33b00040f387770e01466e2559190a3331a4c859846ca32f034c0cb8110a32b034c0cb815aa32712cc8c8477d8efa1a4c3d18840a3230e743ddc0010f7620e437e510b9072442a8c7c6cf0c3146360cb80a2900b20e4402518b87e20f328c4d09f0399461e24d839ca0d7065c14f506385060732537d06303c929865308a6f011229523e3c1850e470244000906b0e451d1608e83b10f8e1d128c2c02b048e01548ac51838642060289bc6f3226d460612d80cca2ff1634375517d88c2098c0675105889e44128bdc01d02f545e622b855f0b8d18d63798634a2ef070407f81b0a2eb117c06651738caa159c3654181837e06028b8c3110d6d45be3ac873ca2db1d64421516b82020aec8b1516989da164422885c6a2cf17942f3804a8e5716ac3958194a2cb06dc186805502dd44d63779134a1530004854813aa2c713c40955161a13a072a3e3c7b10f8d1d0606e85550e812d7e40d872d90021cb25a7c24f089a02ca389c1b9056a13a43898118964b156c18886b902d62c4e426875790021d5a1d2c3790bb20e92576cb4f164a2c4c09c8aec969f2d7c5a781351729457e1bc915d8bb2175282ac379083a0f5a3b0c37901aa191c82a47158e2a1d8285bd0b70c6d2d7e09b813316bd452e17081e4a27b06dc08e875102d51ad6188855b0d6a44f433a4c5d88de12423b8c2b1036e13a406d81188e8720643b847418372452a2ddc0d300190dce417874086db0dcc1b6827b0b763172389c7430e2620cc33c515b8bae17ba8acc1b9023a02dc8abc741105e1ca23cdc8530f3543ce879816ca2ab20cc8a9c8010e8545462d580b30e221ff2395c7590fed1c46388872aa29f20443acc8530eb145362eb8626a29704743a8816ea29319bc8a3c78d103f20e440f50b588d241ec135482d8b9a17b23d4c51122651cbe2d5867921ea1fea2e0c7150e5d16ee37c86f70b8216ec32c865f0c8e12423bfd0b50efd1c3e1ae87a90e1e20b433c47518ea2211c39f51458e22205a3e2c83110321f123b9c7150ee5450e127844d0c6d450618586b8a27f0c442ad86790d7244f64158845908e211289dc4e10aa619e424487e710551ed63fa87b48bc7178c2ea51398e2a1d1289bc24d0c6d44d62a986b8a2670b7483e513185ea056a897c46d0fc300043f0880b0e0544b62ed911e906f065c0aa4717906e1c5a84ec76b213a0e6a895c28b0ec544a6262911ea24f035c00651258a2211aa891c6f50b2e171a57cc25903b92bd657a830506022be257acaf5061e2c42890c4db0de20aac19986650ced447e1bc83a4a23b115c1e0511ba1e605ba0a4c1490019446618e817d837e05f288ac6ed0a921a342d591150dad445e2d590bd222b21443fb467786ba19dc3d45113837e0c5c19f8376a22343fc29e504786de0d84823510f810e0214546510d8c8a1752885c7bb0735442627984929acf0a3c1498d668b6716cc2da8376a20f15941f74bf797ee2fd41bb5105879e10ba55cca9701062ae23d3c7a706b9440e3be909d0731440610981c8a1ff11e423d86490a81439e873835ca1fb0a2c71e50fb8b9e003287cc2dd04dd43de38a880296d31bb43788b688cef19dc87ac70f105943ce2d58751108e1fe2878c1bf0ada01d40bf47e7908e1f9a3ffc7130ffe16aa877cf7721db12ac7c450eb8b5e10ba874c2a50cce0d7485e90e78f4a21464298850a1cb0f3c29e473590721cd2871cf8b0a263e0a3cbc8470f2d09e613c835d0f2e211c3d350e182821f7c3a3c8210e8d2f265e48bc706ed1e6613c8753105e1e6286fc2db1c49437618d827ca1b70c6c12c8376824f070409341a9837a06a286cc33f05e5435e4058778a1ab0f641e54bfd87b20f225fdcbfb17fa0dda096c1c109f604b2869c1c1025943460de83430351433e1e590cd8f961f7a865c7f5107d432604890c30f79431e82687c8a18b02443b290c390421c8a860c37b07ad1b6e376857f0db51bfe1cc87bb0dfe1f241e4479d90a61e7285fc6ed0b061b6a85ec6ed0db542ee4238750a1731bcc31a90b786ba205c40c87aa8e0b05043a487050f9a0f3285ac847102542ce3ef883b904220ea3f5c8530fd51f5e42987d6a0c7418c1e550b18ece1cde4058736a137426c1cc47c18fea1f02386c76b08da1c343f250af8426079a856c0172157422400090a9a0d61d1a853c7c303ce4296386877c8e131dec383c0010e121c1a851c3cd20c6079a850c70d0ed5427e3b5839d213b1c343e1472190721c823b1c763039941ce14690732119426e3e087f50ed14266847839ca12f071484ac5d70ba9424e2549091873a11b4847c7bb10721f723e5c8210f954236146826ea117057c00b80628e6320dc398508982be04fa843c28d095241f2842c26d20f611aa3f1c7f50fc5420e40587e0a10308540f1507f838a175283ec46d04de41ee3f187f50f2541e610d81cca0ef057c00b80e8a0eb072c3b1c7630dfe1e341375073839a41343c6471b906e1c6a838c80b0f2141be1e5906d80021f2c835c8210e0141a605c809ea0cf07c43005065a0c20f32831c77b20c31fd43e7505f87f641761e6905b873a415c3e447b3906e1eca82cc77b03cd415e41c87ba8eef20843bb5055898a11fa829c215209241460e6904f8eea413641c8762a0970fec1ce5049842a079a823c1c5045d) (q (ReplayFast.packedGroup 6 0x165c216471f8e3e1f42947c8450f4d4a3638481e480c7057c031871d0e014a2e1098762a5130d0c179528789364a1629b80d724794a0e147826ea5030a4c6c5527f86260bca893c37d224d04f63818749027930be29b86ac97ab176c1d04bd397aa2f4c1bb4c2d985e30b41bb527d858249ee27b812aa4f3208c3b35277821213c42645275a1ea19e2939c18301f149c6254839aa1cf439c36c526f84c6027a936c45b22f949ae14c8108a45748ac3e8526985b6435a933c01519d149961fd91baa4c700740665261802a1c0292fd0710e05497600a801b199d496e324847d08f612ec92052598d561a9c1a586f4a4af00740265255857a1a0a929c41324a30ecc1d042a1932a0a7615083610539493e16d908ca49b006c713524b8412073286ac50121a949261468cd8a48f140424d923ca48b17c42f682c70d05490e0ed8682a483147c29485c6a47f00242ea523d8c9211fa91dc0bb00ed48e61fd83c90f9248de82b904aa46b0f34919d0cd08d5488691083c8a46305540df81730b8d48be34185f4a277144c89d47258e4a1dea916c7e108d148ae85281e2a4530ad43d75227a3d21f42912c4550859488691087cca44708640f15221a10611a290fc2930399487639a80f8a4370a3486b4437886e0f2a90cc75f06b9485e1f881830145485628083cca42714048ca5211a1ea215a907c75f0f41483610981cca0a341440f1520b8fb21fe2904c5f10bda0b1c903c4ef0d0548161669194a4070b340a9520185320aec08551ff802e1c1a8fec501079547ee10981e2a21f443c36c51f98172012a82dc3fd20b60f228fbc39b23eb423c23451f381ee47c639b8702a3df1c1c3c9826aa3db1c2c8f5c7d1079147a6009870aa3cf065c04d42ef85da0bba8f2c6450d5a1aac36f86bf06ed478e22d80ce85df0bbc1bb51e18ade0c940c051859056211435b518380261c1a8c0c01519a545fe25484ad1cfd45ee1e69171893645061f8911ea27f144c1d083a307e2126c89dc3cd219a2c92867c513219e2c9288dc20903c5445632286bd0d55018605380110e021c74030510f8ffe216a885d10b0df943fe1bc85baa1d3144c16d83cd21b709bc3ca87d08cd31b343344b258a2611b255cc635228a1fe2429c043019d211e19b90e88e8b139c3a24839836e446a417c3312229208622591848d6b1bbc35a48198dde44fa405c37d21fd1d062718740900706dc59248018dde44ea3fed10f15711c4e37887128ff71bbc8b847f58de245023d8c2bf21b51e8e15c82968cf31bc433c46738de219ca0b6c1b702d905ae0db816a82cf06dc0b34169836e05a20b7c1b702dd1b5e37686d68db31bb436c46d58dda1b52057c1bb015d02c60dd80b08ceb1bc433a46b38dde1aca05bc1bb016d02ce0dd80b28c671bcc31946318de618c231bc6f30c6d04760dc811c822f06e408b41198372046208dc1b902351ae637786b88d631bbc35846b78dde1ada3c5c7b10f151e163d887848ebf20043af470b8f461c2a3cac7a30f291d363d1874c8e771e8c39d471f8f461c7a3a5c7f50e951ce63fa87388fb320643ec47d590321f523c4c8190f111e0e40c87828fdb20bc3f647f3908e1fca3e9c8470fa51e7e423879e8fe3214c3f8474990161d22399c80b0e651c76410871c8e3320e438c45ab900616aa3fcc7fd0b551fde3fd85aa8f5b1fe42d547ab8fee16aa1aec7ad06b91bee3d5835c80031bec000470b8e16000237ec6fd0001063e0da818e832306d40c84193836a064a0c6c1b5031902d60dd80b4832b06d40ca5137889244da8bbc59522ed45ce0df917a80e301c48c151058b16441237ac6f522fd1bde37b9172a2fb070c8c05175838645d28b1c1c122c544d61859134969f06ec5a751438de6450a88ec4f32239441e15f8af88df3115c88340d183860342065c1c30195033e0e180ce819b070c066417b837e05ea0bcc1bf02f105fe0df817e87a70dec1e941b1837a06c20d6c1bd035911ee1be847a88f30df423c43a386f20e8a1cfc379073d0e861bc83a088fb0df423e447f86fa11fa097c1c1025d04a60e081288257070409543d186f60f421eac37b07a91bae37a86ea8d071be434141ab837a06aa0d7c1bd035d07b60e281ec83d707140f546e98dea1ba2373c6f50dcd1b9637a86e48dc71bd437146cb8dee1b2a8b5c1c322f943de0e0916aa1e30c84878476f905e1dba3c8c26f0f2207923d7c35d0b5643dc3d747a586ba0b943ce87a4a3bf1e941ae51dd86ba1ec43d750d784de079c3c8d0d70f21476e0cb809ca3b3176c214911ea3af02e403d51d5879a10de866846c886312a42889090847310dc2d88430846708cc1b18238a3a7071400651d18c8e17523c3c8530f0d205e22685ab0ffa206440b914283df07140f751cf86fa432e32485d48f9f1a4c86587cea39b071410081ec8e071c0c00051cb841246328e4c00f0019471e053808ea38b00742dd51c3a0ae1e328e0c15b237f060c04851bd8a2a11aa392c7f50e4946ee259839ca3731454236476b8ed60f343d187d08e031c0400047ef8fb220643f743d78a6a0f5a411c80b104520f6405883ca137426c0e651aba3560e728d3d1a70f79201e4108806a36f14448dad06d079946ce2899092a3631b3c34951af8a2e0f328d6c15f215146ae3de91a98d9e469e41088070c3146961f89190a347) (ReplayFast.packedGroup 6 0x501e10c8616a80b051ca01c56302fd500637393370dd54ffe08385950359495e0669257019d4ff603a937ea7f7096c06853f9845607ba9fbd12d26d62f529fac3a308a2447a9f9c31b04f54fc61918251040d1c9639281e6a1c346e428a90e0a7df0f5422790c0a7db191435d86aaa7d71c0c399907101d204dc13653e9880246d241bc003106d4f9e2cd86e687af0dec1eb53e5844e088417d53e38cae0b0c32e5347889e19249858649247a4d1c23e53e1890e11aa9efc01d00194f7628890b388d642cc34853db8b160f52310c6450d761aac353907f069e188437a53d9865e0b9c9078192a7af000c03c53d58462026a9e9c371037a0d940e0926aa7a312b483e53cf895212ac60f53cd89560a2c83e53cb874e4f260e785f2a78f070c0de809c96cb070c0de841d01392d8e1b8836b06ea0d945e9853517892af61d68a3294d70a2c0e64a6998ea0eb45d54a4782d606443ac874e9467070c0de81bf0382000c55e8a471466294c5fb80dd14d229ac5b2815516c629b2535c1c3037a294c0e08a33021629ac0778c1098bb161c19e819297ef0dac1b8837506ca2fda55ec37106d60dd41b28abd17ed2bc60e185bd07d24d8255ed3c315e207040de8a93037e29ec0018abd02a631745624abd801e2af25b1c13518452af616681c1037e29ec0e18abd01ca000438087b30eee0e4c1ec807d040207c40f28c3c957b0dc41b581c104f62af2578d3c3003a0dc40df8375174a00a45b181dd15e12d8e5d2802906e20dd406d93c703ba2d8a9e3c37106d609ea62ec133184509a606d826896cb170c2de8c5c94c7070c0e08b65157e00a453153c581362ef29e1c37106d60dd41b28bc8a71f11549c753c186360c7c30252fd8aba162497e53bf832e465406993bd82a64eee2b18180a7730eec1d053b787fa46429dac04d008e13b422f8376a767097c129809ea763093c2268634a75f0de41bd861b08a610b28abc34d0b36187437544d3856a13a408d91570169133e26985af099d4eb61be837906f6164421785bf09914eae1be837909da13229d4c37906f6114421753a7888e15443fb53a5856a19d29d1c59b036143468688343035e130c2c7847ea74313cc27583a2a73f0d2c2c986ea8def0c7c37b539d883a0f4a9cdc6bb0d4d4e6621183d2a72f12ac234539588be033a9c9c4ed099937866f09393080210147ff5393a0120ff4800539186a2166c0d74de19bc6377c1fd8de0a71f095404b80cca71b163435086e6a7170d3c1a281eea6a30d1c9a85389869e4aaa9c3c3d321820e8488f936b8b124daa9c2c595254948d62889234a707176c314538183da07ac1a0825305f54dfe2b68180a6fb15a40c0474d8e9a1f429bdc44f08654de6020812ea6ef165c3745375862e01da955c59725554dce28891d4a6e3162c2c8847ea6df14cc91e536d83de0c540f5536b89da444a9b4c40107994d9e1f78602a6cb07fc175c2eb03d94d8e2438e26a6c308048e6807d26bf0c5c0a6817ca6bb07bc9aa81eaa6b70d2408393598b2a06c29abc5990b3618b29aac259062a0bea9a9c5170d254d4619f81eea69f12ac848534d85ea054a9a5c59503554d2607c839d0e761f0a9a3c4eb268b16441bb53438686163c0a881aca56b0a2c95a5341817200748eb8079267f0c840be533d81a24cee12a81eaa673189404b8626a66f175c886533581b6137408c533386560a943d353318ab6016c997c16d16261ada996c0fd02554cae1248634a653164c993c34b0dcd4c9627e82c9025d4c8e13180d0a64313b427d810ca63f13f4095531d803a060298dc5cd0bdd4c6629983d4a62f07ac1a081eca62b175c31c85ed0ca21802989c6390bae4c3c988c34f0c494c3e2eb930d8c7218a2985c55f0aca11f292dc07f00f2096c067524187da479631c860286db0db48f2523186da48c28bcc36d24b545a61b6924085df0db4177511386da45e270ec36d22d11ec61b687b08b8f0db4889437786da171a17dc36d06ed0be616e82e11c390a0617c835f05f509fe140836704fd4c2600e812125f14c1e28083f121814c163f1846aa5cf4b9c5ae4b11826a2c42981d25f04dd4c0683d826ca5ff0cf436c4b3181ae14dc0aa4b2995ae2cc409b8b28a5fb11bc29e52fb8ba21a940a886a6a5f302e402452f785e207b297ac16d169e4bce3888754a5e3082486b52ef856a13a433a92ed8c6a451441852eb85c2079a974c17d00f14b9e5c9813316454b9616e90d6a5c7131423f51d7803a475a970d0f50fed46663679198a5bf14d41ea47258e4a0242034c06901a14b761fe86fea5b706040a950f3836e0c3402d90f2a5b31c542d552d584824b5296bc28d23114b560c980b50e221d7282cd18320b14b4e10083eea5a3191432c52cf85e24732915d22b07914b3620e92ae8efb1df40f352cb84360722964c20103d54b1e4b6860b12c94b1601d80d0a58721143d652c1a2862d7c5a752bf82a6019404d52bda0ca1dea95dc2f103dd4ae61e7853aa56f1a1c35a43c787e20f1a21bc511086d4ad68d081caa5670fec37f52b1a28a2162957c3e907a54ab63ec8858a557188c37552a98aba1502953c4ef0bd94a961a681aea547192429b80d708f94a863dd8398a53f0e9c2f8529d868e4a6e15d8298a533028c04e825501a14a5e338866ca52b0fec1e45293842a486e16d921aa523))) (q (ReplayFast.packedGroup 6 0x2b3c15a84e90386299c37881b302c22dc4123870e82c3058c0fa81b302ae06f45a381c314ce05940e08acf015a2c8437882b5037e31649f6942515da0cf42748161171e161c2fc85fb25ce2e1c2ad86b9088e4b0a0fac165015a058c5908157283613a415a81f510324b9a0fac15702c606cc0568b2102ca0c0ca0d82b5038606f40998a59037e31649f6942515da0cc413b89b10de217dc2fc8b55165201f402b824717b61bec170878303e909de378824f089a42da0b2c0ad02c62c843788c5927da055c0e181bd036606fc0e08b0b14962a0c57284e9056a5094576858702ca0c0418282ff15ee2c8c58085fd0caa2c5c58d9275274d059613b81bd037e058c572815718b24fb4a128aed0b0e2c2c19780ad1642070454182b509d2070c52586f103660b54123824f02ca2bdc4d892e70bf61acc58b8845088e155c3d642d58de206cc3874277837a06fc0ab8c5927da058ca128aed16162b9419780ad1642070454182b509d21bc40d982d5282a1c3c0b2c1bf0386292c5858157048e093c57b85f91361058e62c93ed02ae16d40de81bf06ca058c0b2868d287505960ab8163026e06f40e081bf027229c40568ae9056a13a437881c3148231649f685b503660d940b28adf088e152c33c8831106645143ff91430af22b9c57686390dd105960de81c1037e29c457482b509d219e40df81c3037a29044158831108a45142448aeb0bee450c5734163815a055c0e181bf283a2c3c27482b502c629140b28277160a19e44158831108a45148a18b0d0bee2c44244c54d0d6109de0de81bf15b615ec0e18a45283a0ad427486f10366111c2a5872e82cb06f40df816315b615ec0e18a4502ae50740568b0f056a13a437881b30a16059458284470e5d05960ab850b037a06fc0b18adb0af6070c522941d015a2c3c27486f1036605944158833108a1ffc2268b0d0bee17ec5888af50d7105960ab941d015a2c3c15a84e90cf1058e0ab941d015a2c3c15a84e90de2070c0de81b3026a153c52881631622059428b850f04ee2d0c2fb8817169109de22380570f5a1f4c1ef4165837a070c5288c5927da055c0df8679106245148a18b490bee17e403e8b43165201645ed416382ae50740568b0f056a13a440c40ad98b24fb40ab81bd037e058c0b2941d04ee04d4a128aed015a2d342448b4501ba3032244c1bd0ca62ce406d8c0c815b06f40df815727da059413b8135284a2bb42bc86ed038629442a7941d0366193c3288b451672138c06e82af015909de0ab8165283a4fb40e181bd036606fc5228adb284a15ec57686ed04ee193c3288b0715fe152427182af01be02b660685170a2a301424492ff0fd21f9c5df91390f5a02b408e4277837a06fc56d833d0af6070c522941d03822c445a6854d0d62210c4258851228a1b643049143161a179c2f2943d15dd05969f68157038606f40df81c1026e04e45208a71284a2bb434685790662059457583050d66210c4258851228a1b64304914315ce179c2f2943d15a905960de81c1037e29c4327865115c62b6406f8c0c82c731649f681570b6a070c0de81bf06ca058ca0d816513621bcc3738aed066229b4525824f228609dc40e8813108a1e9c18282ff0f2e2c8a536c6f302ae506c0e181bd036604cc1818a59049e450c40e881323ba21141578b3b0ca24b9c5ae86b88f4f06cc0df86b323ba2c8c15787978ca22c0213bc1bd037e055c9f6942515da2b94197941b03660b54a0a82df0c9e194458d8b01055e037c3d3879704ed05960b18c5927da05924d8c1bd037e2c7c0998b5882cb06f40df81570b6a0d943738aed2836070c0e086390bce17940278165172200a40178a6c82cb06f40df8af302662c9a0b1cc5927da055c0de81bf284a2bb40b1943f171d058e0de8b47037e055c62c93ed284a2bb42c386ed1362070c53381c1159e2c2c0d9824f089a450c40d881d0e5a058c5b385eb170a00ac27380b702ca1ffa0b1c029056602dc0b191dca87f070c53381c1159e18e42f385e516ce50f6027802917232eec5dc86cf176d2c860ab8b2117211d0e3a181d6a5cf055c0de81bf25cd50ee3738aeca873144c89754378e620002590c1bd037e2c82a1ac2db28670a344c352aba5561aa2a18c20903dd50be1ed83caa85b18e4312542b8dce453631c914ca85318e4313542788464302a12c5b506ca1b9aa11c24f0c695086589816c9573093c2268ab8a45313a4914541f8d9e19ba97fc3e907a9055e0de81bf02ae308a979d2f3016d1d061578740a3eb47d41ce52d789524b5a8c2c3fd16f7084c9154b5b8412026a33bc401043248aa0c5c2b509d219da0c4c58725fd061e8c2867882c3061c226824f0f5e0d740b081650e5a454c5a781850231061e127818b0312061c1ae872d22a62d6a4d8c9af136206f45a381bf067a0cd45768b7b0b8616d41b2940124a92d2e3fb87ed096d2c3e0de81bf169604d45874b11837a06fc588541d837a06fc0e08a79026a2a425adcb4f02be0462590cb2102662d6a5aec1330ab62d72a0dc1bd037e070454e81331505506638886faa82f03b41549219032950560de81bf0d1a1a249734b4d837a06fc3438b1196222d323e7c2df0a2e46bc36787cea8274e841bb54118a024302a07c55f222950362b1817ca817121c71854098ac64cfa56ec1b7037606d4520804315b9) (q (ReplayFast.packedGroup 6 0x5132a91c2192339548625693352505547e77380d31cf5547674580d31ded546e85e9519832a1c5638a885caa2f106c5ba911f0b6a170c266551585d609baa89c51105ba0f1aa88c3c329f50f1e137907d0f26126c83083c7223d543e3228f92aa1b522c777550b8a2e0f2aa84cf3101a63b5aa83c28d283d541632d86590d7a1242a81c42914d9540616e8f06a9ff107453654fd8526072aa7dcbf51c562dd471754f98d4a53de1a286eaa9eb36940698d90a9e739d41458f04a9db1abca7654f1842a3b9aa77c2db05be3d7aa76c2710cb953ae3bb9260a0a70b6c1459052a9d30a2c8d154e79f12035c77a54e58e124122a71c3d907a953861a7862326ed525ea4b8e86a9bf537c06980d51e55537e73980d71da1537638490aea9b70b3413751ef851647baa5ad2c9296a4732a6cc0191ab9535e1498e4c82c70a9c0b147c5862e05e21d8c6750f8a0ec29f3c3eb27cd535610c87c6a9a70d9c09554d1884e10541bb54cf8a724bfaa66c5950139532e8e68d56a9930f2c3a68140a8c7518c137511b83e2446aa63c5130fca1f448bd8b24a98b144c1e690cd27c1530e29c83d496534e2429c8b28a8ab1c1ca2a54c1817201e2a5fd3a30a5a148c9d354bd828203cc13754bb8e920502a5cc3bb227d52de0f594b5859a467aa59c7e3104952c616d9048a74743049d183d4a95f10745b29386a95b0a2ca3654ab851641e2a54c2df1fc1529e10a8762a94b4d0c05154a3851e507aa50cf6501aa39f2a4fc53d0d5952761a181aca0bb0ff482e549ba936035c06a8e66a9373bbc0698e82a9330f648eb549781a63bcaa4ace8101a63bb23c3c787043d524e16e81e6a9232bb48aa811aa91f03cc0a0548d9c0e0354716548b81ae38b2a44c22b2591521e87a8aeca90b1f4494a54838032356a593d0a10f2a2c9aa3fc01928fd3cb676980d31e5952062cc81aca30f0fc48c3547f803634daa32d4650d6d51f69ff908f272d515e38382db28ad51ee74284231b0951e600c8d54a8ef05e4a3ac31728e70c840f6481784be205aa38c01900363502a37c04722ea0132a36c7690f262c9aa35c4871c8944e689c884ea8d30754a33c7731039519642187f10a350236390808ca8c705043a58792a8c313cc27b8aeea19343241cc5417a82e4302a2fc40504361f1aa2ec01b1c45516e00d8e30a8b314e486054578ef60792a2ac77b23f5487690e878ca8a7507407c8089039951462809084a89f02e403b544d85b60792a25ce0701a6386a983d191260e44baa24c7c30fca2d1aa23cee901a639f2a22d05724e1510e74280d31de151061d68398a2930a3c8a4543f8f2a21029f5c70b27d61f94235543d8956442aa1dc513161520ae415804aa863049c02354178172505c2c7809ca847095417d541d89560e7284cc4ab21324e5aa0dc20920c5505e05c9069013a50561a681aca7ff12ac1cd53fd89520e72093c127025613ec02553fb89d612429fbc07700f615b40be53e787da0dda9dcc58b25514ebe26283a2a74f0f9c1bb840d07a54e9686083d30b12157c29f53a388320f9a8f1c07723c601fa9c6c1bf038601da9a3c4eb09314d16189827ca67b0c6c18981eca66b41ec2345333877a012a998c33f05f50f9e1f183e6a65b0eb41cd5323862e05f298fd0c127de4d1297cc34b0c594b9e2d685af09314b8e1a6862ca4ab163c0d552538aae1ffa6c5cd8b1b120b6c6c152298c7a18926eac47b1baa11fa8a1c3fb0f9d43ce1a681b0a16f09540674dd58aba12625c9c34f0dd120d638a88349723054c2a04b8f8dce18925c5c20504060bea5c3c51305b642125c2c51307952dd620d90c127ee0f4a5b8c2e120912d9e10a8dd496bb0edc25f83a296b315742b283d496ab16343124b4d881e0f8c1e94b49897a11ea5a3c39d260e11b259dc53326324d1c8604b3987760e8a24bc51320dd125624b85b709292ca617886ac964f09bc591c1cd05d70b34a1841fd83fa0baa590c2df0a2a41f21f3c3e706ed2c7e29f80ac9637106c9574b1784ae08ba588c41b14d92c3e3f291bc961b12ac9164af195e24bfa585c7e108d52c1e0dc9228960b06e4a0b48478dda211a55cc1bb1571062e0dc818a96031564879474583721d12417c579105d1ace19586b2852b0a9c14a41638376058a57fc2ff26650db6056836c9043139c41047e98bae1fa22a2c24f0a891ac612186b095ef0abc99a4af5a7f64cf2579c30f26612bbe00e92f890071bbc4014aed89d24e92575c0d525c52b9e15d932c95cb176c92947fb8ab61fea3d1c3470f452b661a493fe959f0c849fe4a838b2e4eba536c5d92771299e1a893e694b30d449d14a4b89de4952522c461264526c6164931e90970d149c640718ad201c2415c2c50255205e22a80cc8fd318e42f747e7880a086c8c447d386c60dbc14b4545889a02cc5af94228a8715142d685428f4f12cc1cd479b900e1d923cbc5610d951e0e128822e8e5f0c6434e86ca8d670bfc15286fa8d63183c31a450f84a6142e1a3822e85ab0dbc1b4827a852b0cec26e80f10cce071c13bc11b052a1e6c39e41f58b6a0d942eb86ea82cb1a64a1241638602091c8ee416186e6046a0abc55b0d7102b662c816302ca07d4056830d06120c445b88b75172619542fe8b8b07162e1a056c163037a07d45a381bf02ae31649f6942515da0cf40568b210382) (ReplayFast.packedGroup 6 0x176438483c70f6552ce12f80ce8f67389c243801b1ec61c0c000922d21061ecc24d93e107461404a7152eb8b261b8a80cd3e123d21f92384c3c70e12389c00d8487203256a4381922d210612b49f0851120394066acb901aa02b0a4ca594b0f8a224f82384c5d9078e3d44a7a9509078e389c00d84872aee2c3c7b194af1ed256a438492ea961f0f1c80a95a90e162c3c80c5577878e511aabac6cf0ef9545e8f485112b4554261e394b7090e006ca1d9446a9eb0f1ca7a8c4116ea3d8aa7ad4b7078e511c09880d90bb6511c0058009298a0fc488f84c71ed218e498994010c4952de1e38e268f6b07c49464695a96e07b21e3c3c72a2e1a543da801b287f21647c45425a87e1a4a34ac3c71eae17641e386950f6a006c7c395a92aed1a561e386951ead497e35d95429e5b497c84646958bb2545c3da801b078e1a54a12828d1e5a537e92f924e9e5b3cb4a6f95a9294e5422a12c3c71f111a56a8b800b00122b94aba828d212a18e4a7a813105b6486c06c879104122d740f8914d261e180430185970d2a15aca128376a9eb1ed400d83c7234248340e6958529e955d63da801b078e3b5481c95a92afa40f4a6e8dfaaa97073c94f5517878e3d1aa86c201239a4bfc1f4869f0c091ed63da83c72a9654323dad48d078f0f1c3da801b090e565c2ec95b28f6b17643da5147859a42323dac7b5078e006c8a3951710b30a3442c5517890e006c005952b1f2656d47cb95138fc246f23dac5d9078e121c00d91470f6a565c3da801b1eba3e4cad495751f2d1ed6ac895132b721ed43c9924f211a0b7ca8b47b5890e1f8c3da91bd2b15544e004800b0baa547ca899443042a525c322951d05ba41caa89c0090016175414694970c8a18e4a8e82dd2a264234a4a87952b1d564600d952b2b7256447c055b9890e006ca1d55ab85720a62a88c3510dd553ee16f956ca60b0b6cab643c78bb20f1a824d0c1255e14046aa846d00321f821e3d14720920f1c71984ad0516002ca3687e308da11a4a0595b51c6a1444a7d941f2b56209a1e3ce33051a0f1c7159511295e35ec10d88590ec6006416691cd1a6d0f1e146944b0016144c71895b51c6a0b7c84683c70f260e2c9825517801600247af910d1eb541268a38e33209212b414580eb1c4a38c4ad48e352ac61ea471795171c554126712944b1c660b6c927828d0f1e56043bb8e2b209254428a3d1471c4656ec243801b1e9a30e414784ad08d21f743f28f4b103e1e5494182cd2b723d3ca0f8f490bb62dd4ab28f44ab77388c8a38e792b4a034c2ec95baa8a31aecadc82cd2a8609c4a2894f8ab77121c0058f4b2b6a3d3c16f8515237a1f7c3a387cb2112354c10091cd262e0bdc363860507b20fa41e58f44ab73002c310c62103dd56de59095371b9d56d6322907eaa87197432c8b592a8556ce00d870b2b1e3e047c995652b523e5aad8c4ad051e1c0c897873720e203e409c9282ab5f08041f48602ab5b0a3c2568b20ab571e5494182cd239a34dcacac0190e15564e24391bd2b1356543f255798e0e20328a3d579228e176479f84871e9a12b42348f4b0fca56a43ca95891e9d451e2ec9146ab173e0cad48f7ea28f451cabc557f8c0618bc30b51479c66389414784ad2afe38bc71895a91c6a0b74a0f9147250555fe256828f0016002430485d529f61ea471a86451c6155e62ec95791c46564cabf47b5890e006c3da87e32b15538e1d394e3072555fead2800b00123cfc7a68f451e920b6cabf8f4f221a3d2aad4c00b00124432ad1c7e527c155e600580090bb6568c5ba841b2af217542da85c3223e191426680d32749568e71195a3090e006ca1d8f44ab4f50ec7aa55a59cf2034c77255a3a92a00242ed800b0baa006cad180d31de61914ab28ef6ab473a1c32295651d15544e16e95130f220f64ad0c1f10c05567e35286ab068a0bca83cd1a120f153e635d94f927d9567635d865cab374d2c0d58419223d56661469078ab2f12b4916559580361c2aaa5c0eb2a95564e00d95918e16563e243801b2b1b1f943db958ba7c211a4280849b07aa0e8c1ec83a7072552ce288941f296611b2ac4c2dd2505561e08a80f68d3b1a74302507b85be46f483d908cab0b0824214930eab070b349f655818a260b6c874917120f955fe28987cf22e24662abec00b001218e421491d9262618942639400aaf714f4056557998b22dd2abbcf8b1e8e55d616e956caae708049205571851608548d1556f802a1c1a919c18502812e162899233170955b61459302a97b4984381912f0e8e41c4a5e556b858a434aab4c21903cd559e20684192a920ddaab2c51122f71c2c89787d122f5558e14594a6aac3126c897555f85ba4c0aaaec6110d25529e16e94a6aab71444aacc2dd2145555e3f584b8aaab144c8da54dd85ba5372aa9c569092155463f093e0aa9f0854aa6c2dd2339552e09880d8963f0d942de836b05ee2c7aaa4c3e50a4a0f52aa3c51127d155162898fbcaa8713d4248554185c242baa9fc5930dd153ce14794f2aa7b0a2c1478fc2aa7719642b38490aa73176ca8b5537830a54b6a968702aa6b0edc33d85ecaa67145416f94bb830a52ec38148598e0e51b210ec8590f120872a98c0190e0d54be3f1946caa5b1cdc07c552b9dea034c74455298a02538aa93c823283d4bae7b68db104324baaa92c77703e2)))) (q (q (ReplayFast.packedGroup 6 0x52f458895b12a252c46ac58b1101ce372c0078019002a2c6c9f5c37b23a5372e6e5945127d5372e1bd8dcb292a1764a5795b52886525c256828f2b6d525e7e895331b995256a2195b11f65372ea4a85d9295e510c7e6958f1b955256ad8902a963732c46758cef19d22c6c8298cf4a88746841458b232ad94faead89442962303ac14e80e727d62c440078391071252541dd8ffd051e26245d35495a92e3dda588c02127d62c44a28d4510bbb56c42ee5451ab6251429f5c0e729aa003c00c949527d654346ac54d5a97a53fc2ec94d4a9ff3d0caa18f76a9ab07141bd813101d6119488693eb14da2ce41dd8419099a16dc2e195350cf64e8429f85f307aa076c2fb85fb0cbe4cf49c054bdab623e4aa5cc2db215d2c465888f74a88f0a2c2558703225e511cab65497aa420b6c7a94ffd803638f42ec828b292e54aa7d0c513206917762ec80eb053a17747d082db1ffa3eec28994bd2972342a7fec2db18de17647fe8501295e43045ba8dcd07e253547e44ffda97652f46e694ff1a15177698295830bba12048f7956d04e20b7ca8f8ffcab074c1414585d906f204c407595831ffa4434a57959b1bb606144785583a60a0a2c28a82df164252ec24d8b271bb556061f8930eaa870a3c38387690f26512c0e655139f6604c4a89848123de55b413882df2a3e40b2a95cf812b023d72a4bcc611eba414c5ba8f8ea92b07145d345dda60a1772a28cfb3260a3f7a5d3c37900192c4667b8b11174d512e1759282a7ff3e049ff8f82a8873f349828ff8a7ff0b7ca9053eb81d656447bc507ba55e2f1a5d3cf5b1e96414c7c64b8786f60032593c41d223d039e5938487174e2e1c07393ff20f654ac25484690fba415c0058009292e4cdc8259442974f2e9c07393ff29294cd635d8604a613562423453018a72560a92fc28d2419412631c85ec974f2c9c00d80e727fe2e1caea952a970f039c9ff95cc964f039c9ff944a8f5f0efc984470987220e248fb40e78e121ebc243801b01ce50ec7b147098e121ebc00d80e72baa3daa3d7c0e71c4d1c2638480e71ec11776a1d8fe88a0b1aec30044a58c8a497a24ec28d28d9039e384907b164e121ca2880e7093a006cad384a5266a50ec7c044a58e1241ec593848728a2039caed849d9ea63dbc7ba8b87170a191435d85dd2b51039eaee907b164e121c232904905b6039c7a586450d763d34aa184a904e24c0423440e7a0920b6caee8b27090e006c00194450e164fac3838001245a1f943db827304ea1dec38d8731094a12749f081e72b4a1404282820b04220f5497f83d91ac60e4c0af805f074e0eb41d480e7014a1ebc0898049174d4126aee9451164e121caf083f11eba12a482455e1a3ea577e2548f5cabbb1c247a194510e123d4c83d800b00123dd499b8f732b834a4c7bb55a388463dcaa28d4512b82568c593907b2bb7002c0048f451e96531499b83fb1e91514659384872b4641ec005800908ca3d2c9b286450d764cdca2895430b5a16bc13d849127c55706ad187091e85568e83d8b27090e006cad195c12876576c6b1950d1f01576e2328131164e0364243801b02be54c49f5922d0e0651b4133849b0e660a0c85495d981ce060caebc113021d568e593801b0e12437e42c8f76964f388c59395a31c66575c715851321be421a593ce33051a568cae08b270f860e1493855d79c46568c71995d71c4a51162549335249e4c1c1c394450f19552e82b904d0732552c0e455d7ab4638ccace8e22abab12a4983559d895256722eec3d904e217fc2ee8658ab3b0a345939448aa3f1914ace53ffaa3e562c9ff55d3890e48b29ffd3ff2b45574635d8658ab175614255958b24595476149920ca88f1cdc09c80f8a72f40349578d70a0f741ec9cb94472a391e763ce82e6a88f511cae8801b090e2c32ae8d3971c6956f62809426ab2f19b41d386710be5511eade9397a88e006c9cb551f80361c241c8838928fa38a2a23d07b2b2e547ca2355cf8c9a1802ad2c1b70372039aa8fd3972b2e547c16e95cf090e41eca9584a908d21f943ca908d2b49547eae7959720f6547cacb9397090e41eca9595c12b49573eacb907b2b9b1c24ae5ceeb01a639faae4c1b5037203d2ae3cd57255e3d8aacbd397090e2c349cb93ff890e1c24acb8f76a72f41eca258e272b464e5c3c993ff05ba4a0c71955c58dda1bbc34753ffab4641ec9ff944aab8714441fd934ea7ff389c9cb8e25295a388a9cbc7c10fc64ffc1c29396a66b12a499a924eab0b0e441c4947ca0f741ecac295bf803638d2ac2d07b1c6a121cadf95851f2d5706254952f851a54bc23455bfa0f656f63848f78a0f741ec28a95b31c4d56e62549198a0f741ecac98e22a0f741ec28a95b32b7156eea768702ab73145416f90871c6556ce00d9550a9db41c441e826d29da1a4283dd07b2b471c2471455919eee45fc1478b20a7a30a3c9e8558f851e12b4a9b53dd8d5e4f7283dc4870e123d847bb907b1e85562e1c2943cab0b12a491655778a263faa811c51520454e2e9c586f4aa273c8ca1d90208e1311942ec870896532ca495d54b78d7617fa80ac4ad20291c261e3924d078e52dc38484872b2e3daa384d4b7090e0f1cabb87092a263db2abec48728751c2638483c7001656d47b4550983fe0ba40f654f58a260f32a71d4e51e891ece38594c68e13) (q (ReplayFast.packedGroup 6 0x2a243c08a8b037206d45508a8f0b4e16941ac960b037206d42d485a706b60d642fc8a9f0c6e49d440a478186b60d641ab802103e707cc3c0876f03ad30260dd81f9036a06e451381b3187606dc5389351239a07b460482bd056e06d40dc8a8f154206dc53885a70b4a0d64a3a960b9546581e3fa95dda4ea2122a3ac321267715bc0c041f983f230ea87dc25b267530260f781ed04aa0c8417d41f9857607e41a48ae981fa0a6a56ec349053507e615d81c5036e06d40fc84f7025603ec604960b15ba2ba2651c4612bb92b762b48add02f6060418b9472981357ec2b48c0883f306ec0da81f9007e00dc52981bb036a295cafd8ae3181351d498e4ae3837606d42b6837f14a92b76062806b0b8e07b20fcc1f918ad1d0e6518487181107e63a18add28ea1d0c0e28ad515c607e456e81810ade43ec32e41f995aa07140db81b503f22ba6460800c83f30aec3a181f90b8e47320fcc1f9018a01ea571c2bb04f52b760db81b515ba2b8c1bf8ade95ab03ec14e47438576169c1ad8359036e06d4010960d01f604ac4d885b72c0e0104b078ad50e862ba2b07c06d26fe54240bd5607ac0e583407d81b7037606d4520804b159e1e8c0f54831863a09ea3a1c6790e8620c2b06c1c5036e06ec0da960d001a23040368866ac1b4fac0db81b52c16116c1f7856d1182474ab05c1c5037606d4b04c8670019581e15d81c5037606d4021804510ce049cb02c0fb0019580e081800cab930c8417d82592b9158060a295ff862e4362ae4c25b008d569624395a4a3e347c4ae455fd8a661ab2aedc48d2bb557ee0dc81b7037606d45388037148157e619c8192abef005c37e5331856e4cc2afac215039120268c786cf101108a66d28def0a2e37f2111c229044557ce8718ef71dde144477650e3a1c6145c28a8f7aaa8b3e4477885171ef9504e8778e889f8b504c21a4fb79f963c0428b8fb89dfb3bf47e28eff0a2e3eda77ed5450a2a144477e5545aa8a3c1aad8cb592b6157c62af83cf0a8120f678081851d2d2026349883d101157a6af48542abdf3a147c784b31ee52016402918ea8e751cc0a955ed9c76121c7e055eb899e133427683a0abd314fc2af83d2a903026ca40809eabc70bfcaf155e78cca3a22af2c56d02fd578e15691deabc3166404a81aa8f171e2c42e55dd84c60332aedc64708f957461a3825705f5573631c95bd8c0617fc19185670d9556de2e483d508fa11fc2b295b189d64c7aad6c55d09d616241bb5585ab0a195aad3c4530bd9568e2e895d0ab23116422b882cab1f0484091958d8be656262f6826103b9561618f827a8cff19fc27e810d021654e61a48298aa2b4fbc89190c0a9ff0a0417a834302a95256189827aa603164c35652458b9a0afc16185f2a38f25cc4bb839712f541ee2e692449faf084c10c8fbe9b970944ac84b1b8426086c7eb441ba186471a13cc2792b0a09e400d8019163638a420d907b16e92c6e6e585dd1636372c0738279001e1cd42ee8019002a0e241c7925d04660dec00694ff26020eec1f489baa60334b41dd821312a5372e13c800f01ce4faa594cb2928b109e6ac5827896373bac9808f5284f309e4002828b0bba0dec58d8dcb1dd64c047ba8f77266e12b47bc94dd226656f46d9530185163dccab182151ef21d8c9808f749b9703ac23294bd2a72372a58dcb1b292a2dd4a218c3c96372c6ca4ad4431ea52c6ea4a84870bb252bc58d958ca97b1764a575495a8863892986d16f032509e6ac5827896370a2c8508795039a545458d4b05866a2c12423c57f108d2ae63798ab8a57f000c95f46b1887e1ac25aec5d916b92ce62ec8b38a3f300748fc4279ab1209e407387351b96176c20d94e904124c326e5d57129d2084c6dc473586f6372a13ccc45189256240ef8735297a47bcab692b5292a0bfc16b848704f15626ac480e72b1d566e9898b8e84f3074c0e88278ab23056c1a68236ab1f4fac61e8b750bb23d64a578daf2747086ca744e219c4214bc9d1558981ce4fac7a955838846550e115930e9c3f52d46ac473581ce4fac1bd85dd001a173470f87351e8630e46d68ee519d23cfc5ba870b14da2ce47a486fd0e021f941f8849b04321c843bb846d03ce54d604895338a0254ae16695218306056a39ace1f06f6039c00685cd27d61774a5e94ff2ae21cd424d8b1107460eec67a5513853a253a39ac5dd01ce1c2c3f28469090e1cd2a7fc28b0b9a3b9c6758c3d1b5e2ce45ba849b04662c6c7ac876904361f8c3b1894f08da0b349ad94d58a02056aa5ecdb31ea6084ca744e21a74614949d34735851655b437e9571225e0b3439a8501015a03e45ba818302b6388270fc37b01ce387c00654958e165252a4bc52f2181387e70f84ad0b9a52bc7bb54958fca11ac7a185012ae2568c8604e1f8b9a52bc2ee80e7292a0a2cab6870b0dfa44bc16687e50e6a140423480f90306056c2438e1ea92b1734a578f42a7ff0b747da512d851652d2895c2132255088e11182fa9ffb0c541794e4f8d761a926e5d4af0b9a003258dcdaf29563d62588c41b22591776ac58b110bba006c1c8838f170a393c1bc8f7f0bb22c6cada8ffd2a420b6c7aa4b1b962217741c8838f170a4ffa2eed4bd16360de42ec8dcb2b6a17726e5cdcb28a350ec1c584969b972c446e58fbb2b5a3ef26e5cb112b6255b416f90349637) (ReplayFast.packedGroup 6 0x226c0f0889e82ff2294453800c82eb007403a8349029e077c0dc81b3037607cc0238a2b0a1e28b40f096011461052e0dc8ab115562abc5548aa7078a0e5c6464149837207845628acd14522b2203ac1b900ea06d40dd8a2702ea01b454a806b151602e40bf801d112a224c0a58149153a2a4411a8a9707a20f146254175829e05fc03a81b50372077c47488ed151605d444a88930292053c0bf8075036a06e40ef88e911da2a2c0ba88951126052c893815b01ce313a476c321040d05d60da81b90376289c01c8a8900762a4c00181b3004223b40ba83171522056c0f08a8d17e60d649c78a9f152e118447a8a992b5a302454d48f5837606d40dc8a2706fe121c54a8c4f0a6a1e12476c1b9036a06ec4768a2691d306ec0da81b900ea289c0a7836904b609545458a8d03c22a4447488ed80764c749bf8a930ad22a541bf8a9891d305fc0da81b900ea2254449814886b70964103435986b60d6489b8867a8ce075a3e2c34728451e1622d83ee8c0f0334651845b0c0d049e12d820681f7098c3034075857616a40938075057606049bf85b70ad204ac07d87c48b530d7c14c412780ea43dc15d817f029e06ec0da8127149e16a40ba8317064a0c74528878509ee12449428c6505ba30fa0a5c14b00191e160da81bb14ae2fcc62b8487189e191c32e45a9868e06cc0c0937f2ba20bec2b782510c0d049e03a814f037606d43c285a914a600fc02281268f0b0c8418b8a4d03c229422d4c1b5037606042b48ae314ad049e15d812701f623e203ac17f057601d42d4801d029e06ec0da878510ca219c2dd8149024e29443d181e1149d1e160bf82bb00ea16a40b8814f036606d402180c500da171c17d83470f0a23d40f088ec8f0b06d40a78b33150e007415d837f154213dc09580fb238a43ec0f088ea8b5306ec0da8a4d11ce23a4021806d238a2cac596927b06fe2cba03ac17f057606ec0da807500d629544328867238a04ac27d84f714a60dfc52b417f837606d43c2817f0b5223f400e80b9013629341048251064245f247ec17f0b520aec0dd81b502f205ec19085b7149a239c474812b006e58120bfc78503e205fc18e817d02f215b48eb417f8f0a06e40dd81b502fe007405c8a27013623e415d80fb0f46049a0bfc17f02f523e60dd81b510ca58220bfc56d0ad216dc0bf82bb037606d409580fb0f8a21944338a57001a00fc5718a528f8b06d401b80430b4216941bf88fb11fa00322d2c903120200322d0c8f711f200320bfc785029e06e40dd81b5144e2a3c05f87c5152207845468347271e05fc0bd85690ada2a6454a81b503720c94551913510861fc40bd83d9036a06e41928aa3152e16942d0856307a22a741e2868b1806121c28c417f836a06e454b81bb144e06cc1aa940302fe0bec54a83d1153a15a42b782bd078a197c64e4b33968207845994aa1968a078459b4a87966a07845a147858b521e140218037150e0aec0a781b51542031403685c7187630841af817d0b6e04ac07d90fb03c2239c474800ca1f723cc47a800c98430aec2e381b5050630840f088f311ea2d0c87d8b4098430aec0da88e711d230840064c3b8f0a2a842d48037018a30ec8bec2bb036606d40be82fb0b6e0d1c09588ed11d6581261dc5a90f0a00dc550806d018a010c0da828306be30ec4768b35166623ac87dc00d01f6303c1c191f09877053c0ef822e984303ec14d4aa182f205ec1b485b901991e160dd81b5029e077c3c295ff14a12a1e2d482bb037606d41908a8710ca219c0bc801d02fa16dcb02812a950f0c8403583570b7205fa2d4c1b5037216a45488785829e308416d8c3e8b53053c0ef95fe8b4f0c5c179435780d645f211ac14f037206d411a81e115190d5603695e4846b06ec0da81b9144e09549c78051029e077c2d4835b06ae06e40da8347046a187c3048a9f265620743c281f684430c84192860683ff16b40bd41fb8172031455041f98692051c2c78563035a45ccb0141f3808e0ae4ae4414f8b4e0d240fc8c3b0366053c8e681ef03da09440ff82fb057a0adc15c81f303f60884a0281b9037628f45678181146a0f542d685690ade06c432f8099146e0f1464e422183f206e40dd85a7069230ec0a791cd03de07b40ff825103660bec15c82bd03e607eca0282b70206041c023818100e215bc10ec65f08f21d0c51c41fb812645f42dc818083e709440dc81b70376289404991750441053e61d85a703f206e40db81bb03e608040fd814f144907ee0a29476829f169c1a48c3b03e607ec0ff81e903f207141ad83550b4206e40db889114ee053c56c8aa10102025453f90fb001a040c0d682f70b361a145438611043a1b6287dc1b7037229fc540ca81007629ec604c39f14530e5c622414f836e06e42d38349187607cc0fd81b303fe0bec15c81f9057a2244100814f23a600ec1108781832e0a72110cca30be907ce61d85a7069207e40e2835b06b20d5c0dc81b7036600840f582210f02024c514889114ea2a84a8482fb057207cc5394aa1869206a40d781030b62498c0064a2981260d242e382bd05721fa411b478183f20d6c1ac8357037206dc0dd8021144a28ac2e382b903e628a2110c1b9036e06ec12a8221144a05140d785ad2645169e0fc8c3b037206ec0da8a27181243ec0dc81f9036e06d453883170366171c99882bd0572))) (q (ReplayFast.packedGroup 6 0x121c2344a49949206f40df836b06ca4d32524c5b5163d290e0e181bd1492295c521805b149a022452e4a43838606f40df8a430112290252bc1bd037e0164042805715ad2926524805714ad29260e181bf14be016c5244a718f964982537c1bd038229bc55f8a9301e62b42537ca6f16fe03bc59e4a6f81e203b45a84a2f895612cc653402785160a4c6444023838607040138023145d29a61ec8a6e94c7413c9064a5391f229445294a57837a06fc57e808315c1294e2da836b0b7a0d9417a853b0159018e2da836b0b7a0d940314a51837a06fc1b5836501ae2cc49a64a33983e304c1468c148d470dac1ba820700c21a8c476c1c3037e4f5a351c37506d6081c03081c3037e01e41ba836b040e01442e185c5000a001c00e8ba511da1a8c1e08abd191d1a8e351915c91db0014003837506d6081c00e86a311da14040f88ba5212a01448ae85c30b6a070c0de85c5078210b4519809d075a29a45f38c9304321004527d2bd03c523f60ee85f091db0dd484a85b506e223b42ea81f529f2077435285f911f928fe0e181bd07e21004518c09d1739178e02485e3008d23e62da85bd0a8223b20f4c5b5037a06fc2de815502a60bc429d406385e655ea030c3d911f228f403180e700c20354628406183d2170c1b885c506ea0d940ee8297174a3044620806118720a2c5b283c1188e0eb4531406183e22e945f0806104022f1a0f4c0e70006070c0e08049008e314406a8c411822073c1d38c3907760a2c6238a3f22c1018e47c8a3d06f606f40df8a3100c602b40aa81e927a60b340e181bd23a6003c00e809b06e20dac1ba836517c2308c6088bf5179206148d6406391f228c451e83cf187214040f883d906e206f40df836b06ea0d945368c4727d6003c00e8bf51792018c61183d702a631441668c41210e318251fc4b318c128c65188a3d91f217142de92d2946323e41008a3111f128ee1b5836505ed28e60ee85f29463007c9f54a2b8b6a17142ec85d7086928a6a75914a944b2f345e78bc1178a0b6ca5d48fd8b860dc42e288fc9207055417948fd8bb20f0491748f98cee0dac1ba820691eb006c00c8bbe91db02b41b5836505e9230600a801b173d19de33b83e9189922fe28082cd01591a8e2da81bd037e0dac2de8365117e1a8c32482f517211a8e2da81bd037e16f429e853b0d46054a45fc5c30b6a06f41b585c506ca02b491882f28cef16f42e283c307de17ec10081f107b20d9433b88bf0f0623041f88c39187a2dec5f048c18c52176c61c8c3d17c2461462348bfa78e0f642e285bd07860fbc10081f107e222fc104922b187922fe0e181bd013519de0e181bd06ea0d94118809b03e230f462a867717c1229e17980ac913f0b148b1489b89ee04a2448c59109992186303812a8fe713d423d460789e213dc23d451b9b8a37241fd8dc288170b841e8c2dd1dd10d66275856706ed08761b081ff86be09ea0fcc349021a06aa0f9c31f0d9506ce08681ac82f30b0409541758d32299a0a7c3ef0ad618020a5c14b1e3e408c80f414b8296409c28b8f208297144c2888f2480eb0f142a587ad0fe6146a01cc03903f606dc03a81b5007222fc46095fb15aa00320a4c3970815050e3b788150c6d040e95886d881f718e42eb85f080730a7403a80fb036e06e40da8a710072223c4489602807306dc0dc81bb144a008400e80390076328c5398a7b06b22a1207dc1b7037201d444781bb144a06d45388891012a29fc07d8103020e2a0400640fb836e06e403a81b514e20d2414d81b7037201d40dd8a25036a29c40498a77029e03ec53a81e114f20d240ef8367057a0adc17a8c570d764b4207dc1b7037206ec03a8a250172053c0ef80fb06ce227a07dc1b7037201d40da8add14e101d603a834902ea03ec081814303fd03ee07d831d056e09ea07dc17500ea0d2410e80fb029241ac0bc414981f6087444d8075069206e40dd8317064a0a7c08381970292218442f81f9001a45cc2b4847911d90526453889b00ea053c0dc8093012a08d4002800722e600ec2b4856d073e05240fc83d1029505260dc814911ea2aca07dc8a7113605d40a781df037206ec07d8369062e0c94285860711d103ee03a935b043a229c44d81750692053c0dc81b3280a23e417d81f3263a4dfc2b4856f08f203ec476c1b9037628f45188a3b147228fc23387430d164fb465441f382fe07cc12a8253008d0876453889b02ea01d40a781b903760a0c1b78367057a0ae4a0288ed26b651bc98e85b90ad215bc066821c91db05e447c819711d923e60a2817891db23b404981b911f208d60bf81f383e608d400648f983724c7401d937f0ad223e447a8ac5158e0dfc56548f9954e2aa41bf8aac91eb06e40f08ab7156a0dfc55d48ed808e003c8f88c0e91d328b451581e11461229e0d9814f03be01d41a4817511360c8444f832105f60974ae4931d159e15bc2ff489f86de081a44dc1fb00e907fe0ff81ac83f703f415d8adc82eb01d41a4817505762ba20bac01d00ea0d240dc81bb02ea02e4430804710be0ae40068103052d05d603a8349036605d403580c500da07ec17d8895864a18120fdc14f03be01d40ba80c52c0201ac00e8349037207ec0a1817f112a003411781f2912b411c11a41fb818a00741a4814f03be06e40d481030a1605fc0f981fb046b22640f0889c83e7) (q (ReplayFast.packedGroup 6 0x2a14544c20100f92a163698bcf051e2f62532ca2500320f6c532906d19160f2c0de81bf0a0214440aa80d719052996369956d18e241bc0de81bf0a0214440aa80d718d5294e3678b828837106c3804a2586ca0dac17b838d0b6a16f4056854103de08241e983f10da6070c0e08a25184e294c00c87c717ca2d946338c7f25422a3c1d383ad039e013c5d64a538da6070c0df8bcf053e01e492e8a890f8e31fc524cb6517c928961b2836b05ee0e342da85bd015a15040f782090da629cc1b88a2514a60a5c5788bc517960b7c524828b071e2de2529c2090032292636994e9187128963698af117b60064a748c70871b31641b5836505ea0dc41ba838d149223b45468a251453039c5e94a25803228940f880e7195631e416e928c944b02b428080e7195631e438582dd10821a443578604871b0dac1b282f5037a06fc512815307191de61ed906e871b28941b5836505ea02b428086d3038606fc47c8a5314520e3463e8bcd184a0a7c16f807917562a040078c7529762d945f1438d950a308c05685010da6070c0df838d17b60a7c03c8bbb1502003c64c94bb16ca2fba1c6c6d306fa02b40e181bf071a07c403e877903ce0824532879325062f62532c5010da6070c0de874b24664f123bcc6d3015a14040e0877b0ef21d2c838814121f203b438388a523910e3636980ad0a0207048a587910ef61d2c0a080ed01e61c1c5638acd071a11bc5654a29838606fc6458c73179e309c03e829f03e228a45d64a5386d60d9417a80ad0a02294c6458c73184e006417090ab17fd294e47c80ad0a021b4c0e181bd14a631f4612801905be52ec5f18b6518ea027438383f10e021e4c3a3826f291e4642529c0ad0a022a145298c3500322994357869114f31c1c41f4a6580321ed43024a5380a202b452981f11526452ca98877a94a72a1405685010c0a1abc52980511525294e3489531107d2896004864706fa17541b5836505ea02b423880d711da191c2808a73038606f45298bcf178a2f6c5e682db11ea53b45128779177a2d6c0f34a5394a60f4c1b5836505ea02b423980d70da606f40df81c114f22ffc6458c73184e057c1708a6494f302b4238847301ae23b43238501038606f453c8a85152653b43bc81e70412026c5154a93950a1404a388c3521563032542c2db05ba30d253cc6d306e206f40df836b06ea0d940e08c7d17f6309416f815f14cb29e456d80ef1611298600485de831b035c0c64a3f875a4a8214fc01d053e2a2a519c00527191dae003938c8e1b0de42ec95b48da729cc60845df837a06fc5428154831b06f40df818c853f01849c6418d8a6a0552013d16f0319008e01185df053e29841b8836b04f61294642402380460a7c5308027038a29cc2e185b50c92178c00184d126dd177e1b881c3037a008c14f8a61013608249e383f10b860dac0e0876b0b9209ec2ef804f0bc254143868a328bbf0a7c3b585c906e20dac13d81c3037a026c10493c707e2170c1d385df2a0a28cc369828b21363252519ca731465178e0e181c10bc51dae0e2829f004e44349e383f114e61dac519cc1318d257b484c8c6a8ed70a7c01381c5221a070c0de8a61013608249e383f10e1b1b4c13c8ca48da729cc60b8a330ed6462214fc1c506f217642e18023167229cc2da90cb0999008e0e181bd038a29cc011837916ca027404d82090bb2443460e83790bb230e40e2910d07e20a7c369828b039a1da43b3906120e232b494182cd242a02b2369c1c506f217648868c9e853f07141bc85d9221a3212013c37b14c1008e386802314e6170c2da84d1147e1da43c9882515260a7c0138c67051e31ba14fca930d0a06f41b8836514e60a7c04081df037e299416681ef27f208240e68c6718de31b4259866f04d62cfc58186d305fe04cc9ec4a6586e20d94539829f14ca09bc6444a6583860704259928314ca2b04633802903952a4e5398c1f182628cc0e6820903de451c60a4a3f947e1c32519ca73146528fe54987068ed729cc9e78a2f1835008e38680230ed61da2011ca73182e31a463f828b06e20d9414b8c97147e072c3c980230e0d28fea25921e8ed7460c600470d94e62e843868ba9175a0a2c51f85010a661dac5d94a618b6a070c0de85c514c202723b5c1c3037a027404d83f104121dac0e64a3f94e62e840e181bd17522eb414580ad059a467c04d470d94e62e845d4837106ca07045da870d015a0b341788297175a2e8c145826f0f2a28fc5d98b65176212aca244a3f84de1e4c3f18513164a518c0778ac28e1b2ea45398ba10a021c3429c92bb175a2ecc1158bb7147e4194a56470d8a022ed45d48a73174216d42de853d16ca2ec438682cd279a2eb2386ca7317422d945d884ab175214040f78209152a1c340e64a9594e62e841498bb89527004c5fa4a91a13a0732547d1a103912a360738c829517070c0df801d00f12a265e7801d15022eb2530c09b045610b252dcb6114b600ac5524a43838606f40df8a4314c22a245b5805515f52a26041808716a52a1e1d6910a94c7298c8574a858a6a14e45244a818b8617141ca8a808cef070c0df938d0cee01e2540c3c1157929461b583650a6602b452882f294ff0b6c9814a7b8426486a53bc6a300f929ce53980d527a529d689787070a021e4ca6d80ac94e74f4c52fc0e718a12976280912e94af) (ReplayFast.packedGroup 6 0x1dae01195c88e5f008c71046d380464f9a35ac0232acd1a8e01194d08cef008ca5f45e380462cea1f3c02307cd177e01193a68b8b008c5ba45c380462e2a2dec023276916d601193e4871b008c9b5437780464d721bac02327010dc6011935486d7008c9c34365804645e217dc02322d10bbe01182ee85d7008c889429f8046387214dc023224507d601187b083d3008c1bb41c380460bea0e0c19f253106fe1fe92a0837b065c8cb818d8216059615d812e827b1a2435a40ad8e0e1e4c94140a187fa0f2203ec209233901861fd91ae809f14441e54023827a02b42e48023009e0634098837b0da629cc2e185b506e217141b280610006039c0508a650996178c14d83c1176a0eb4537406180fa0184011804f0bbe07ac0de81bf02aa0f3c056837506ca175c9e38236827b013c01181c514c102b609e8a730b6a008c027818d0b8602b426581310da60dc40df85bd06ca07040738a8d14ca301c248829b145e329c1478b03158203745c0413d815a0594011804f031a1b4c0de81bf02a60b3409e8a950da606f40df804f02aa1404ad9958b18010596007867711e904f6011804f031a1b4c63f958b190502b6011804f00fa01840de81bf014205540a985df079e07ac0118b6500fa01841ba8365046e18e430081650c490286011804f031a0f1c546404f8046013c5b28be1004601f41f488f518460dc41b5837506ca02845fa815f1791013e623802300fa0fa436981c3038223d438586fd0f864134056813d074e013c0e78c6129fa30e209ec6d30f4e3182056cc23015a008c03e83e911ea17142e183c10da61c2c3e18a730b6a070c0de84d1027a0eb45cf8bb902be46ec05083f1146104f63698a7306e20d9414d8a6e815b008c03e83e92785018e39786008047008c03e80ad0a0204f41ec8c4d174a29c41e5402380fa01842de85c507de1dac519806303d207d401192c906ea0d9484a823683eb16f42e2807d07de018c51d91cc83d317142de807d07de018c8e6836b06ca0bdc36986490c8a321465285dd1861018e47c81e90c92018a0f4c5c50b7a01f41f788f9027a2304030876b14660f6462c86bb221a07d435285010e021f2c1e58c4c827b01f42de85c5053e0fba056c07d0b8616d40e181bd037e17142de83ef147a48c4001807681431b4c3818749117d01f603e8019001e070c0df807914ed01f61c686d306d60d9403e94c303d2028417586a30f6a0bcc0568501027a057c3698bff0bba301a3daca5107191a8e050838d00fa530c61286a30a6602b416694c30f691a8e1c6807d29860dc41b5837506ca30b438587e50d46295c5f847b58f6a2932351c6d3095a30ca175c38d00fa530c369837106d60dd41b282eb17ba2d949e3931918520fc48cd8c2c85d702841c6807d038606f41ba836526320bac5f5939927a90bae03e86d30bba292436982eb095a12ac64b42eb80fa29741ea40a1871a01f4a6186d307aa0f4c01185010a660fc40508beb17ba17745f240a18da6028438587e506ca0dac1b88375185a4f845f841e9871a01f40f4837106d60dd41b2870b0fca0f54280853317a64f845df41e980fa0e341bd867707a600140f480811456443462c41e98cee2a2c51240a1a9760bac3e3407d838606fc05088a703d22f1403e82010d4507a6453838d06e206f40df836b06ea0d9451a81e9166223b45144a35914e0e340e181bf0d4601f499a8bd683d306f40df8b3103d1229e050838d114e0f6c6158a350d464cd464f4a35837a06fc5988a8503d1229e050838d0da6229c01186a3146a290407780ed0e161f445218a4da66a30c2521c1bd037e2cc45218a751881290e9e383f10792326a520ca41149928d60df81c1146a29f2453c38d0142229c38587d114aa1a8c99a8c7b193e0f241e583f10a02290c056820914bf0b348ce4a558da60e3405087070f261c2c3e88a5514be02b41668c27250630ca52fd1fd185529560de81bf05e22cc452f8152914f06f40df8bdd114e0bc4598815301ce2faa453c6a3114d28d60e181c11552015451a48a7a66a2fb2050c38d01421c043a388a7004629ac1ed8a5494d71b4c6028be902be22fe0c2813b117e04f252acbe10da606f40df818515be057c5fb4a41838606f40df8a4115be015452a4a41838606f40df805b00b22902453c38d0d464cd40508c9f2b2a1f44098836b06ca229ca1740a1838606fc5408a890d4629ac03e8bd1038606fc03e813106d60d945498bbd114e0282549c1310da60dac1b294bb114f14044534a81950229ac544c1c3037e2a249e14a81838606fc0ef82db0d4601f45e74a7780362efa535c1c3037e29dc5e640a1838606f4385919d0fa208241e683f1014129360e181bd037e2cb456b805714992996648818d185128965f08ba516ca2a04623413d830a04f21c6c6d3037a06fc1c68a2514ca0b340a988ed01ae039c0f788f5151a0824383876914d631aa532ca2514ca2a4c0c686d31902301400d87070f264a0c6504a93944a29945498501152e2a64ad98bfe95331b4c9e895b318152a5e1c68a25152e07a45328a9302622bc43698c8316c6006454a4a97944a1b4c47680d701ce2a3447a8a95aada31aa549c1bd037e0f540aa80d7150b039c64d4a6594ca2a14007801b0cee2efa542c38d14ca2a145499303179d2a4e0e181bf15112a161c681c3037e))))) (q (q (q (ReplayFast.packedGroup 6 0x15b41ea85d1038a05dc0b98aa89513158c2b683d50ba2038c32e8f7e8d931744071865d0d7b07147ad44cd8d7a133454446bd81c61744004856b0ac2159c2b783d512fa11f44bc8a9f0d7a1b24345d5f314c20562266c0e30ba20024266865d12f21a2c2b18aaa9553567caf9468b81c613344bc85d10cba1a2c5548aad0a3e2a7a556c4cd01c600244bc85d10cba2aaa554c0e3001225e42e8865d038a0a045548aab88fa2a7a554c521153d1a2e07184cd12f2174432e89710d162a7c28f8521154f102c2864a9fa8163e1a345c0e312e2232c4c185d1001225f40ac86ab026e1a2c77b44cd81c61744004855d0ad213344b88a9f02b21aac16d82dd1ded13360718569119615942ae84cc954b174400481590d5657ca551c61b26ed2a8658d8de2953f25c446589830ba200244be81590d5604dc3458f1c953b145c17089ae8a47148c1ea4a2b81c617445154a8981c62a742e88a2b15112a7607185650ace15a42ae88cb153a13362668604953b25f446589830ba200240e289710d56056409b868b1e252a262e88009038a2a747f7930b153e11f42b48a88953f07147ec80e30b7216dc17d852105023fec78882df12e12a2607188cb0ba200242b3855d0c0a25f426689710d5605645444a9d838a038c2e88a9d16b215942b385690aba3f9c30288cb12fa144426686ab1ff52a7607181c528d625e254cc77b0e9604fa266c5d1038a0c5453086a5068a133254bc4e3056a2062546c1c504b22a32549c1c5151b0c541034a8b858a001403f807904b22a1602081dc94ef0ac4b0344cd85e604c42664a6180120714a7f497588760f142044943838a436417989910682071c4ac47f1838a094411847eb8c7217fa266c0e312ea260c18885470d0a0bb457987fb12662134424875700a205b2244c50b12c1038e2e88489150a09fc32b82c315262a5c549855f1516071407184cd0fe21fac34588db12860b7c170815f1c81288e31e862892872a4c2af8489099a1fc43f5868b13e22a2c46d8009152a05642e8930b1452121c40147eb95162a4c2af8a95001205642e8930b0fd514362868ef68fe300245458a930abe2a540ac85d126163bdc28687eb935e0f94af9450d838a3d7c16d8f6c899b00245458a930abe2a540ac8a8511c226dc50a8137099a288c3468ef6899b2a1424485d104fe195c16185ad03fe1b9a071c00915162a4c2af8a9502b2250c2e8930b150a12242db85ad0a8e038c47089f9136e2854186813702da28a43f5874f0a1a119c34687591416288c26686e714ce03ac1948191121d038e5458a930abe2a5424487f101c626ac4f881370d161faa3f8c00915162a4c2af8a9502b216dc2d688cf11b61a2c36987f0929355dc7f947f1838a2a323f5c00915162a4c2af8a9502b216dc2d686d31aa1038e549855f0ba22a14244827f0cae0b0c2d680e304f60d7c3f5868b0d1229da3f5c5d1150a122413f86570586038c13d835f15162a4c2af8a950b5a26bc34386e71371146678585111e19038e4a1830f0dde00245458a930abe2a540ac85d1150a122413f8657058629842db85ad0a8e07143fd8843109a21143f587f10eae05b40b780e301ba09ec1af8519135e22d4099812f121206bc4a48a8d951a35ba4a4c005289d14660db8009000a04dc09a817f21f626c407f80eb135a15d423384d70f5a12d428c83f307524a824a1ca930abe2a2c5428a6112922a644a14a9b96261fea54ac009038a2a5254cca8515261744244827f0cae0b0c54bd495281d250e00481c5128624dc54ac31329fd250e4a188c500120b3409b868b02b23bda549ca8514c21812546ca8d1ae60b6c6a84a8d85c20b746a64a8b8ba22a14244827f0cae0b0c4184a29838a28a47864a89838a04dc79d8f1105ba3c62542c6c504fd2a0646b837f11a529f602281dc94eb24fc02d89ce94d7015402b893a94c309fc362831b0912174432b82c304f529762e685f0909307144244489838a15942b3848900a2297418d88498bfe097410344898aba29842b485670aca2d6400281c504fe18142ff865327e60c6c12e836105460b0415b820700f2212446d88e1111e237c53584e92bba1222538c021023521262dc85ad0a8e174400481c5036e29d442489d9142a287c37884e914fa0bcc17a813102aa1a1453886a494fb2854004911502b257ca424c5ad0a8e071418886b91092213487a875702da04c4179911521c626645098aed0cc629de3738a1694eb002400281c5116a22ec18886b9109a1d5c0b68131026e0bcc0bf4a7385ea05fa538c07513d229be04a861b086501d62bb843b00e929ae0e286850d160bd44674a65838a187c1184a618012576c13f4a5d8ace15943024a57868649fa52ace171c760a2c7254a51a5fe10ca526c24f01692926994862c9487162c1d24a418b1607a251ec18521890596085811109ee059251dc197021528d60aa831705e903e614581cd216203e2174c2e928e528ce36782e1042a1df2518c56f064a05f2517c47b277211fa515c6c50cb928a679882dd1e2d1c4e44e871312d1263e4c6898f001928961d6947c937b427c0e449bb937626f42ea48f9800a001c2ea47c5969a148c0f4402380461f12111c02304450d66011835891eb008cae848ed804656c2460c0232a2922fe011931e914f008cadb47b5804656b23d8c0231f89) (q (ReplayFast.packedGroup 6 0x16442c5847f0b3216c407185af05360fc4558842b158e2b2c5629013202e0b34a0e8215214d2b2e56381a7085603ac14e85d1001216442c5847f0b3216c407185af05362ac41458ac3132a0854564c4ab206d2b1e0d3842b0b5e038c35185990b620a6c2c58ab1200a40a410a8ac2834f174400485cd02c6069c88f8f6b158e163c2cd81a5033e11fc14e8ac9051626544c6899915963c8c289902495970a2c55885cd09560fec797903705b64bc43164ac982c62b1c0d28e88958f069c0b180a313b23a240d381630146276414e8209013a09547b580810ae62ac400481c5051623c486b832f059a0b6c16e81930ebe216c36b89a30b1a0d3c0ad82310dba3cf20d3c163038a17342c485950b26027405182550412069c5618ac5068250b41184ac58ba20024356815b15892b0e075829d15621744004828b133223c44d190d7059a1a3409c86ad02b63cf20d3c1630b2a028c104809d04aa164c2c48ab10ba2069c35686a5059a0d0418c81e70b661dd43bd904d0fc63a24831859509360024261810905820b247c485d108d2120432d940a834f16542c48ab1001228ac0ad81a7158a3b8c79e84c305b640f428989ae945700240e28281068228d20d3c5950b122ac4004815b153a2b1473a82dd098626bc2888f2e82c72ac42e88009038a17340b181a70b1216542c98a2b041208cc31282570a1608bc1a086ad02b62b0c5638a9d1e46131c73a4ac7a05a131c7714ac38ba21ab4004815b15862b16558901d153a3c6a561c5d10d5a2ac414589991346261c934868d1e7928ae0d3859302c62ac42e6862d158637b46f38e01098e08545154ac38b9a069c2c9862d02c62ac41098957080240a480b84c714573a2414e81c98516253a0d3c1631562174400485cd223e37b410981a712ae1004814862d0dba1634816847f12c2144481241a79562058c2e6911f1bda084c80285af038a08cc82381a7053a3b0c14589950392163c47880ef0256228a0e4d00515621744004847f1332409428890d7205a0b3436e86ac82c7174400481c51456082411986091586069c6de83fd02c6277c23f81c909563a22561c1c50466174400485cd093616242ca85930c4a095c11783410d5a056c55d83fd20ba23fc4f589a90d1a04e479e4abb9562381454e8da8834f071411985cd1576166c0d38ab3962e18920e4cab12026072455d818303361c9416d8f2e8393404c14e8ab31da9058e1fe82090ae62ac4280858d0b1e428c1e689eb13b223fc19787c90fa21bb485e829d0e424134852885d131a023c0e4816323f528ae55885d1001217345618213042a379c700862d26ae1b742c9858d1456381423f8d9505ba37ec28893cc9587174400485cd12ae0ff41fd8e010c5a1b742c9858d1c0a11fc4b085111bf52afe38a90bc8a5317440048528957b038c2e683a3097e1a8a55dc0090b9a042c4ec81110c5a2ade15d8ab586960a62559c28b13192ac60e28f5c955f26541cb8988955b094c1174aab89de4122554c6970bfd14a627984ed08f50bae29485cd05f60bac31d85ff0d2e1892552c0e30b9a0e8c5ea85911513104c0f44a2b80121734085811113b20aec051829925f238024ecc00902164a7408849438ba2002423d858908f921362e880090b9a130488f858b08fd1e46015802912e617ac48b4757842608542a24755889e01ea364c0e501be223a345c5d104fe0b04ac24571801200144d7813521f515be7138e231c0e09e4716456b8b9a13ec16295888ac3002408689f713da22bc4c880f12bcd14964f38397139107e60fc81ae899b00240e2819f02aa028c0a985310682081618c82f481c7038c2b28567040a1334302420581c6159c2ae85d1038a1aac10285250ac215ac54e85171ea253bc4d7456b8012038c2ae95db16b23dfa2b0c00901c6157410295db0ba2159c3558f948a8f26e430889508a4b0024071855d040a576c2b481591de513360718b590ad2159c2b2855d099a16e42d685470ba2002400281c5062a29842ff88490d0a1a940288079068a0bcc09881550a4a29bc2b088d511c2234c1e28577061651922b0c52501c6159c2b284cd0a8e0c240b687550eae1f5442687fb13b227a41e2843b07bd149607185690ace15742668547142a236c185932e840b038c5ac85690ace15742e88009038a05643558aa5135e2a9c2868f5105be3b9a071c5d10012038c2b585610ade0f5423e8a2b153e27c4102893f06461b0428fc0090d150816071856b000a00242b785d10ac211f45158a9f139e235c0f8805b00fe3582071c0e30ba219741028a9f099a038c0048a890ba21974718820501ca1b240e2847d0a42147c1408aa7119d081610281f10f22133407180091512174432e8e3111ae03847b48f4b0b7218142af930b07da0f944f88f871ac23dfc552851300aa0b34779887d2ada055413180cd032e3a1a102c791099a038c54485d10cba38c446b80db115e27e47b482751e961b242a3893f0d7217ec4268571139e1d5c1028d6102be0f6c77985251efd081646b8051040a2a2c0b6892302620b6c4a189aa8f231744071865d13f2419c49f8f6900122a2471884cd04e609d462d8c571e961b242a386b90bfe0f94427855f26160fb44f88aa5059a2a4c3c8823b05124772544c5d10012158c23e856d01c619745448a9f139e27c41ed8d610ac6) (ReplayFast.packedGroup 6 0xc2c4db4b6186de05d401080cf038a0b1c15e82c906ce0d845b088a3116e2dd45bd8b7901452dee2e88009038a16540cf858f01260bcc860847f116a2b6c3568efc96c30dbc0ba8021019e0f7416382bd059200bc5b085e515fa2dec07880ed1386165447b4b7b8b9a0e842e8800916f6028c4a98595034a163c0e389c308fe2b725bdc1c506de0d845bcc63904612dd60e2836f06c2166c0518b6d8c3a08c25b0c5d1001217344ce8b33223e043450180f11d12199c5b08a1c96d70a3473e4791804205d41ee80e305860af4164836f11421e44017887112e6033c27c81e916d617944bf4b6b8ae625dc450896f001217341b783610c5e093421f8b33021a25ec0788b6b129a18a40e3860f1d2d2dae04081c50462024c30488ef0c6a0cd45a8d14f03292cce0e285cd06de0d842c985950c4a08c4051417587ba0b0c1648b3302ea22843c8802f10e2117c4b94b3385920b1c2048af3800a011c22f804c82eb0f7433e85cd058e0af41648b3315e62d448238b6b08be115c22e809d0c4a05d47b4828d1f2505d60ba82671e8105d60ba802916d905d6004800502ea05fa5b6c87502eb05d42ff4b6b95e60b1c5b2c5cd0c7e17c25a8c7f715e52d0644e802910d92bce0e282c9058e0f741b7836104620af45998af30b6219f43758b51074e117c22b83b3013e0f4c5a089bf111a21b43088fc6968300a44568b4111392d462e685f10742118422c8b2d013e0f4c456889d10be2d06043851a9667228c57e802908be21ca579cadb038e00bc014895308be21b2572c99d258221ca3fbc5cd0c7e18a2204c67d19ed0f7633e80e3000a071416382c3057a0b241b78361122e2b945998b4112421fdc2d883dd081216f411886eb122a24bc3088cf48fef0b1c5a089210cfa2ccc57282c9112e06e415e891901c6002415181e90ae62d942f289290de610fc5a8810d124a2bcc26e8e890236199c39e8373125e1d643fb858d0b36430449388e51d96142419a819096a324a44908897123200242e685930b2a24bc312810911ca182c0768b5096cb00145b1c04d19ed2d0659982c70b9a0af41648b4316812cce57282c7000a0af416484ef09f201345994b4388a22cf622985f09667225c004810d15e6334a572c2c70592225c5a18b3d124216c434082c3122e0af448c867d038a17341b78361081208c43758915125e184457285f1123a11845994ae5922a248422f8457076621a404f83d3010e37846e4828d1c0110261ee85b1112e06e448c8009038a17341b383610c122b9431f862909a224a483d904702121bcc22f819710d20bcc12793b11236451435943dd924216c421c88970372246400485cd06c204344928af30afa13747448667125e1bac304863f0c5224a483d90470de6117c22b808110d2247c12793b11022206c3eb872d0ffe10241ee80b296871a0416382c9112e0af448c80e30ba200242e681e916822d0c88f810d124a2bcc7448667125e2d862c6847f15ba2d6e1468b539d5e12a47594b438d020b1c16482bd1682248407181e90ae6225c48c80090b9a0dbc1b085950b26162408488e5125e249c0768335168624742f289290c4a182c5a8cedb1d6a2d161468e9696871bb44728921004206e40e285cd074e139c015843d0be221a48b5808101460654118875d0eb21d7c30487d90f56216c0c4850708112d0644b891901c600240f4829b0b321644497810915e2249459fc6671d112cf622a845110d22cee015891c966f0a3c1458d0a937f26fc22f887a966b00b4454497d933225f413389ae966700ac4344b2f85be0b6c68a4b2d805200bc43b4b2b838a338c66e8cd7153a3342592c5930d49138e27184e713812c7e0e28f3f05ba3432589c84d03d12c260998e6c96070a2c1468e1895fb2464017898895f716542644af3923203c44924af195e226540768904915722a4455837f115d2bc607780f111e12ba646888d9072e2352571c0df01b6235a523c009000a228c45088ab115e22c4449817f111e1544364833501e60c0c0998a46942b26844c188bb142a243c4db88e10a9e0cd407683030266036c5234ae1812e411a56fd5f313312b767488e9b09523a5256dc897038e227246dc93500d6233228fc51f11b52b5e181830d06122db2566c5950212133a16bc2d70b0e2b3256ac2b915692b4607184f10c7e07a2566c2db05ba1c560c887150dad2aee2c0858714191c961588674834f00240d385990b221c9455d8ac582223a2255dc1a7157610ac2c585b101c616bc14d85990b221c9456285d1001211fc1f88ab105060a74566810b042a0aec81b829921d20cfc0ad8f349577069c2c585b101c616bc14d85990b221c945628ab10ba20024568811102162b3415d821305320cfc0ad86ad15752b463928e88959b1744004829d0216276415d8299067e25440ad86ad05b60b7479e4ac580122b1475c8acb82222b1e0858ac3867e4a6a392c1a70b2216642d880e30b5e0a6c2c583f115620714075829d158e2b2c5668ac31bce40145628425059a08cc392895d01e6253a566c213042a37b42128e0095972b1c075829d0ba200240d385910b1611fc2cc85b101c616bc14d8ab115960a2c5618995042612ac6fd4acb958e174400481a70b22162c23f85990b62038c2d7829b07e22ac46f38ac52026084c16690a728392b1e2e88009034e))) (q (ReplayFast.packedGroup 6 0x1fb442b4c0f822600ca606c28d1e5d302e1de8048981305545ce8158980f4a1c7c14071a54614dc97b82f100e20562602c2f127f10ee625f83b90745300e1f8945891db23b423e4c01833605525ffc0c101392fee88f93f505352fde299847c97eb46ec25987bf1046528a5f9c25527292e461a88b9097e328c40be85630d512eb62bf8bac96c315fc5b04bef81fa06c22d1d16500aa4bca2cfc0830672167c2d192d497db010c0964149887a05225f5c09514b12fa689b802d28d12f9e2c380890c22546a3c5d0bd0f16087a5f2c2c503b92d46358808906722d425f1c579066e198c5f0c6d7242219d20b6c55b062205b25eec0dd0aaa05a25edc58b08652f6617b8281068207aa5ebcb0302ea38225e9c34f0dcd2f462ff93f10c051fae62e914f27611b1636287ea979f13b40f44bcd867e0dc25e5c31903850f461e88ee69793163429d4bc78896139c01582af01b645625e2c05701b632ba5e0d3b116be29325dfc00b0b3216440854bbd858e070a0abc31102ad2eee1e78604977306dc2ad92c30ff52ede0db854f0ffd2ed6192835485630ac433c4bb38cf607a21d2c3a507812ec61978192874b109c1d24bad8cc21b5a5d5c64f0d052ea607682a902352e9627087249747119c2ba8b4a974316143954b9f859213f48694b9d868606c25c8c59b035920de41b85ba971715945bfc45703d12de600e91d7064201e25b1c4fd05921a0a5b0c6670dad05262be8148968706e427487fe966b1bcc198860b0d12160c8734a4d889a29320c7c57501de063a596c4f103d11e5e077811a8d73153435c469b8baa1a6c3cb4b059b8e3f5c7cd4ae1843608546ee4adf86260d040e14adba8b24aec29c82f125552b5e1fd821521452b3614984b301ed291e00a8019196128560d18197013207bc9b682f68edf229c9f784c50b8a107420c847916b21ec228fd14925050f7634981e70d9a082431642958a220b7491a846b0fbe1ddc41d955d03cd050e16382bd05920f740a1851f0b6216642cb859116660a5450a88a315fa17943b74a15942a2bc444980f31161285650a8a47005222f459f88b0948f223459f8880942b2b8473c81c71d1225b4433c66712b91dbe01085cd06de228c4d1899d15e200a44398ae1019e4ce4340c94f0c1a3a1214ac51f0b5e19f415e81430b2e17442e685910012162c23f82c9166616641ee80e3000a0b1c3408047009a2b842f2848f0c4e0a544518999134626544a7899d13222bc430684671da10a5614a81c70f2225b44ae8af1167d1a0634088151a111a064518af119a518be27c845103d1147e0a180e30b9a0b1c3408b4303d110265968b3510bd05d614790fc828718bc33e8005058e0b240a185e516c5050e3b782c9057a05d4071868103d22ccc204862f07ba19f416181430a3e205656d924919c1147e1b7817508120b2415e82c30cfa0f7431786810ede050c06780e303d20a8c451896f131a267440a809316fd050e07181e9166615cc2e88009038a1734151836706de0d840a186090c52189482385930b1a166c36e8081017211fc86086cb05ea081c24783ef02b605f428f8a47142a2b5c57886ef159a219c4cc898b1d960f144c64acd849a09144a2486796f22c144854143838a08c45398815038e2594126843f0286075a40ac99d129e093443386b08edf18bc1ee867d000a071416382bd05920a8c1b78361159a2634684804d0bca2674126843f03aa1dbc40a86350d621824118894e959b10240ba80e30d0207a431783dd0cfa002400282c7057a0b241b3836f06c22b7c02683bb0bca2d84566849912852e064ab89e50c1a27aa5bdd0c113c625f46f04b6181c607a45b085d1001207142e68b7b046218942c686dd218211fc17a848f02b63bf4af689f096f7038c0f48b610ba200242e6862916f616346ea8294846b00240028234852b038c14a4b7b8146038c2e88009000a430423f848f2bda27744ac85a50112146a5b0c0e30ba200240e285cd0b2a166c2c7862508fe08c414ac48f2bda22bc4fd8959052a27b2599c009021216540864adf8012033c67f8b3719aa06940844adb966e0a4c68d440985920b1c00280470c5e1022539c98d038e255a3c8cadb114518be0ba83dd01c60b1c15e82c90d0207a43178791114622b442f802d1152179445b8adf208e2b6c5394adf838a17341b78361013e0274118859b0c4929ce2e690470c522d0430780871b911e460ba80e30d0207a431783dd0012173415e82c900522cb4439887b0bca221c3c885930b2a2ccc312888d02122194823860b01da2d040e38e968f2300a443985d10012173488f810d110203c47448667111a16342cd847f013a2b7482381c7168118be1b781750042033c3c883dd001200140e285cd058e0af416482a306ce0d845b0862f15be228c456843f16f6028c4498231036a18243128b810dba29ca5c0c24d06560bfc85c4b7b8b362dea56fc36f02ea00840678b610c5e2ccc1ee824d0f2219f407185d10012071415e836706c206e45bf859b033e163c04982f3218211fc35686cb16ea2b7caf989e313fe258450b860f108d2dfe3178b3307ba09342b980810cfa038c2e88009038a173415e82a306ce0dbc1b080a30462182431286dd0b1a1b2c17a90c108fe056c5ba8adf16f306e43798009000a2c1447f90fb087e0cac85c4b7585fe) (q (ReplayFast.packedGroup 6 0x1e3482681cb038a0ab46468dbd05fa0c24183809b126a236c0934f3195760a744d18a9b10b61d7c19e81c51d363aac38a8195026202041098ac3129d2eb6004828302222eb2797c0f31d112eb66438e88958707141a08c2505e512864888ac312022eb479784a1120a0a7447886671d12241414e88f10cce321e1458f4c89430b344828685053a23c419b8b6110b6199c376857f0012321c75c8af1112613dc7ec900509561284798928526de48f417d8f1b201a140434f84392992494c4874fd99f56038c2e693f5223e07a40d3841920193cbe4828911175a0a744788667158624042e88009000a1a9c87d8f2f15e2224c93e88ef04ce3daa520c0e30b9a4fd4520911e9e5f002400290fb053a23c475c826711de195413f4bad9586240448889050afe17440048005038a173434280eb13b2044408588eb05060aec27b833b19761a9c35690fb17561404486866109b62eb442b90f50fda12dc3928fab1fb608540f0901711ce2b1e2fc86268e4b11ac3f287950e4a09aa561c911120a1744004848108f62b0c79786ad1212119c7988ac705393cc64828009022223c433390131f860a2c76a4ac3922224142e880090d4e2b0c0a18cbb022223c433384810ba23f64a4a865c9587120448285d10012195c48686611e623f6456181109fb3406c7e6829d1dbe0a2c4784f318012042c449829d15e23b7a797c009120a244400286850d3e43ec1988f2f121a19845d6885721ea2e944778f3115da224a798c4810d153cbe4888009120a3cc43338f2f11e13cc632888ef0012001434f90fb0ba2120423d89051e62044447882671d72404c57884ab112640147e2cb39173d3cc60048f2f853a042c790c6bb16c53c7e0e2840f082208ca26fc4d709be270a78ec5550aa2234a78bc94d122a3c5c126824512ca17e44984f1792a2578c48a45a7838a05342d34f0daaae1eaa38acabb067a1c52769c45500952e065c08ed1a58e18443078a1c9d970ef49924e21953e27ea26fc4df09b227b270ec41703d115c618a85c3109104de2b881370266242270cc6f30de22862709c43527b608e2708c6d9031215fc4824dc7869e0d043534a27944e371a707c58f068605440d74e0d8b2653da705c6ab0b1a1a9a21fc43f0c6d38262278c2d0536320265dc33f05312b5e6c58ad68f5b15f442287ac8587320435d86450d4e547c65d8657058614e417782031865381604481949bcf060c24d8af101e6228a6b7c5872a321b526a8d51f1976191435d865705864fca3d6c1bb09b21eb26a6c25724dd345631c86ea946f157c2c481e8945b12b41498994944f366c6e085dd1b0d1ff63fe8a37144e02245164ad79b1e364c6c38d8d15ae3622684ce151c1638247078ad71c2133767e18163206133462af858b21c9332627e89b10222163c0f44cc39d863b341fe8d949823199c60886da99774cd435d860108b2191432b951f058632ec2af8cc303d21634a4a86a699871aec322867b0cad32ee1618c8127da0d141898643038532b612484490c6d32ae57684e922aa0462654c51327d1329ea129282900b55a410c88050ee92a668a582e1153132961d683fb2541328605c9480993f12cc14987e6993b0274a0a809e80e30df40e2807100192dde1a693589633383c58c8e1896e7385c2438ed28db7199c36d4b6f96de2dcc1838b7696df0c3c1858b6e972f16bc2db92b88f5b112c3d64b1d872e02146f64799855e0c2406d879902d52c662548e12962b0ff4aad4ad390060c240728ad3055e44f2401c0e5100515662ac8b150aa6155458c4b158ab22c542ad8b968ab315442ab855916392f160158bc499370bb43534c9986f20dec04a842e992f024c9c24c958dda445a328c31f0ca12f9e19c8be69927036c06e897899232c0c7064c8f853a27344e08973131222a44e180df01e2199c70c4c8d8dda439a52dc21504363622474ca5b005e00b44744c8ba8d63fba36dc3370db5304660884b680d31bb42bf8667222d00ee01d80688ca30b0c328827c95370cf436b416d953605b2555c4ed155532262c98c80990b11640f44c838b16163c05146c78d8e4f0432f4c818c8a393a63fc5d72859168e12385a281c30b7c28b83cd0f9a1f443a49071027e09b4070870a98fb01e4a04807a98f7172432d4c7988a2117c04e4c7588220f4a448c3a311220e82639d2af07e25102638c53525fd31be41b9195062e0602636c4f703d12a262128a8898d715940f44c698b9a038c1d193f5264207a260dc4551835319e254846898cb11a4630c49b16712fe66308bf9286e5692630c01b17f1316e25d81e898b30e3c1c88b8498af16242a04c55999232e466185dd197531468b580cf189b116c3014c2787fa309a625d18d230e465a623c64906fa4252620c5150a2e3f8a61ec5bf21d530ee2c792a4811b029c04686fc9873060c24d811095ff11fc3cfc47b223e4fd42c5855d274207a2172c2ff04ce2bfc3cf82e4986b0914183835c986716fc2db83ee98630d041b84bf380862fca3a8c0db06122bdc3a8816a985b162c22781e8985713e4341437784a60dbc1b18376985345b40ab4c27871e0e2437f4c2586be0da41174c23a376470c9414c21830a12ac8704c1f82b6055418b937e983b10148814c1b812e42da60bc25303ba0d841174c1588020f6c1e44c13856e0a641af827c9823) (ReplayFast.packedGroup 6 0x6d40e282c1058a25ec492830b0d6e210c427875923ba064c11f8245010225743c1894095ef071457b8f3e975b2bc44d888b09633071479f82e3053a265457bc28b05263f6a55dcf3f051a3aaa250c1c5026204d4179831711b10b8e14e89951cfa0b9c744420b838630944ae41ff89023542029c20b00a60b8c0ff829d15422652173c28d1cf107fe0ff84a105c6283419e805315761744004868501d62764088810b12ba0aec65d86a7135a0b6c0f0819112821d7c2fc885b1406183436c41ff89420b8c506833d0416014c55d85d1001207143428f3f051a265414e80eb02160aec65d82990d5a26b41af81ff12f60bfc17381310266503446c41ff857607fc14c4ac392da19844b442e78322483c1734a9b937219844da479d8f3a477a510c4a9095a3a82171c05304161284171829d0f420f3454d8ac30cce288435d829d0f420f345618667163209c4510814301c6174434286a50cba268427a812b26be379c45188cd0ff644e457b4b198cce1e841e68143292a25ba561c29d13462a86146828f1cf12a6e10582e3053a1e841e680530ba21a9c3288a9b134626e413389849537082c171829d0f420f342e886ad02ae1a9c32884a10012199c510864f08f626c4520c29d132225bc6f388a301be2c62510c143053a17440048b630d06379c27a847b16e62642171c5d10012044408582bb19761a9c35d82e2870726e44b681e112950b8e10580090216044415d85d119761ab43928a411f0e12a47ba40538416014c17184a91eca082c02982e307062884520c5d10012042c3038dd49443082c02982e3070600240858111057632ec2e8939a870712cc73e42e380a6082c25085d10b9a0b8c14e838307461e841e6814302ae393c61547a18cc219944d143cd9442199c4cf4383853a3abc1508de7134619844d8899e85c7014c10585d100122764088810b057632ec35386ad0a021c94171896d0cc23c844b442e39f4a07147e980e30b9a085410990011bbe18b4215841707e2108c0f48fff02420f3472392271a2d014e10584a10ba200240e285cd00a60b8c4ec81110216257415d8cbb0d4e1ab44d687251fa63e940f0821512822b1c80042e3941a038c2e881c50b9a0a744ca86630542281c1d1911f02ae050c27c85e50c5e1a945d586a314062ce4212865113da08cc869897b12ba22c430680ed01be3852150ceaf05263e920abc5cd074613e452040538942283419e820b1576038c2e88009038a1734342805326de0e0c0ab80eb13b20444085895d057632ec14c86a70d5a26b41af83630a0214b40f482a1128217e4103862714064abc306841115423e9a150c1c5060207841718fd50f42424c3af8e0482af283414e89950cc6281c0a1815705410e0e1c185d100122a6c0854053941a082c25085d10012014c1c1810b0c0e2a6e27b84fd0d1627b432d8a9e87070a744ca8663140e13f4458815781da39f2029c20b00a6055c4ec829d132a0e0c53fd2811b810e0e34284a1141a07140298157046618240c4885b0ebe276419e8abb0ba20e0c758819120ba04c42808ac30d590e0e0ab89d9053a26540299047094203b4150c12b1161055e0298a0d0416128455d868512ba055c19e81c51ba2370410a818910b61d7c0ca80eb05260a820abc4a100a625741ca808913be453411c405380a6055c8d280a282af1284506833d0dda082c55d81b50ba2071434289d9053a26543318a0702861a0c35d8d5119021a9c5058dc70ca6169c4bd88d9054a0c240ab8843109e21448ee86d9047618241184053941a128407185d1038a0e0c0f48a7f13be10ac2c586a50d5a0c64029895d1ece3d0410a8f5080a702040e280970682220417987f1046204c44a0825718ba014c501875d0e222d3a53fc20b141a0fc4051809d13b2095414e89950cc6281c0a186830ba207142e686bb285a371c118438398f2270c53f83f1013a116c1c14a7f98f2270c4ef844f07070e0c4e8420b84163daa42ac4610c4912de07193228417128400484b704162eb456582cd0012174423d8abb038a1a1414e8f31134626444ca8de71536216c3af885518ba29fc255846713321c947ef928b1f651c962e6872494ff07147f8928b1f85215655d8685053a268c54d8855108a26544c880090ba211ec7c482cd0d0a119c13789990f261a7c3a589a10ff604fa42ec1a71d9909ce0e280f3051626b416d8f3e8417002425b84a104160a0c08882731e5e26b2139c2671d1203b407988b112f626c4345420b9562128455d871514fe3d3438387690ef61e4c135826f05fe0cbc6318e3304e6082c0f081cc8e4b0e8c27d8a40841706d4a2a81e304164864afc4715803638ca25bc4a1157617440048685175a3f6435384b70222268c4ca8a9b10b62174428875f1562261c0e287151bce49f44b782ff067a1bb40da82db18ba020493d82a3058a411c8ee820d1e2d1c5616b8eaa896f17447ec86ad0a021a9c5d6848109420024342829d01d6276408582bb09ee0a645d58329096e3d3455882db1372254410a82131add12de55d871503222834510875b09b643d43f68725096d3f660048acb059a2eb42508abb038a1a1414e89a31536216c3af8f311fb231747a6928b1eb93f665d6829d094226546f3927d12de2ac47a684a1030a0a744d1833d157606d4342905321ae0824105829d04de)))) (q (q (ReplayFast.packedGroup 6 0x153c2a588d28963136c26c89c8894711442f642a180a6002442185cd02c24fd421c820b00a61744004829d0a361194942923d08f61a5c35084b5161212cc25884a30fda23041508f1511e2261c09988cc91831a1414789a10dde2ee446647eda81a0d9c93d44b5896a2dac73c4525889e114c2ff44b5853a07144788987096a26349c48455129e21cc04d80831b1512d6478832f038a12d46c5808915b912d64788581010231e40ca89890eb613641cb87ed0969146e14e85cd02c24fd41058053038a158452088f10a4a146c2548a21118226345a8809d0146116c23080bd17a12d460e28d8d04262b76042894f10e60d3c55ac255045d230614e938908aa253c04d82131b19146e2b0829d038a3a9475f851b13120e5c4c6938908aa253c04d82131b21146e4788c7908be114428d8d908a4b17340b093f515ba082a28dc873010a26320b0c20b00a6174400485cd156a04440b0851b0746149430385610dc2230456eca2d09663dc2460c5d10012181c2b08a4109ee13f474189910ba212a423389990d2e195c76046e18b9a0e8c7448f770ba2002430390ec8dbb1a2c32d456195ba2d447d984ab1f8514962e6851b0746002455a81110416014c07185d103d20a6c2c686e10dba11fc46085030146158456e852516a312b42598fae8a4b149466e456181c6014c14d81e90dc21b7428180a30b1a230400485d108fe173428d83a3156a0444105856110ba069c66e84ab2041158600485d100a6038c0f4858d08fe0a6c2e6851b07462ad4088820b148223c42b0898c94830a341498b528ac3038c029829b03d21b8436e85030146163446080090ba211fc2e6851b07462ad4088820b1bc20a344c4894f14820e5c0448a2d1bd1146e0b08009156a0444105805301c6173427d8b1917f607a414d858d0dc21b74460850301461584478898d129e022428d8a410e1e28b42598de88e1f069c6f9456185f603cc47f8de105160a3ca9e852589563eca17dcadd031f2d6c744416180a6038c2e6816107460edc5fd4161956a082c584800902220584af38161031e17342b085ed00a62ad41058b090012044438782fb15ba1494748470f831e17342b085ed00a62ad41058b090012044475c8eaf16a61496292936f0c364a4217dc28d0e1e3b0c29293890c3625a410a8eda82c3082c55a8b09001204442e88161247a11ec17d848b1d0d058655a88a3031e267c15a820b09ba23c42c08561131217342f985ed04c2014c584800902222b7452085af16a226349c4861b129e1bac21a833906c202040ee8195004205843ad4b51872e39fa520c0e303d20a6c5a84561831e014c55a820b1612002408880e30d0a2c642b086970d4216340f484d509e62904451899f132226844c382b5060a154e2a981869483174432b8add14273adc1468ede8ac3082c55a8b0900a600240888b1915ba063c0718a41118213cc60c8c630ac2119caf38a12983330644cc4a4195ba038c2e68e8916a60a34478899918560a6c9c485972522186c21784f3077e17bc04d8a41057e097c0ee4c639daa0a347594c2b95ba038c5a881e909e630664c884671d052d464c688f1038a1b8436e8503129e028c0448a5b1b25140e0e28502831f014c55a820b1612002408886cd01c617440e285cd0ce22eb45fd81e9053615cc2c686e10dba11fc4608add10ba2d4c14688f10cd626344cc8827114642843ca818f131217944ce8b51129e140e118823304aa02720c7c1b5051a10f426c839718323afc7508ebd241a493c28192d9031d2eb633d8e869633002491e852905f52c266f38af111252ad60048ab505762aee085829c956f23ac077889c956b2ad4029484f89f6563a2b5c56b0be5082e02980090416210e0888ab702151ade2e685f308ba4c6a126c6b7049a370235bc21304323e9a171c1c505c63cfa250c1c501020864119895c85c72c6c6e8424d842a378a105c24d041626b4004829d132a0b8c50384a10d6e099c4bd870f05b6153441881528e1f071455d46b785c6281c73e84a1853a2eb2171c29d132a093410589ad120a014c00486b709421a5c4ff815b05c604e4a7944a18ce20a744ca89ad0ba21c3c4bd865904ce1282387c905053a265407688b10ce226b42e8800924fa20c432b815311b204cca798f188d6f093410589ad120a014c004870f0d2e210c35b883102a62c2446c46b78ce2174435b4843853a26544d689050012099c4bd883102a62364099854c8e1f0a744ca89ad120a00244ff815b05c604e42a6ce69051a39d2126c905041626b419781b500a617341b0836f0546050c503854d1162210c4bd82bf124a09343878301060a250450585f90bdd09360e2823f049a25745b68a028e1f13a4378870e90870a74138854d1162050c10589ad00a617444ca8af104ce0b8c34b86b78cb23ada2a6c143041626b402985d105760b044ca897b04ce0b8c34b86591d6e12867d4829320350b8e4d68905001227fc0ad81391e3639b41498efa841b49ec4f6420b9632241402983450d4227fc250857b0d32282c2a68685041a281c0a18297132a0cd4a4a897b06160a94105420d96320b8c4828053068a1a844ff84a10af61a64505854d0d0a0a744ca8af1066a0aac4588c2b04160bf4185827b12f5082e37781b5038a1adc421884f0eb247740c9823b010208341054c2b8dde) (q (ReplayFast.packedGroup 6 0x2b8c52a4eb39c9e25bc4c880df1cc51b26004810d132a27b44bd86c914a9394e00482b9021a050c15f928506c20a8402980e30b361bac52c81e923b23acc2798d511426385c4ca89ed12f6037c52a4e17902625bc4c880df1ca6385c2598e629d7b108ca2c4a138012043445888b911461584332902b207212ac5094eb380a6166c1b085cd028641243754075933e26644c586f100ea2632752c5cd223e204a727c0f11d11391e37880749c0b13cc2f64df38b9a17ca6f4c09524ad379e2e8858f0b361ab20c3c1430546235c4fc89f70ab6061a571c6c915c622ba6efc19b053937562e681430be5374627985f29b8325ec4b78d91948215826c6cf871d0e28b47a54d878b9a18a41e68b811f1d345e1b383610ba2071435386a502a20bca150c6410541128e2e886a70686128a469c97f1461128e2e881c50d4e1a940a88e0f1956027c1b482308543014c15084a3028616fc4698d170c0235be35d86829a2f17440e285fd0d4e1a941a181511ff924ee2e8837104b21a9c19181c291a7128c0a185bf296e1a0a435c8d310d624ea655c1c5251130ae57c85f092ff17440a381450d591e860e28c2a89470a842e687a1094618923d0c2a100a625fc0fd83cd1f1e32ac3d08b80995711444164c2b813208ca3d0c86526350f363d083cd140d25fe2e68a1b0542014c004800526362ffc0868c0b0b6217342f684510c4a21944bf81b106c20d8c0ee47a18f422834331899497ff0d24ad54865838a0d344324bb9856a32aa4bfc5cd0946027a493c92b10d2225c48f892709d225fa5a1caf90c052a1600486970d320562269c02909a52316462893301b62262435c8d310d6231250dc45f0bd9234e46980551435234e431805911a529ae439826710e925fe0dd8074925308e44f2899d136625fc1338de0922f24a448c891b122e1bcc35947f98ba2051c3fc4a1b90f221ae535805b10d5237612c8a5c911729ac97a47d590d600ac44c463584be2a1228dc1430b9a0da447e44db83ba1ada175c1c504ae08c2150c0530b62544431f805306a216c4a8882a102860dbc2e681c505d6020450d42eb8542050c1758a190c6a0d9c1b785b100a6544430481c509b6251c10380510a89136e150814305d6286431a80530b62544430483df2b22275a1efc0590a890bae02983510b62544444585bf001223741ec8b43082e118c1ef82eb24790f7e150863507be206c39688dd168602045dc85b100a654445a9841707b206ec0a18e190a3618242df843909b62ffc0288b4f13ca1f542be897497ff0f640e28bd097730d9c1b781c514062d3c0288059040e250226dc0e309b6138424989ec9687014c1a885b12a220a840a1836f0b9a071450dc22f094618a246ec3df103618d40dd82a10286386428d85bf0872038c2e8800911ba274426d85ff0d2e11fc4e985750ffe152424989ce91bb050cac847f9828a1aaa1efc63500a616c4a88860907be4ec450143df8c6a014c2d895110542136c1ef86092762050cac889d487bf18d415081431c32014c2d895110a360d9c1b7860907be0f649d887d5955228421efc3d9037610e42e880090a0215d42a5847f0ff21f54ad0854b0b7e10e407181c527622514103805107be0f1424789e513ea11441bf89c68c6b0a8402983510b625444445836706de18242df8439038a2204443863510d6081c36985ff10f21a5c44285750a96237440d863091bb050c4448e1908722d0c42f87d7858a1ada31ac8870c1210e42e681f10492180c31a844f08ae2044314887b10ee1f5c82380810291222e2308bb88a3716c402995110c76146a409c0f105f51eb697686788a370a8428d80090ba21a5c23f8053028616c4a8885bf22b60afca82451b8542050c2e88659057e1ada150c5b100a65444304835100121a1414c863f1772306415093910366020420b8b510386146c35f8c2b0b9a10e422b85f103ba00843d690f10c011eb640987ad110e218c445887b10ee1bcc0db855b0ff615f426c92c28f5b2f0446e8a1b13ca271c2ad87fb0dde1eb2150c5b100a654441a8863f177217340e28bff089e115cac886290be2094c117819705412ffe2d880532a2230641a8863f17fe345c0e186bf0bfd345e12882590fee11445b24c2b9d96118a5ffc5b100a62ffca884c198c7e16fc2e6868320f6456c28d845104a618a25ffc63f0c052ee62e684551772024c31442e586560b925dcc1c50b9a115455a862896b70a24a0c497592ea152c9054b53882e173404f84610c512d4620b82250186027a574d0050956404a409ca031102282c9d888d9102621143fd451b8c7e17348ad85ed077a0772150c0050b9a17c40ee89b10091082e46788cb119a2ba4133900480a7082c150851b00a60a7458ece8913622c22510c94f01e623aa47bc1c504a607745ff822e90cb094c11847ed838a36246c382151b2512c625888eb010e2192258c089010a21b21d8ce9307fa361a0b0c461000a459a029c0530fda146c15085cd02c24fd42df820b053a2c2435b82c521a600840228041076203cc4c48873105a114c58e898c876312c42e688f1121a23dc15585ed0872114c47f83970761014e2e681610b6228840294add923203cc4724a2198f2210c1a786eb0c3a17b2460c1c51d563a6c1098d949087026c22a80a28fdb146c1508e888a37014c0048842896b) (ReplayFast.packedGroup 6 0xc0419685750a9211345834af7914608d457b82fa9bab22c44518d719ae215825b6c1bb16d92b96029897f17c21fe40a281b70542038c0b181e91426065c6ea84ff0ca22b926eac3510b9a13d46bcc6eb1a9b186c2f64ae580a60d4415080e302c607a427f818100a22b945d6c61b0dd52b96029835109420a5c04a8081038608ec15080e302c607a4375860915ca2b249608a2316db06e442f4ac9940622dc0788bac94471bcc31992c1228a21c4359887494271284029800914b20c9ea9c810c836f058c2508053036e067456483270386288c375432795920a84071816303d2284c02981b7033a1284a2c836917c22a14193800509f213f40e285c3186617fc2f3804d01a22db404f43278542038c0b181e9142613d40298be115922a1417683271aa209fa5f0c3250ff12b2602981b7033a51644bf92fb0d86001415080e302c607a425081c3159248ec61986430c052b2612d8251013d284e0298a1315921aec97d4ac99592284c2e88053036e067425082a101c6058c0f486eb1446070c35f86590cae13cc98a4ac99426174402981b7033a12840b18ac90dd6288c0e1832306361962564c5cd00a606dc0ce84a1127635dc2f74a138b9a014c0db819d0942065c14b911f250a0a84071816303d213543428a13079a35345f08d770c4a1fc45c0902915923b6a6bbc5d10bf2097417786a697c30f345038995141a277c15583370b062f826a6ca1300a606dc0ce84a11aee35e46a686029af306dc0028053142625fc250819d1aee48eca2c82a101c6058c61981e89aef174417781c30d861a9a6bac99f131a268c466893513161bc42c1843b1601284e13f8a129ae3290469acd49051635c2574c28b15d134ce0e28a07133e25a44da89470ac207845208af71d55284e69981630b9a0a8407181e91426337627d85ec942706dc0298163033a17342508197052e1bac66e87f9223e4a1415080e303d23814364c6c9142534ce02981b7033a058c3759157261d1b2670b86c8944717345114cdd8b9a2a1419281c31447089451141b78542038c0b181e900a606dc52c8cdd01fa27c266ec053036e29641a884a10012325614c810c9927071410d82191e7d2f760e2823317ba22b44ab80df1f1a391410c8d8097bb3dd45d1cf8d11d310141fd8db48cab15245d145b395c6324c45041b78b66014c4bf92850542038c0b181e909421744a9c89f103622e74194835f06c60d3435381b711d22f7432a827c97bb0a84071816303d213d494295a3092923a607181e913e2174413d88e909f22cee32d8eb291d300142e6862d01c607a427f8f8f191e2e042fc85e7176617dc92b804d139e01fc4358ab1196e085447441b789aa13ec27b86e1138627b446c8a0d13be25740db8555087a160c3088c9493e317340048845821a4c8427e958e8b67014c4bf92850542038c0b181e9094217442d981510d4e54e407181e90ea2173488f8009021a0f340d8865109ea0d8c1a68dc10c5a2b8c4228b811c7238545168e58908b038c0f484f515c6001427c8009021a17e42f38bb30bee495c71689cf00fe21ac5168d348ea313f40fd83cc8b6700240ac8c091976043427e83cc82c7128402985d1038a16bc2cc858f0b36379c86086a506860c6417981450b66067c0cd829702c635bc1e64163838a17340b1862504662e045374163800a098c2fc807702c617dc43541639ad2058c6bb44a18542014c0718005038a17341b0836f02861d4415d82c1108a4a144f884fb03d216642cd819f0336447ca2c8d1712fe0f341178e8919ba4d5c5378b810bf217dcad18b3b23c631444358d751a6635b425584a0967700140218077163321ac6bc4a6f9f92058c81949f18ea20b146ea48458ea20d9c1b082a100a6038c6558de703d2048c0d64781881221a459d88968ea3050c3a8805306c200241b38cab1bce06cc15c85cd0be6050c3a8805306c200241b38cab1bce06cc15b95a3057206bc15080e303d20dbc2e881c50b9a2c643c08d170d5a14f44228cd10bee18941188b811f19211600284f307a602540238a9f108a33da3c0c75106ce014c1b080091956379c0d9814305721e024e7c1c51e7e57b44d5893f03c225623fac9811142260c4bc8a9711951d46150805301c63b043a886bb1aa2345c279859b03d11d4613f87508f031fa437547518ea2533c1508e531d82038c02981430596377c0f487f5000a13cc26a928502621a143c0897f028e1fe4491807b0c0629bc54f88af13ee273c4ee89f10372391a491c5f7263521164578923005221f23c0c7510542394c76080e300a6050c1658ddf03d21fd400280770f020dbc1df8c508ea30a847298ec101c6014c0a182cb1bbe07a43fa84f3250a0d9c1b78181108a1d441f7829d032e45d4569c86b1ac11d4694281310a7213cc5718a9f13da22bc46b89f10a9e15bc07587508feb050c72982cb0fea0a72422ca9f12f11fd60a18e532636014c0cb80eb038a0d9c1b7820700a23b0415080e30286394c1658ddf03d213cc26a8131000a17e42fd87f90ab2496c01088030fea27b44bd8ad311b1200e45088af111e200c45d47f582860a8c08d873f108a42ec3fa88cb17ba25e23fac75111be1fd44704ec1828637cc729d2850286014c15c82bf1ca6345c4bf83cd0d7612547594ebf8bee17b2759c009021a1b2475988a11146))) (q (q (ReplayFast.packedGroup 6 0x222442f887b10f215de274857712e92846442854514212b8e1a88595038a17340cb87830c521baa564c243049e21b2493c1430d92014a409c14300a6038c2ca84ed03d2115c22e86c9a96e481a2e9c05301c6165427681e908ae1174a5b827e8b672b8c2d988ca894313b41de81e88893014c2ca80e309da07a41d984d0854322ec0b6888e8417014c2ca85d1035629645ce8c2e836f07141a682308367014c083829c82c724845b4892680a7038c02982a10942058c0f481b309fa54e42e9820b036e058c02980e30ba200240fc810d172252745648423293d06ce02984a12a72174c0db82a101c6058c0f4800915ca09fc40984fb09e64c840d98b91293a11241af8bf10d912b9602984a1041654e42e981b70542038c0b181e90ba200245728af70d7e32ac13d865b09ee07e408684231722527a57bc5d10012195c32c84f704f60d7c0d9481380a612841059539036e0a84071816303d2204c572c9f1159317345c892e30359204e2e9820b036e058c02980e30ba2204c56486a70d564e44211853c9593173402984a12a7206dc15080e302c607a40048343293a563c0d94813836e28c42e685d30542038c0b181e9159213fcac78812959312542e9c20b036e0a84071816303d2128402985d1001200142e6847b0c0e13d4a9c810d03662e44a4e835f069a189c1e686a717e218b42fc85f700fe57844358d6284170a84071816303d2128402985d30415250645888a9115a0e5c7ba484593ee237c44489470aaa4592321c5cd2b11174e00485cd2a722112105c1b70542038c0b181e900a6174400481c5172206b4a4e86a706be0d8c1a4834d0d5a1404224820b26de2b24af08cd10ba6190c4a090131f563f6c8028eb9042a12ac4ae494180a60a84071816303d206dca4e85d117221a9c0d6835f06c60d2435684490012082c9b785011592578466886430ba605f400281c500f2081c4358d4f1a9235b48298d688c872e440718005038a1d441e684f909ea19440be8c7d040e21ac57b45d38012082c9b784490ba2014c0db8b9102c652743568501035a0d2435382a101c607a42e9894111a6190a564cb91035a0d241a681ab01c607a464e83d3176a17dc5c085d30c8625064a08f348c870f343288642928307147e490291db63fd481b82db2799190e2e98751079a370427a8ae31cb238e413c8e148ba7405c75a9011145a3e9a105c44900a606dc5c885d102c606b41a4949d0d5a0d341af86a70542038c0f484d50942174c00480050a7a10b48888529091613d413e817d079a361c7c7820b0bf217dc03f864314463dac4a08f4c944726344a78611134525065eb815f1a69190e73a8f1b29e635d2224c5d100a606dc5c88163293a1ab40d582a101c607a42e980090b9a4e84a579110836f058c02981b712fe0d443758053036e25fc1a884a108920c840e182590ff217e415080e302c607a42e6864309f217c2321c053036e25fc1a884a108920c840e182590ff217e48ad41b788920a84071816303d2128402985d1001225040db84f909e64fcc32d86432a7204347598a590799190e15080e302c607a40db84f30ba213e4250844912824fcc32d8053033a065c14b86431d66476437583cc836f25042508053001206dc0cc8c94836f11242508941000a06dc02985cd07462c1c04a804915f206740b185f1175a35da4a0c2a101c6058c0f484fb250a204c27e84fb109f1734ac744498542038c0b181e90b9a11244a084fd109d25060048053089206642508c9488930a84071816303d2173422483b707451e762e8894088931e7415080e302c607a425085d1089213ec27c84f30c86250613f827b0d7e195a321c4a100a62c1c0ce8297250a174432d86c88893288c002879d036e014c583809500ee067494282a101c6058c0f484d509420024a9c8ae509ea2c340ac82ed05de09ec11d8af710d632dc61985a31d7a1bac64786431592112431b881b22a6348472788d9128201544404d21855237045718e2d17ae04645168e3695ef001402480771baa2bdc2d18dc115c62f5c69d4b0d800a0a84071816303d206dc029879d160e025457284f5094254e4511804900ee0fc494285010a720fbc4358dd515ee2c346b385a3919a24d44c4899110e6112c06e85550056168a586cd4721263512583c1b702c60a84004842f0a723022572c05315ca1284a9c83cd14460a84071816303d213fc240879d036e0fc4942800500ee012457b8cb71d122c1c5864cb7911e226402a885e961b349c84c8d20960f004408a8e5d161a395257bcdd51a9232dc08a8d3e95cb058c02981b70b9a0d446bc4a238f3a4a144094a1389fa17342b548138542038c0b181e909ee174427e868b0cb6128402995391026363437048138ba2196c4ca88d913da25ec0728a548f3b06dc94282a101c6058c0f484a100a617442e6897f028a2f841a881c304761e7427e84fb09ee09ec1d1865b10260a5c0d88beb01021bac3048ebd0c36180c61980511b1a1b844ca89ed14061d0c5114813832e10bca6781808f3b014c4bf8a130542038c0b181e915ca13cc27c805312fe0d442508be1038608ec0a28147036e4a140988685032e025404c82970dd6476430d8d331c322db43ce8af711611e7615a8b07102625044d6895d06020cac0f0879c960f265449a8987129e26744cc88731322) (ReplayFast.packedGroup 6 0x1d2105c5cd00a602cc27684ef0bda015410580b900a602cc27880e3012a13bc27584d5093617440048d5104fe11242d984db0f0a17dc5fb90c10d4e14041668e2d1c962a7c45788d713f227dc40c82a920f9136e105800500a6165405984f101c616f40ed85d109b61a9c30283430ae1136e02a809500a602cc275820b017e024c2e6862d1aa213c4002859501c616f40ed827f017211242d981b30d86070c0d18e5f1446132e5eb8e26841701542e68053016613b400284ef105a29142f986431a2e234c061c5f90bee01fa059c05500a6165407181e908be118406180c10165080e00481c305de2f840ac405589b6014c2ca80e300aa13c40f480ff040617342f686b708a618fc1d088650996027c10544db80a6015407f89b08543271c4fa837f13a9036e97d80530b2a17445c8949d0d4d015610180530b2a038c2e8805501b60c74329814309de0a8432881e909b61a9c1a886eb27222d440e146538406001402480db0ba71734922958c8b4700142fc85f700f5036e02a820300a6165407185cd0b4625fc06d92a30ba6194c0f48aab0b2a54422e9c3510b2a13bc3758aa515f5036e06d820300a616541ac85d30ca61ace0a192068ca7173432085ec8ba7014c02a859501b60d64192820301c6193c0c080050ba6564403d45d38b9a17e42f645a380aa28c406dc0550406001402480530b2a038c2e887f901b613ac0f485a30cb2050c25b86a706a24e443758b5103ba2d92123c4eb048d168e02984eb0aef038c24c40db800a012402980e30ba219740be836906ce077406d40558406001402a807900ee17ec18dc8dd0635138e0a18c2a891f09642f840578ba2195c13f405580aa015c13f424788de123a02bc0550406001402482470b9a015c32885f280af014c2ca805700aa136c10180050092091c2e886a70d560d449c88a5d09c6195c3da92fd08a611641e944e381c613bc37581e90c3a2d4a26dc1c514ad0c6e00284da80ab015418d80050406136e02480b38b9a20b40a188fc80ab015c029859501c6174402a84eb03d2114c22c83d309224bf424c80b30cb21afc65586ad2722455c04f40b380a6165407184eb03d2116422983d325fa1744004864f0d561a941a190d10dd6187404f40559aa202cc0f885d100aa0d0c1a886a70bee2b4a02ac05700a6165407181af00aa07a4229809f0c760baa02ac05700a616540d680eb016607c402a81b30406168c27785b30552138c08c873f217607c441088448947114c250c1e909de17ca18dc0530b2a0dbc05981f104060b2c0299207000a0124186c5cd2b1902ce10185cd061a02cc12c825d0be10c3610180530b2a0b2c13f84da8597014c07186bb1aa24cd430084eb190902ce10180050092014c2ca85d1038a081c549835f06ce1b0c0ee86a70d5602cc06dd2071be502ce0298d510dd62d943da405580ae080c002804916da06cc0298595038a1a1445188a910be223c02a889901662284152830901b6081c54983670d8622940ee88bb0656225c37787fb04964a3a06dc23b04b2094412e88970f222fa445b40b3838a0c6c16a820680ab22a442f844b111e00140248b6d00aa02cc123889708120a9c06d4247857e0b540ee40b390be223c02a824703e222a4225800500922db44508cb10812225c16581dd06c20d9c0a181af195622e404088a50de202cc38886b2859707141b48253195608d445282671ad5015e002820300ae012416592fb00a60b9627781431add0b2e029859501c613bc0f4814304060d443758a8516ca18fc57c86008543014c27781430b2a09fc328827b0ca64bec1af92a30dd62a9426440db97360c3202bc1310406001402481b3038a1a1416584a300ae190c1308367057e081c26d82a1139222a44c488d110ee25cc02a80db1c4e204c69c42a18366080c34281310596128c02b80050092190c15f81c504c20d9c10384db054222e444488df094226041238bc6854306cc101800500921a1409882cb0946015c32182a3057e07141308367040e136c2e98b6d0de213942bb886310be32dc450824705ca22940a888b517c622f454282a090c700ac431887101b620867138e2310270a2c1468bb88ba7228c43988cd12de036c410457799d233b427286f116da155c42f888f08960c322abc28b051a524226dc005009224e446287d5199d015e002804916da24ac48c891d112e21a446186f1056a00ac225830d00ae244a186c30d048e015405b8cb316b632d202bc5f90bf624b448f855706221fec02b94208947080c2e693c88943222446f805700aa275c2fd8946859720b4101c0530b2a038c00484ed03d2117422b881304060b2c25184a102b2180c54686b689430b2c10180530b2a038c27681e908ba204c14f84570ba207142508cab0d5a4e445e8809e8943165407184ed03d20da41b384a109b5128e101844981c605ec5f081808597014c071859509da07a422b845d1552014c2ca80e309da07a422b845d0c06038c029829f0b9a165427681e908ba1894251820310260714191820704b21ada101c05301c6165427681e908ae117400280790bfe234c00280530b2a038c27681e908ae01ec101845d0bfe01e41908051102638642e9844901fe2db421c829f03660d4434b81c305962b8c0d78081013e21943048a1115ca151450c88b713ca15dc4ea4ae596da)) (q (ReplayFast.packedGroup 6 0x16cc717416f8166059c0c380b9018e01bc035805301c617342fc865303d213ac27784f100ae16cc2f981db0d920ac42e1816f1c2610cc25d84bf0add05be02980b302ce061c06380e30ca607a427884eb09de01ac02b87f50b66135405c802100de01440f880550ba200240e285cd07420f4c0b782cd179a0d1408486a50a0234243a081750e9f378412689568e83267c46d899111462a5c4d0416f80ae16cc2ac8b7502dd0ac60598167030e173402980c701c617e43298aab03d105be0b788a911a21d044e0416f950205bc3a787530eb243d4158890112b227744d580890b0a04cc5d842b186fe0ac2364c1c50466187c18441878b9a061c3648af90daa0d840a1904905d51b260598167030e306c18480bd00a6038c2e685f10be617e4277865303d10c260e286c90465061e0b387c50166059c035806f00a2015402980e30b9a1a1442180a30b2207a427785f309e213ac27784d515f2441c36a85b30bf215643fa8187139229dc4e541878ab22a04184816f030e1d4c1bf90f505630ac44eb47f992aa254c1bf89588f8b17348b584488dab17343fd8af882cf02cc02980050b9a059c2d784ef09e213b402486d50be617b457c85f90bf60d8403c86eb09c51cfe0e28cc1042a32fa388c4ef1be51b5602982e502cd1b262e881c50b9a1e0c6e386df0bf21892172c5cd1555059e05981f100aa014c24d80e30ba207142e681670bf20b942b886c904121e0c1a7931306820fc414f85910d5a2a942f885010f8a073c0e286d5137a3cfc5278f448dab07147b78a4f1ea51b2602980e30b9a18a4313829f053641ec22794b685c736bc10a8dac849b093417142e580a6059c2fc85cd01c61b2414f82e50bd91b2602a81c5013a08cc16181670bf21b245c08db88d93059c2fc805301c6164c0f486c90bfa118a364c0e300a6059c2c981e90bf20ef422b86c906c21baa364c05315f21b2498d45a790e226fc5358de08ae302742158e1c8313062436a890d0cc623c20b3c0e30ca607a4320865302ce02ca271c5d10d4a169c35341678da617fa059c05501c617440e285cd016617ec2fe86530ae2138c0b381e90a4a02743148dc70f05138e0b384e284bb014c276825c8ca7014c2e88589164915c60b380b30bfa09742b885cd0bf617c22b8c1c5016617f42e88a8d04b2382c353820706be1baa271c0b30bfa038c2e8825b08b62a4c70581e88893138c416425d80a6038c2e88457071a2c940f44167816617ec0b38052816702cc2fc825d10922a4c1af85d10d4e382c68a40b3838a015402985cd0bfe2f44224809b016616442c9862909632e046dc82c3896223fc43d808312ad080e004810901363a146dc84b10ffa23fc076898c8167014c07180b303d2059e27784ed105902ce0e294b70bfe0c8c10380b300a5030e479887501062542059c25906de481c35b40759926255a02ac05301c600142ca8055016601d465180cb08b6030c06dc4490bfd030e02a800501c6014c2ca80b300ea032c22d8ca30c0501d602a80530b2a038c03a81e908b6117c2308927105901d602880c300ea02cc029859501c600142e685bf09aa13ac27784f109da036c0988537028e080c075819902ce01fc92d80210b7a07d42d982c3150a15640b48117115505a639f9153217620cc0b488cb0562237a161c1db1275059e2e68053018601d406d85370406014402a806f02cd080e2ca95ea82cf01d406d814700a613c42758d5104fe16cc29b813109de1354059805501d6080c8b585f70042200c08b873f2176059a101c0550166036c0cc81b300a613b4061945900ea051c2e683a109e2165431486012a220b0a06dc05309da13bc06180b300ea383c2ca80e30ba217349a59391097a1a9c29e8ebf07a5030e05980751c1e0154029859501c6174400285cd08aa07a406580c32696325c0d79391097a12fc1af86a702fa334421a8ac700fd030e00280e300a6165402a80b308aa032c0f480750b9a14e40a38433187a12fc5f580db16ee030c31340758406001407180530b2a0154059807508aa032c0f4865312fe01b45f583d5097e30f2101c00501c6014c2ca8055016601d422a80cb03d2194c0048c09097e4bfc21740cb83d213c4065407580aa02cc329807525f60d440d98053001216543fc8c0901fe174435580e3000a1734375862922d6098c2de81db05dd059e02b85b30ba2195c54f8b6f02ce235a03ac0b300ea01541a8805322ee194c2ca80e3000a15c48b582630b7a076c101457180ea02cc02a83510366014c2ca85cd0ae101d632980530b2a038c2e886ad00ea1c440f44813828620b2388c05508c2117c2e6871105de1fee0a185ec8e23118422f85cd04be17c203ac0550166174435683430366014c8bb859501c600142df807501970334065825f0b7906ce0e28ab480eb194c4bf80050166014c2e886ad068645dc27585950b7e2e7425f84ef09aa430409881b301c61734342862d0586496c03f80750b7a17e40fa8b810b663924730828d1c710b0e2e6862d00a613ac24d83d90bee0b0c5c0827f0b6635fc72b905b1ca1194e05980530b2a17440d7939106861ab22b8c6292a210c361458b7312f2099c4d5430b8fea0c34185830911c10c3654f818684170d9c18640b380a61654059820b0b9a2aaca8844db838a3892224c1c50646049a03ac8a30372) (ReplayFast.packedGroup 6 0x14059827d00f611540f484f115de13bc25b85d302660014059827d00b601ec18e805500a61644071845503d213c427784eb00fe05f495186eb060f15bc54f893f12b224044c888af13ee27ec183823d066a198c378818a8adf002408488ef12de25e445080ed16e512de02d80e300a604cc14f8591000a02cc13e807b08aa07a42788aef09de17341b0958c863b071404b8232861321ac69e405b8612038c0298133053e09f42c880b300aa002418e81e909d613c4084827f0b6634f425b8a750ade0dfc02d89388adf29544c544b795022342251c5cd0946038c14f8a5c86cb071412981dd06c208c2184c27d01660c2218ec4530c050c2e7ac82131e910c268f0860485c7012c2de845516590a9614f8df284fb04cc07180550012113c13e82a502f60fbc1e78c1e854b09f402981330b22038c22781e909e213bc14f80050b9a01b4024958d00aa07141b0836f27aa0a9213ec00900aa014c099859101c6113c0f484f109de13ac26a800501661a1413f827d02a64a8c0aa869f079e10cc1f7923b06160bba13ec05301c604cc14f8591089e07a4004805509e2042438880050b9a09f41f785e305c6012406594af099d0b8e22780e300a60a7c1f783cf0b2207a427785d1038a190c416836106ce17dc17986aa84fb014c2c880e3089e07a427784eb053e02cc2e88009000a07142e6807704fa0d841b382f30bda17dc1f486ab085a0d9466842a580a616441f4937a84fb113c2e68643017217b49bd8a510bee2eea099c0b300aa014c07185d1001207142e681330466140c04e835f06c20d041a78dc704fa05bc356825d049207a43da84ef04b614dc0be8ebf01c607a427885b30012042412e8e2717ae26244c8837f131509262308c4c848b0784473418992e225dc47789330b0a0c040f093d88267015405181331b75059e0e282e31b7104ce099945900aa028c059805301c61734161818702ce09343a788eb12ae0e8419a825d0b2605bc122831d04924d14177817504c60a94768818884930154051824d00a6038c161825d0b2625b40b788eb066a255c1b782a3028645d40c4896900a21004331939682cf01540c3816704ce0c220b3c055030e0b0c09980a30166059c475895712a20cd425b8245063a062415182a5268a05d2122c0b3126208ec122824905de24544b281db22d512de02a895712a20b0ca2c805301c617342028401096e194c12e83a11edd12de02a82c301461a645c0916b14da3dd218ec931060e0c2613f8174831301544758585036a014c3428c8d1c1a25b20b3c055030e04cc0598c930666059c18488e7047a062418e88e4831302cc02a88e70586014c342825f05de0a8c0a182c5057e243444981750de206e418391df10a2062470689108613324c02a8187058604cc05185cd01120c2425b82ef02864c6c0ed8a1b019d12de64982c304be248418ec1c71e910c2602a80090b9a45ac13182ef0286076c2f989210086071c08488ad01da3a5a0b3c31d11e504ce02a80a300a6038c2e6816702de0c2409982c3030e11848b58ca304ba07a495783a109d613bc3a785f303b61e740ba826711e6254418ec089135104ce02a80a31b62059c02a80a301c607146ff831d096e23ac4a78267129a15bc6ce81332232231a2b7c2db1b3112de25b82db042a366a25bc1c51bb10c760e289511b5a08546ec430982ce015405180b3061212dc2b78697063a37fc0e285770c1e24f44ab898d03c2099c79f8977038e0afc490469780aa028c0598de3049a367c2bb88eb0272258434b8600863b059c18484b700aa028c05981c51b7215dc307893d12ae23fc4c681e104ce36744bb813304fa0c7446a460f9c320714307890b143225144ce8965036a161419a82ab060208f40f0835d1e7e1d7c14581948c1f183c4a7826704fe25322bbc9b312a2183c4d4456f838a2e046d38de31bae3724a1a8e00896f1acc029430980a61acc2e680e300a6059c0b78055058617b412ec4ed08be07a20b7c0530ba21624980416780aa02cc0b386030146001425b807f19460b0c4358d3082cf059c029816f0b26194c2fb8b8082df059c0b780550146014c0718009038a173412e81e909d613c4276810907421d3c1848a230aee0bcc1b0934502fa15ba2bbc313062e15be2d98bd686133834029425d88b253dc5c0416f80aa014c00485cd0bc60f4c860852d0d42096c5c08459146d059e02a8053001217340b781670bc64304296825b07c228da12dc4f1021257aa0b3c16f07b2059c02a80530936028c2e683a11bfe3dcc82d8f7c82eb25344bb808911dd05be02a80a30166001430184b700fe328c0b74167816601540b3836906320c5c12e817482cf014c166805501660714179836106c64d1427680a30936038c004817d02ea0f6422b838d093207a445f894304b60b0c0678043021216cc0b3425b9b4e37c48678df682eb028c002807f22ea05be161886b1a5d059e72481c51c72390c70a912b1afd02ce02a805301c6174400481c50b9a02cc0b3825b00de01ac0b7829f09da117c0f485890b26194c35681550bf20c8c17994b70c4a0d841a090dd01462e0406780430aee05d2158c28d051e3a5a0c3c8f1131a02244a7416f8166059c0c380b9018e01ac02980e30b9a05bc2f885ed008213bc0f485910b26194c18486251702194435d849902eb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x232c6b1815f29d2000409d82090e36060c0f5809b03e2029402e48cb81ce3e2406a8e891e9a175c7c78f6b20a644b47ae40f781ce03dc7c28f470fce4a4c462c28d1eae51b4a9894b51ab91f9e0738f6481ef03dc7b08f671e82039ca5082931c4e006c25987e71aae5654a98882723261da43378611243d1f9e1e180512b8e0fc48c940f781aa03dc7428e7925260a3473d946d2a6252d46a140f7851e232c07b80190036517469b9293296a389207bc28f0b921f9c7a184b32a6e36b407b8793104a09bca0f866f059a234c7a740f789661f0439c95310f4e4cb407b8d53074e231467447e7851e000c94988d509661f9c4688daf295a1a543e087392a6246ec3d3932d159a34b41f883a7197a044c1e9806f009123567a994ad2a62387a468c28f0b9212cca2188d10f262094846866f059a53bc469c6cd2bf9234625987c10e7254c43d3932d159a35541d388c519d5232e14780d51ee638bcaf78f49003654dca6f8db91eb252b43e0873923fe1e9c9968acd1abe0e9c67a88c582262bba23ac0e70bb20024462800b0baa11dc23a90c127de0f541d18419076e0f940f448c5878e3d92461c28b051e3d3245dd357035509a69a581ab0b32447a09dc28b0e0e1c0438194e90f261d1c39b820901ea07bc1668269027522de00b870291530d0c04d4899a23e533464e48978a3a07a2449c0530bb60de4886488f8b3207e2444c60b217d040e08193b084a3094412a93f68f1703dc85881cc874b0e9435b465586761e2a1d2c5b107490c161828b3489af135c32a476f81aa1dba13bc2a904ed1d3e11c874e8a9b21242a648638afe304242ac2ad18690236008808c837b034c0de41c18b620702424c0eb29e51e5e26e879684fb0cf413e44df8902137a422c5d715551b265cb86c88077115c01d48218b32326240cc34917dd1ff63248bf68ff7095c53247f589ea2eaa3e2c0d314751e7619b8b608e83002c91f47118bae412237ac58b2be11bbe2148bd48d93157c61646b789e62e2a359cbf918ed1a7e32295048d2f1914a7c465381a6042a326c5d50c9a17fa31dc4ef03d1183e10494928b5308cc12a9317046d138e1a68347021112de00285cd00920c7430f85ec86170afc13d430985520ad44cf42cba08e09ea12ec1c504b90a962e68b3c84bb0d0458b424584f6196a059c5910b2618b202acc93038a0c2a029c05500a602cc2c48c8883131aec6e3417585b64672059c05501660b2a0b7c9331132037c49f405b836a06e44494055831205d402d805500a61734122816f061218e41c64245854a014a0c4c18902ea016c02a805301c600240e285cd0b261b7c56a86b3048a0dbc1b382c5096e04240f4825d09d605f4951860e848b014c02d85930b9a2aac0718c1903d106260ba805b00aa014c2e880090b9a16a412281890b261a842718ad509d613bc276810908fa183e6a695ea831305d4029805500b616a40c482e50613038c2e681e90b7a0c24105c1c5041516f620b88550ae109162d4817500b6015402980e3038a173427882c509c64de42b8818915a2189c105c3411559062602985cd0b220624105824489c705d402d805500a6038c2c986df09c607a22d4c0530b5205bc152c2e500b505be0b780e3054a07a22d4c05302de038c02a805b02ea1b7c27182e503d115de23e95ea89c712dc1b78c18896f16fcad580e30012071460c82c50212097455284d087d71bbc3788a1e84bb0a7c276825d03d2134404e845d045e4e0a0bac05b00a6038c2e68175053e0fac2c9942c87d7038c029817509da07a414f845d0b9a016c02a8c790c52411c60c438d8b22164c31243098c4e114c31642a580b602cc2e6863b0c4a091e2278602848b01540298009038a1624122420b868218b20c4c653063205ba0bac0fb00b5058e229882c822f2a9425f829c80b7014c07185cd00b6292c08b82b90312058c32981e909da17ca0b1c189022e0dbc0e283610462016c15d82b906ce014c9cf8c13149602cc02a849b01c617340b1820b0be60e9c14f825d01460f4c6288a6d25ce250c710824702ea2f744ac890101122772123cdb9048e3e1c7ba8bdd23ed091e4bb86111299082e0e282310166015402980e30012001410580a318a2033492b85bd00da0e34122c90302dd082e07182a482c7045c02d82b900a6292c4918055022e0dbc0e283610462026c02d82b905760014023818906ce014c9cf8a4b01c6173434285f3053e13b416181e90b1205bc179813102c632f40b38b408313045c02d82b900a6292c35b413387d601ea08bc05300b64e7c08b83630531045e09980e30ba2016c0e1833f0d4e1ab40b783470652304c0298a4b0166015400285cd0d0a43dc08b8bf1030204c429c820b0c0601ec230825d06b217cc0ee80b9086629b40c48bdd1eea2e8c4ee4189929a05d40c4420b8b9a082a08bca4b01c61734123811704170e3475f4117800a01fc87b8a4b01c617342d9820b03d213b42f981dd004201240658081053a1354004800501d6136c1c18235022e1cf43ac827d11d6091487d427d8b0e0652105c00500fe092418441338b52016e0598053000a04cc2c8827d00b601ec03f8455041610cca6183d501c605f4518835f0dea138a105c053026616440718005016609f402d807b08aa07a427884ef053e2bbc105805b01c6014c099829f0b22) (q (ReplayFast.packedGroup 6 0x122c13f89390dea0714140800511c2291404a8c7d02f62b544d389a502fe21d44b88bc5119d23861e7805300120714140810b11bf2b5456946c7879e00242e88aad01c6014c0ab8209190614fc23d82bd000a1cd40e2828107a6027c56a86b708b626944d489ad03d20e5c2458f74879f055c1048aad057a014c07181c50b9a162429f846f0d8e0f3c47080a3013e299c22d88df0c5a239c25e81ad06be0d841aa827b1669238615e8aad0d8e0f3c0ab80e300a6162429f846f0412173412686290c5a116447386e706be0d8413d8157155a50342d98a3a8d8f014c15e8aad01c6162429f81570d8e0f4c14f88e10e212ca60b7820903c208d4592c9ab01be25c251dc1c51c8238dc1098d7c8d8f0af455680e300a6162429f846f0012055c51b81e9097a0a7425d85d10c0e0f4c14f88e10412071414085cd1c264bac5948b2d0be628ec04a835316a232840ed817b03861b1c13f8b2496a30af4556815701c6014c2c4853f11c20f4c14f85cd1652082451b81e9097a12ec7098b2d0be61744004860708de07142e981dd06ce503459ac5b31c8238dc10a8e4894770014a40804914752cb61b1826329012ca615e8aad01c6014c2c4853f02ae0f4c14f88e110592c962d98e26946f0f4c63a840f049923862c480e309de07a44708a5718ea0932470c0e30b1213bc0f482090b9a0f3c4708459013e18a41264157857a055c59283d3146e13bc50c4a3795aa014c0e28281155a055c15e8b2507a626d45949591146d2ca6556815701c6014c2c4853f038a0a0456a8951097a2f4c14e89b9130e198c7b54b2580a607141408ad5155a055c07185890a7e11bc4d586f5053e269c58bc37f1349055e02981c505022b544a88aad057a038c2e88009162e055c2c58f1f0a7e1fce3f981e882af014c0e2828115aa2c944dc8b170b9a26a40ab85e5136618943058f6682af2b5402981c5050226a44d68aad162e055c4d283971ec12c965568b1700a607141408ad512a20af407185d100121634a70853f07a611ec27a89c0962f014c0e2828115aa254455682bd01c6174400485cd162e1634a708b930c3a14fc1e9847b0d6e17b258bc053038a0a0456a89ad15363daa586ca0d072e2732583c6631f550c7600285cd0bda17cc30f8365063a0122582c5cd1d7d24e6228893895ef255c4ae839712a52b8e27e8cdc955b014c0e28281155a2b544d74aad955a0af44768ae31dd12b9602986e295c714547b24ad18a2a26ba476c5d1001223b423f49e980a6038c2c58540857b0af402980e30ba200244f48a2f0b22150456849e980a627a215ec053057a27a62a18ad0857b2b4402980e30a8216342c78589109a250c7b18053038a0a0415e8ad5135919864d489eb0d1227a215ecaad00a607141408ae315ca26a44f586890cce19844f4898d13ce0af43fa4ae59ec217341fd84b31cfa3d9c4ec862c95c7069c7d54ad580a607145538f5095a7002400290fb135a05fc0778e7c95a32ab402981c505023ba47a88a9d1ec52b362e6862d0e9d2b1e2e880090c0e12f455ac1f902152ab60298f6c8d2f32042cb8696955743348924aa9a31e45c4a0f4aa5833607a254bc4c501aa0632547c369046d2a161a286e895030b7c1364a7788a20a6a07bc41101ed29d653a821b04323e6253acdc5042a374a534c609160a086c5b34a6588c2027a52bc3d307aa103c44b4a5580a6311a528cfd71bed06360c68110949f157c2b28478901707a427784f5101528f651e8fd329523c2251eca4f147a0b848034a4f9e2a0b747924a4b88fe11e432392e6948b02540244a3d85be0b6c7f049d781ae275a51dc36103b9287e41287392b0d286e02985d9221928661f283e1146e22fa508c0530bb2473a4fcc5d90c8248224fac5bb231a027412a92c493cb12fc0f449dd95d613142e4911e92ef17649fa89770745275e29a88a693971b9c117862c912f149c44b49c187ca0f840f449bf85ba44aa4c0c293243e49e4337497f802a33ca4bcc3a1223e131c5bf4977876e07a24a3c1db0fd1251605c8b788f5b13943d6493f856a046a49ec68316c613bc086475384b22ef20b5c16b290e1d4a49dd399284e108c2af918d0146069429f493996b213cc0f4493381fa026a498c591013924b631e8626924f07341f891ca9247126c8cb491f87fa10c248ec28d05ba298a489c4a92891240e10d8a3d2955240628090ac91ff00745c348f38b2a03fc0d648e789e228da472c3411795238627788df88b628da034c4d900d1237615f8ade91b716140c9406f80de49b246bc5850321235698791e507e22ff2469c3e9273123461098a8e919701dc03c81f114d11c6e200821921451786a96870b0f860e7404491a288eb299c0a9815b0ac62f22239c4a923ed11c620292a082770a3471940f7884207a202ec5c908ea039c02e949b01d6175ca7380f71ee23e147a38eef099e12cc1498f65053a04ec7ab8b291f162fd436783f117064e2c860413baac608547c58c03231103de07394e70bae526c07580d71dd63ba47788ee50a9a03dc3b4946d29e2487a07bc0d701ce526c2eb8ef129ce3b9464f8d990966000c3e0873923761e9c9968acd07e20e9c672811321820134024847308e2147429385e1018213fc0f4405d81ce11d42eb80f71eee3e3c7c48f4d01aa3dac7198e8920a6006c7ae945f1b7a) (ReplayFast.packedGroup 6 0xec4994884d0c5a137447a89e302720b7c56bcf0b1b3a324c4a44139838a3cfc0298f1315c204e44b049e382ae014c16d82dd1e523c1c6d58215129310044ab48f582ae014c5ad82db05ba3cda426c1c50b9a08cc612904711ea189226ec053038a0a044d485cd12a218b42a380891b4e37c47018a9d1bad01d60bd8053038a0a040718009000a17344a4846514b601d40bf89a921f6278c4d78541076221342c689ad137203bc26e8b3512a218b40448ad6966b0714119898f0c122c4e43189869493362475083fd1d45278e0048053038a0a0452d800521f626a44f18951011229246ee8d9d0a2e374a524c053038a0a044d4800914b6001487d89e312a202242e8850108fe292414e898701da2c4c54e8d8e949326a44a8808900a617346cb8dcf01da08544c38a491c05278e2808053038a0a0452d80e3184a263c4c389e3162715340ab49e3826e277e0be88ce92fb014c0e28ea31cd6145c75640759292296c0bd815700a6071403a821d12fa263c4ef8f3f0516263447881391e16367478983fd0d1a28f44d1884d17a5277e00485d10a0211fc23e84eb02ae014c07181c505b60b747948dab1e0e0a2c4c688f1078a0ff4042898b147a21cc22d8b12931f07145a8497d843a296c0ab8053131e0b6c16e8dab1e0e0a2c4be498f843a00242e8850108fe296c0ab8053038a173479f828b131e0b7c3468d9d030e4ca4316896d19263c3a4c7c21d02ae071479f828b14b6014c6ee897d853a061a10ec15700a6071410e82db05be3ab210ec15700a6071473582dd1ced01d64a48a5b02f6071459a8d8b00ea0ec44f18909010a221410e808912c108760e285cd0466087498881b2843b411c0e28c2502ae014c140825711ea08bc10e897c8763014c0718c5680eb07146c5894908ca05ec0ab805301c6174400485cd08fe447c2a08a3d0b1a01d41198c25208e182431288f5131e0ec41fe8cc31d462474767498f801200144ef898f13d622b426e886280eb17343168b59080a01d25acc053038a3b7416e8ea6966b252452d817b02ae014c07181c50b9a2cd42a0884d0b1a162451e8b591e7e2abc3e9850b0c5a2adc5ad8ae104362d8616f8d9c96b7055c02981c51e1e0b7c7fb4ab7956e25725acc94914b605ec0ab8053038a0b6c16e8f291b563c1c10983fd155e255c5a8c7d30a152cd64a48a5b116a24240768b2d853a266252dc5d1001249549a5847e929305ec02985cd0a862aec244826926964e440d48349069a18b44a48ad30a3222d44cc89ff01e2296a4a4cabb00a6150c0e28281001200144d7817f135a261c4a8851901e2084c3f644899576014c2a18157038a0a040048005091226bc87d851912922b5428b85151d8e26fc6f74ad595aa144c6fe81851dad2b566fa81851d9d252602981c50502150c4d785191576055c4a48e77225636aa4a4c9491b4a26fc73849498a2239bc8958da28a33014c0e289490a323c4a4a4c1c51882014c0e289488913014c2a18157038a2b4c24482df1fd63fcc7568ddd0a260614484448995a62aec029854302ae07145148f131cd63c2c6ce85110516278c484899901121f4c2444ad380a62a9a55dc0530a86055c0e282811dfa3cfc4d78a3b85b654020bdc15700a6071414080e300121734860817b0a7e4e942c7911f02162aec51d8f3f0ac226b44ca82db0a9928ee55d8a3b00a605ec9d280092182038c29f858f0216055c5578ad29577014c0bd93a500124304071853f0b1e2aea569c5cd00a64e9488f90c101c614fc2c68501038a296c1198c25208e189447a85e515830f347444a5b80a6071414085cd0c5a2b0452d895712a228f42028d8a9583055c02981c50502295c76e8ea705ba084c4a84aad82ae014c0e28fcb1e7e3c047d88fbf1d2e0b746104a3b87a6001455680492182038c029817b0a7e16c451d825f07d20332557caf105162c245604a2782ae289c6fd82791b292ab651d805302f64e9400490c101c614fc2c7810b0b9a447c2c685af0b6214041e98157038a0a042e88c170c5a52cc1618a571702179c2e98643160a0ae432c8a27144612441864a5780a607146f58e031bee364c6eb8dc905ba4f3251dc0050b9a013451d916b0be128ee002804d00a605ec9d280092182038c29f858f021617343c085f100a64304071853f0b1e071431c823305863152470cb810586332a0bdd0c107a6149c0bd89c091bf1e0465c417b8a520f4c2e8800902f6122c23d84ef0cb6195c18f827b0bee0afc52e417b838a173429483a100a643042938ac7079e28f40ab827f02f6471c133829d0d8f2abc4c6417b84fe43042938ac70a520f4c071846f0d8e16cc1f4817a8d8f0a740ab8bd713120e144c843cf8b9a14a41d090c102ae014c0e28281001200144d2817f13520f3c13f8f7512e20e5c4d6846f13560a7406f8bd7130d0f3e0ab8053038a0a042e88009091611ec4d584ef053a195c4c38a3117ae0af606e88ce82af014c0e2828101c6174400485cd057a2ab40ab8209079e1b1c12688df07a618a431684590b1a4e440f4853f15aa181c5638ad291bf055c363824d079e2ab415e8053038a0a0407185d10012162c37a853f14ae181c56381f911bd1b1e0ab8209155a0af402980e30ba20024641853f0d8e03dc30383cf155a038c02981570412320c29f82bd0d8e03dc00485d108f6))) (q (ReplayFast.packedGroup 6 0x135c14f8da10872115422989a50f5621d44d983af17811d5e359802300a60714140813512a201d4061821308aa2aec24484d68d67014c0e2828100ea27a409a89af004604dc6ce85190186122422a84d6826b04dc09a43df80a62a9c197c07513d207146ce8519121225840418884826b014c55384dc82070b741098daa804704dc03a83f100a607142e682090466187c01183a9147a111408184d70b22122409a82830a1e4a7c84d4103888a071402982330c1201d430f94e113d2115422783df10f2274c47d89db13aa0e1c197857b020511160ab8053038a540479f43df838a014c03a8451087228f4119860929c208241f8815700120f7c222828b043a044424d89bd039e2d92222c8f11346266484d81b5065e15ec376868d0a960eac88743df80ea11440e282330a1e2d921d4c4250826135a1c3c157038a0b74773417d80a22f42011c053038a0a0403a89e9135e002400290fb0046269c22784d7091257ca011c053038a0a0403a94e113720cf40da82330c3e26cc4f489af0a961114011817d10e9008e02994e1137207141198609208e309422a8bf30046135c4d289870b2201a44d6417d80a60714140823300ea187c4d989e9135e152ca7089b9067a15ec304904701c61744004817d145e11f414f89a51572040c2728687136a1fd44db417d80a60714140807513d257cc4d7413780ea055c02981c50502038c1d482db0d660e1c4f484d708aa239c09b88cf07be030c612817c87bf014c0e282810752055c16d838700ea27a44d786b309ae115422989b3089e269c47385850c1204dc467887501c60f7c99f89368b0b21d402981c504662544061858507b6145c3ab8dce91cf01d4359838709ae114c00485cd27224a940d588190c4e03fc6348238870f055c1d482db00a60714140807501c61acc2e88009070e181c0f48451134a23b437a8948870f1acc0ab83a905b601d402981c50502038c2e885cd0a7e28a44d781e909aa13c427b84fb09fa26b44d589a50746119c21a860911ce04dc46791190cb637e481d8fc1070e5372473c6b302ae0ea416d8053038a0a049c881ab103226e40758b128d67055c1d482db00ea014c0e2828101c616bc2c8858b091226b44d786b3083e08cc4a8872508ce12444d54725838a29a452846b380a60714140815705b601d42c589af09122aec3598a9d0a2a37bc53d90308d6701d42448abb0012014c0e2828102ae0b6c002859921f6162c4d7859115aa0444141928b1bea144c11443a980ea0ea44f4872489af038c2e681e9085e13c427d83a2875307140ab805329de01d44738a291482071479f80530502038c4d783a903d2107c119895109ae14545708ff689af07145348fec8753071447386b31e7e055c02982810b9a13c427b84fb09fa0e8c4d689ab134a26d423386f11fba0e1c38383a92ada1e4c84684d69483162c1d84a2980a6038c2d8853f27dd239e03a8053038a0a0407185d10012181c24481e908a2113c47389df934a25261c089a691cf055c02981c529dd1c960ab8053038a0a04a778f5f1eaa145c4d744898ba200249b8407582ae014c0e2807529de122226ec1c51dcd0b2e0e28c25059512260e28ee715a601d20bdcb611bb904e6586861115ed04d60ab8053038a0a040048111043a04d44ca854d04e6241209ac15700a6071425584b314520b6c7f8407580ea04d41e990c102720f841d8413980a607141408075135204d41e990c1027225440bd89ad0b9a447c280815700120014293858d0b1e26e4316854721f602246f58a571bee03ac2548be68763014c07185d1001214fc30381e882f713c450c4139826a43041e981c500ea1734119817b0c4a04e422c88e682f7002402980e30ba2163429f8607138104e602981c5050226b40048005026a430461d90fb137221344c3811101e62cfa09ac053038a0a044d4807501c60024002813921f604d42a083b10e4a16344d689b902f621344c3811101e6199c661417b826a038c02985410b1a00240e28281000a04e487d89a90b9a2544316808902cd04d6029807502f604d42c9848909ba1b8a2c2c1c514ea37c226ec0e309e21fdc0f444898b26014c5e9413580ea05ec2788053038a0a044d789a90012001409c90fb0b0a26e426e833d0466411c4268609130e09a442d875f026a04aa134c053038a0a044d781570ba2002436c90bd0d0e0a3433189b71dfa26d43fa847c826b03ac0e28c25067a014c14080e311ae04d44ef417b80ea002409c85d108fe122408882bb00a60714140800521f6276414c834b09b904e602981c5050226a403a81570b9a2cd409c8abb02f609a49a581a9135a0d244c3828b1482330a0bdc053038a0a0459a89af00ea04e428c9391137226a42e680ff01fa447c4d689870296199c4a4817b1f4240f24a4cda907fa3c9a0bdca9d0a2a40c209cc5d10012296c07f847e80eb014c0e28281001200142e6817b00ea04e456b8ab30c5a25244d490fb12a2151c59a89af1f6e2d447fb8fe50a2e3c3a5a8c053038a0a041098da71be22a747014b3580a6038c2c78540956700240e285cd0466138c559494980ea2b5c0bd85cd129218b447a4ad780a600249c8810b13c74ca4084494982ae014c0e289e31e7e2b5c16f8feb1bba2b844a44ad7838a2b5a09cc07502f6055c0298009038a17340c1810b0212) (q (ReplayFast.packedGroup 6 0x24089807502122ccc0d1953f1372045c0f480ef0206150414681ab935e05ee02981c5026e2ac410a90430a2e3cd209bcfe9042a40ca08bc0eb02ae014c0e2828101c6135425f84bd09de13b429f89b5134a26bc3318117026e3c8c8168515204904de15483ad0aad045e13b83ad1f6501d602981c50502261c0ab88c300e9040e02981c5050226e4104802301c603bc2a089af1f6e151c30689a908a626ca077cc750822116c04f40759cf201be0e28e85042a39ea011c053038a0a040048005004601bc077934b020605fc87d8137130e03b403a823312a21fb464981f9107901d602981c50502040c07780e300ea164408b840f03d213ac4d5829f0b8a01bc4d284cf11da1bd41bf89a6826f01bc14e410381de126c037811700ea0fc40ab8053038a087409b82db020611141459189147a17141199512826f0714773813700de08740ab81c51e7e0a2c077849b022e01d41f8805303560b7c0c285c526923f8209bc15700a607140bd40ef80de045c0118075038a06bc2cc841f046603bc10e8137156e040c0d58d9c81df071403a8117035e107c119841909121664037802300a60a0407789510fda324c55681f984263a9a0d7c11700ea014c0e282810ba200240d788ed08f61bd449c89df022e01d400485d1035e11ec49c800500a623b437a802303f201bc10e8239131e2adc1c388fb070216821c3c103038a014c037821d02ae137416f81851bb9040e0ab805305b6040a077c009000a03bc0bf41af81c6014c29f81af0012008c0fc806f02ae0714140829d047208744d78987135a15342b08c63051a1454771423995e22c2445841af8012008c0fc806f022e01d402981c50502038c2e880050b9a2c4420683a304661ec4317847b0dc60a741e68a27026e05fc4a88af1118104de0e2823300de008c10e88f519262ada037c02300ea00241c3807501c608e414f85cd167a08e403a8591004600240378109035e0d8c1b080e3053e07a46f484ef026d08e603a8591004600240378109035e0d8c1b080e3053e00140ee804908aa07a425f84ef026b1c4421a406f80ea038c14f8023000a01bc22a84530092297415c81dd06c656aa037c0750b22038c14f813503d22b1c25f84ef00de0ae46f9406f822e01d42c880e300a614fc1ea81e909de13ac14f82830936008c1f881c50502174414c835f06c604dc0379257039e09ec32d81939eea273c84f81ca826f008c00285cd009228e209ac117004601d400481c50466411c271841f035e49aa08bc023022e04d42d892a5032601d44f48023026a114400284550092071408b8c170f020ea42d892a502ae263c11c813709362aba1d4c053038a0a0479f8d0d19ce2a746814193a08e0024271926a826f01d40e28117046604d4209845108aa08244f4802307e2055c0298281131e08e41458987231228f209ac1c5022e08cc03a861f01c6173409a829f0b224a9c0f44135826e2aec0298075022e008c0ab81c50502002409a85990216263c557821d2866217209ac1371576014c03a811729c2008c0ab80e30012173421781f90746276414e862f155e2b0208bc02300ea038c0048135026e2aec08b8193070f223c08541938b222794217413780ea014c07185d1001212245178c5b085d045e09a807513d2055c02981c50502038c0c9828b065e0e1c14f8591085e07a421984bb022e04da1c3c053038a0a0403a819302ae0a2c19789e90ba200245178ad30a322cb2197c29d130d03be4d680ef21f5064e03a89e900a60714140821d12a226bc4be82131b1e360c28b8d96826f26645698518826b01d44f4802302ae014c07185d1001216c42df845508a204d409b8ad703262a24993823909a228bc5578aba847300140248053038a0a04004821d165608a60bf89a5005621d20c9c1370b622b9209bc13500ea113c229845513d2055c02981c5050217442e686270472064c575829d045204dc2a68987129e040e0818444845301d42e684530c4e08e44f481930ba22bac09a845500a60714140822903560e1c78942298b9a189c0e28951018626e44d9860d1bad06ae0e28f3f00ea0fc40ab805305be23d410e89031bb9064e09a802300ea11540028451009227a40ab8053038a0a040c98519065e26bc45a89c5110a00ac5974193957604d403a844f08a611544f48053038a0a0409b83df12a208545a8413780ea27a40ab8053038a0a0416d89b3135e16144d34135804601d422a800508a2012422985b10b9a06bc1b0836311f9008e03a80090b9a008c2cc9391254a06ac40c80ff18d204d426b823908a6189a09ac023272201d42cc81ab01fe4a9409b80e3026a064c11481e90ea23bd2114c05308a2113c9f7840f0a0208a47808f07088a3c1464995748453084c4a9838112a904d609b84dc804704dc011813509b9008e011807501c607142e682331e3e187c20f8ae303d104d6011813700ea014c0c98aa700a6071414080e312a2030c1098c9308aa3c04520841f11da26bc0f48eff09e213dc09a4193826e01d40ab8053038a0a040718dab1b360b744a882151b4e107c2078a4103d223b44d784f109ee369409ac9ad08ce26aa011c13700ea014c0e2828101c61744004800513d2008c09a90fb135e25440da857b06721acc3ab8da31b56064c6cd8bdf0a22141c3ac82150452369c2448a2f0752) (ReplayFast.packedGroup 6 0xd3c2d785930b1a2fec4d6817b13b211fc86089870ac203cc146885c8207014c0e28281020226e4004800521f601bc011815701c62544051809b1086108c215861b053627a499386e7136613544d7898706c20d8c121857b02062124076827309e22292081c053038a0a044c38951067201bc30480230102055c0048005032a1d6c3ae83730f12087c14281c7123618d40ee8a7102fd04060048053038a0a04037802301c61b34081814b130e0a7408080a3108610ac0f4817d135a042c27e8a9a82fb038c0378023085607a402981c50502108c4f489af097a57ca080c00900a60714140800521f6008c04081030296261c14e80eb04fa1d6c1b9875f067a1bb40da806f068e276411282992b5604041b38143056e246c0bf89b512e213a449f88550ee200a449b88cf10ea01ac103414b8012014c0e28281000a43ec19e85870d9a01bc30480230102055c07185cd051e199c331827d135a26d43af84ef0286216c07785710b7a025c0f48589218209a2081c00900a60714140800521f60cf42c3806f0c12008c0408157217a216c3af827d01d60a74643898680df008c02981c50502002403789ad0206052c0be86e3137206ac08c898702222cfa0d5c053038a0a040be86e3137201bc4d681ab1536199c0a19539130d06ae029817d0dc6052c0e282811352008c0d581a31f1e26e42a3860b05d626ca0d5c05302fa1b8c0e28281029626a40818edb035a0d342a3417d8296040c02981c5050201bc4d6802302ae1744004817d130e06ac4dc866703f2163c0d2847f135e153477185151da907e602981c5050201bc4d6814b02fa261c01181ab1372199c0818009158906ae029859b0dca0d3c051417d804604640d2829c8297014c0e282810296261c081806f135a008c004821d1372199c0be84210b32122455d811110b905f602981c5050201bc4d6814b130e08744dc86670afe1bb40fc80230102038c31789a509b209dc07b81e913d206ac21c845508a6113c4d7895110ea26cc4d3817d0376093c2a5915084ef014c0e28281130e040c037815701c6174400484fd09ea043423d854d1dc63b5429f8ad0843b165c37141f980a60714140814b136a01bc4d689870cca008c00481f90222026410e8950835701bc02981c50502174400489e9145e06ac55d421d838a3d347c782151eb907e602981c5050201bc4d6814b130e19940818e888297014c0e2828100de26b40118009000a052c04a8349053a21d49bb80fd02fe0a64ad581431236011c54d802919f1052e037814b02f70024900829c8297014c0e2828100de26b4004800521f616040818023010217442e6832906c20d2c1a3819513722544421809b0ebe216c14e810b148218d423f89af029613ec27e85f28297008c02980e301ee1a8c55d8519029605ec10a84a91c223cac28b902e8207014c0e2828102ae03ac081828b065d046605183470a05040e0758053038a0a0403789ad0046038c2e88009020604640fc847f043a0f4c64e845b03d20ec41e7421d80de00242e880eb020607e402981c5050226b401180e3000a03dc303817f01e20cba0fcc02300de014c0e28281135a001400487350ac1046600280090e6a108486085270ac1040e02981c5050201bc4d6802301c617440048005157628bc23f8541166a320c87d850301e60d1c4c3406f82ae014c0e2828101c61744004800500de254408185af0b2216242ca88bf21f6140c1b08347130e046407580ed051622944308aba8233014c0e28281020616244d785af01c622fc08c8abb098639a474e85171d25046602981c50502040c2c989b90046020400480050b2a43ec13e875f10b61d743ec875b21ea164403789510a0626a408c860b13660d1c4c386ed067a06d42c489af0ae6055c14682850dae1a1c4db85f7134e19cc21d83c50a9626d42038ba10bca0eac4d2411980a60714140806f12a2040c2c885950a060d1c4c383610b2626e4004800521f60cf42c489af0b5e038c45f8573004602040ab82691f6e216c145875f04f9040e02981c5050201bc4a8802301c6173408181e90232118422f80c1035f0d942f8411980a607141408119135201bc4a88b931372008c0408009000a327404e88750346219407f82eb123605fc4d980290c162f0208cc0e3020607a421c8053038a0a040378951172626e437680230102002400280f7053e1154229844f0f4215044d288751366269c87d89af0376093c2a58587023222940be9151169e139439389b50eb2050c13e80eb22c505f60e2817c823306ec273802b0b561704526410380a60714140806f12a213c427784ed063a014c0e28281000a0024278817f00de25445c989b90206261c19b81170ba2173427580e32bd611f41e785408207014c0e2828100de25441a38ad90206140a037c0230102014c0e2828101c60024002820900de4ca456c89b90146210c04d90fb01de0a7c2c884d509e213ac277817f135626d415a810306be0a740758abd097a09f4216853f0eb60f541b98355057a0462081c4ef01c60a7c03ac5cd2b5617ca037c2090046014c0e2828101c601d445284f100de03bc2ca88f303d20d4408140ef81c6028c421859103d101be02981c5050201d445289870412008c0ab828b038e01bc48d80ff058a18d404d407580a60714140898706660824011815701c6)))) (q (q (ReplayFast.packedGroup 6 0x38c0f484eb09e213bc26a8081004604c402985d10012196c0c086cb02aa16cc14884650a6a0fbc4558309023a0a8c39e80270eb231744d142a781c616440be81e909e20014026811b03b22bbc522802109d613bc26a8081004600240e182fd054e0c4c18c831702aa16cc14884650a6a0fbc2ac88ab004604c418482a3227a009c46642a781c616440be81e909e2001402986e7148a03bc10480230012056c14881fb0a6a453421642a38012001448688ef0b4a243c06f88008523014c0718009000a133c39a853a8237164401180e3001200141b381af023605f40f484f102ff291457792da8237050c0bf811b1172228c0d788a506c2164402980e30ba21b9c0be88bd03d2198c2758df3057e228432d82672035046e0a185cd023617ca0bec59102f909f640a8b3719a9046e0d7814306ce0d8407782090b22014c07185d1038a173415f85ed00de2a8c0f484d509d6196c365811b04e6205413b81f9022a3a7c10a82e51d6909de58194d7192109ce071836700a6050c2e8865b0d9606bc151899f130e25bc4d1899113420bfc344855283f3014c59281f912de26144c1828b051a1a2477141f984ce037c4c8411b823607e44c389711356037c5eb41f98236071479f8053163e0b7474e81151c7d046e7478cff022a38da077c0530b9a07e44a980ef023605fc44e829d129e09dc139836102860afc0d789690bda25344a88aa304ce2c1c4b642778b22038c251427380a607140ee836306d2097c17a886d12a200ac58f8cfe836b06bc19f8296823707e44a98081004604c400280210236291444e88eb09ce544c013c33501da009c5d4411b8b22038c00284f103d211540da40ef81de164424d83f101c600144de81cf05c6126c1f880ef137a073c8c481f912a6164407185cd02fe227408d84550941046e01784e703720a9c040802300a6071404d886d033a112c12580b50e521cb41b9811b05160a4468e8d0f175e0d7417e82d305ea25420fcc0ef09360fc4002809703f246244de81cf009605fc204881483f306b4280809701de126c1f8802300a6071479f81f902fe09a43c08cff163e428c681853521223412134c253063a055e0a181dc81df03bc0fc815701de06b41348423000a002439a809702fe34041b2878084d314040e28f3f0b220fc402980e30a7607ec7d28fb52ab23eb20fdc4bb0d4506b604c8023001206b40ad40ef82ae014c071895301de0a744a7817f113a07ec351842909de08744b4896d0cc638f474d81151a1507ee7488d0101da00ac475809510d905fe2c880e309e21a8c26840ef838a055c79f805301c603bc27881fb0d4625449ff8fa481df055c0028a4515de210c0778f4309d6038c00480050e6a0fbc3fc415782ae05fc0408591004604c4029800503f225444a981fb113a291427380ef11d613bc4b482b5108a2a144b68c5d043f49d43ad41af80a607140d741fb81021644011813100a6038c00281c509e207a40778453089e11540ce8151028a2594025886d05ea258446384b5058a0dc417e888a83f3001404b8049036b227c02541578b22055c0bec5bf082a13420abc29d0b22014c0718009000a07140f484f102fa1cd425d81570a7606b44a9889d129e2054017802b122a21b412f81dd035f0d841b382f4835b014c04c8a2a82fb038c2c881e909d613bc2e8817c82ff0a740bf41abab4e07a20bfc2cd02ae16440bf84f109a105fe166815703561644071817f03d2105c2298455035a0a2c7b041ad800a01242e681af129d05fe1668157035613bc275817f063a253a0bfc17f012e025444e80ed11d506ae02981c51d5e3a8416e8ec482ff1744002804902fb174c32d8f7482af1644011805301c6002400287350d4612ec29d84f1053a056c04c8095148a254c44e894f10da00ac40a414b858a29f2011c02302ae014c0e294ef07a214320a4c0530b9a2e3a091c00917fe04340918634822f0c7c02b410b821a2ffc6f941038c361b8a080c6350be501be2298a6480d315f41cb81490fde12e2011c06f0046014c0e282810ba200242e6810114ce01a4316842313d226bc081898715b228bcaf9410380a60714140810114ce26e403785cd00d218b4011842313d226bc2bc895101c64d5c5a981e909aa0cec313860902ae040c1468285038e42f448d88570bce43d433a89b48207014c0e282810202299c4dc806f0b9a01a43168023084627a44d7857912a2025443a824116a64d5c304808101c6002432a8abb0cc6202c4da4069820201bc011815700a6071414085d100120d3403480eb053a06b44c385950b1e0a2c4d691d908fe1582034c053038a0a040808023013226a4049887508820204004800500d207eca9c8bff02fe050c48d89b50496134a034c053038a0a040808023013226a40498a67137201bc304808101c600244c38103193a01a40f49321134a042c4d686db255a0522085c053038a0a040808a6713720cdc004800501fe045c0bf406980a60714140810114ce26e419b8023013226a40498875088206ec2c1806f0b9a189437686090102117422c89a507a6269c59a89af0a9625d403484e7135a03fc452410380a60714140810114ce26e403780230ba200242ca858f034a26b48ec847f2182199c42e8560820301bc0ab8053038a0a0407185d1001200142e690fb020226e4081862317a6) (q (ReplayFast.packedGroup 6 0x2c5c0dd84df088e1544376857f0ffe216c2e885cd07460024240847b0ac207141bf89890cce1e7413482dd05163aaa152c0970ba2030c2e6829d07460024240847b0ac2137c065802b035a0b1431a805301c626ec4c58879134e276c2258667037620bc37089d303d214ec07b8f1f12aa23041458a3684e700ac0d682c5012e09cc93d89fa84e70a7401581ad058a09cc148d27b132109ce13080c3005606b416286670dc204aa134c6671ed50986061802b035a0836162820d0393270c1bf89d0835b37cc4d8802a81df07140d3900d026e072204bc02b012e03bc08ec4fd1be503be0158597012e08a41b080e3000a07a476990d2812f00ac0718097053613f42cb80530b9a040c2f6409780560b142df812a8057025c0158597068a08a2015c09701de00ac0d6825f03ba008c0718009023a162c2cc8155062e0984577818084c3025c0da80c3023a166411c80530b1628ac011800902aa17340d6845501de0e8c40b806d07aa384c31385e702fb0f340b7c85d1d35047604b80c30b9a03bc0d684550746038c0f4811d086a082ca14411d812e06d4061802b01de06b412f81dd023a00145228239031e2b0204bc02b01de06b412f81dd023a008c0298009000a05bc14e8097038605f4522815b02a61b243b58894831f0a7411c84f50cf609820bec0cb04be07140d88817045e05f204bc16f035a1154065802b01de097c0ee85cd01860e8c011829d012e12dc2f68353033a18e421a4097853a05bc07181ad08aa032c0f480ef023a173406183a30bce13d433d818f012e43cc11c826196e63a244f689910cce27ea0c7c0cb004617341a98627033a10d20b7c0e3035a115406581e9005603bc12f81dd023a173406183a30046014c00494e117d6054c114834b0472040c37185ed02de13d433d835716e6273c4f6818f132108a602986e6835b071401580ef000a01240ee836300a60da417a80cb0fa6098411d8af904d2047406186e702d20b540c54169800a0124004816904fa046c1148005009209f45b681c504ce0bfc0d687d503c23cfc7ea8fdb145a3a7a0d6c9cd1386271c306884682d32db44a789891146261c4d18873133a112c157832d05fe183485c402b81de030c0298005038a0d840a182b9035e0afc06586e7079a204c3fd81690092062c015827d1a3634ac4c382dd1a2500ae08d81ad1312228c0158872835b2db40d688b110be22e4452824104e506b60d6802b0482270c4e489a504e70bfc89041ad910229ac0788eb883170014024896f12e62284438802b04f905a607781690186050c15c805306c206bc06586e7079a0dbc0ed80cf012a05fe11c8e8882df032c011805301c600240028a45084614ec0ad41698286058a08ec5cd02de569c2e685d1018604740b4800908fe008c29a847b09120e8c071842f03d2122c67b81af06ce008c0718009000a05fa08ec16f0012030c2e8847f004614d424480ef0b9a0e8c0028643009217b422a811c82df03bc06180050286179c0b7844f08aa01245a14169818603bc01081690286179c0b78af9048d05a600480c30ba211fc0118535091217341d185ed08a6047631c842c81df0a7406180ef023a025411c809708aa0204002804d0b9a0e8c2f98169054605bc17d802f924a22c401789c282df038c2e8800909121fca0b4c23919b633543c88cd5038a335c011813104fa338448c894f132a23c425782b304224c343cb411d81de001402680c307e2014c0e285cd0f0217cc2f8811d013608e410481ad0c3e336466b8ce30a02337c16e880919c10476229802301c6067c08e40ef800a013407787810b9a030c02981c514ba114c14e85f302d208e466c8cd719c6335465c891d19c105a60718599023b07a433d8cf681df173406183a300a6071422a8c1b019e45ac1b1836905ea032c21a86e70c4d032e01180090b1616640ad40c381c617342c880c309420a94061c89f01de00142c8802300a6038c00481c50b9a030c0f48453089e115402486d50bda01ec0a181dd06c60da40d882f5277a056a061c4eb09de13542df829d01de00142c880230262014c07185d10012173406186430042012425b85ed019601440818291173a06c4194835f04f6196c365816f181216cc139855902d20474401416f87d6174432d8023001207140a3835700da11f426789cf072a0a9c0b782a9191625644fd89f7115e26445b7823d0cc6062a154cb29046a256406f894c854f136c13b82351312262c18484430e890a4602985910b9a13bc06186430bda040c071800501de16fc02480cb00a2076425b802109d60a742e8800902fa0a441af827b0cb61b2c153935f06ae11f418342a789d613bc26a80230262014c00481550b6609cc2ac88ab02d20476184811c8523008c0298009000a070c1b8831702aa01fc139d10509761b220bec0230012054c1a98290818713ac27784d50b7e0a74077859100a617341b0836f208e06bc15f81b10dce076c06785ed04e609f408d863909d613bc2e8865b0b7e164421a80c3097615ba08dc953113a00ac43640c382ce093413380c281df0a7408d859101c617340be81e909de03bcac642a395fa228a13ec81504fa33fa148c171038503be071859102fa07a427884ef023603bc1048053000a173452285ed054e0a44081835285230d7c07181e909e22bbc010834504f6) (ReplayFast.packedGroup 6 0x4441a5803904d2280c50e89c71216259444384d90dda15fc041859f0e5509a6564863710361cb405b820d90ee21f41bf88788357001409a84550096113c22981c500f21494301832306b504d69928094821700ac01180090336162c0aa40f3889e114c04a80530a4a193cade40978056008c0298009038a066c0658111067e0bd204ac20d012e001404a804d03b603cc01585cd012a0ee404b85af0b7e008c08581970269064e3898d81042638ea085c10b0056001404b8095009a12dc0e780f30b9a0ee41f8802301c6174400486530212126c27584bd050656ac65d835f02a609ec32d818100d6064a04ac10b0356025c015800922d602540848df30572190a085c0f30b5e16fc04b802b00460024002810b09e212fc02482690c860ae4084819705ca10d2134c0971be5042e04b802b00460024106810b0ca508360798097109e00aa0d5c0971059058e51a815a81e700ac2e6809701c6008c079819b035503ce04b80e301e606bc065816303d103ce04b80e30b9a03cc06581aa81e7025c07185cd01e616440d5416b86c60da417a410395260d8c17a40f38056002465d8110812f00ac01180e300120a7c228809703d2066c56580ca812f038c14f802b0046002427d93210ca60664ad5802b00124c842798097056e045c13d40dd80a6071418982f4812f038c14f800900564c8401184fb0f8a194c0cc80dd012e06bc65d40dda08e0a6204bc4f30056008c071829f09f6194c0cc87c500a64c6c55180598ba2196c35e8097008a0164561895c812f174432d89ad153622945928e6280b301647d482131bc9016602982dd1f29011602981c52036411416e8ff880570a7401580e3053e014c2e68045039e025c02c85af09f20f3408185ee80b3025c02c802b08a2038c14f8053038a173414d81e9079a162c2cc84890196050c2f28a2b0c4e037425984ad1612288409680431f8a026c3928fdc81bb038c01584510536173414f8097079a17940f480cb0b32014c2c58a2b0c4e011402c80dd133a1a044d140dd81961664029858b145612240e2866712da285c0e385611d3a3a5474b8419084e144453a409780b200ac071829f012e18bc2cc8b1c812f0164071802b053e025c06e85af0a52083474440dd80561144071829f03d216640bf80e3005611440f480cb035e04aa04bc0590056114402980e3012e03740f4858b0b32122406580f3133228ac47881af0086253c04d88730522020c2338dfa81bb0efc0154097933e0164015845101c60a7c011813100a6025c45180f303d213cc29489911d122c2453389a3035a261c13089990d92051c78e88cd01ba0c0c0b542618d1a119c81e41ad8046014c2e88151028a2a5459d40f381c600ac14f859902fd025e015845101c613ec09681e9035e032a022c02b08a2038c14f80f3123217ac0d683cd1d12025c0f48599019608e40d780450259025e071802b053e03cc48c85eb035a0f3474489a300b2267c2d784fb012e228c58481b1012a0264439894f048217a44ce860d089a4bba0d6c45100a6038c2cb829b012e1b9a079c05900561144071829f00a603cc2cc8a6703d206b4744852901c608364bb814b95d21582079c05901c600ac14f802300a600240e280f30b16165c0658155062e0bd41b1814b1d1206b61e686670bd624ba0a5c23902962b72079c05900561144071829f00a618bc0f484fb16123a241e686650dce24ac04bc36106c603ca02cc02b08a2038c14f805300b228342cb829b0c5e1b9c08186e306c20d8c04b892501e70efc0ee4097839e456a02cc0e300560a7c4ca80530b9a1b3402c8097124a03cc1e6862f0bca16640658a031456257431381c70c1a3a5c1478fa681e7038c015829f012e249402c899508a2014c07980c309f607a40658599035e28ac4828bed12ba220404d81c701063732079c9ff0046014c004815914c20c6450586871f2d025e02c80e300560a7c36680970bd60f3406184fb008a55aa061c9ff132a014c06189ad0d1a40747e8828b1dc5030e4ff8579132a0cdc011813100a607140a28239145624147558e9b0322257410a8abe812f1144011805301c600240ac8a6102aa06bc1b4859903ba0efc0f4405981c600ac14f86cd132a11442c5862f03d20f3427d84f3116227b402c88d901ba39345818e3c80b3008c0e2814d028e26b411c89051d560b5c75c402b818600ac04b81ad053a09841348273041a2a342e885cd058a18d41d18009054a268c4ed89cd111a252c22184d900b203cc23f8d7081e7008c0988151029a2444471858101e62f0c58042a5951a173416286350746008c1538667054a05344358d351ad10a962e8800908fe0a92153c98913160dfc1484273835a00ac1628272854b15843338ae91d1109a601581ad058a09a4139c12b053a00ac0d682c50c6a025c06180530ba2002426a84fd0c0e13dc1e686c90d161b844e18881141a281c4f6897b13fe112c0dd86ed174a15242bc92e084d3098401581ad058a18d42e680c30746008c0028a8b00f605140a68c3101360f5461e812a84c30984065829d005606b41628635012e030c02980e30ba2002422781e909aa13f430384f7079a1b2434586e113fe196c4e18881141a26b44f68743089620ba130c09701860a7401581ad058a18d41308273054a0a9c134837f10ed0a9e1bf89cc84d3))) (q (q (ReplayFast.packedGroup 6 0x15f41448835032105e607180530012008c05a80cb02a60c9436580b7010617442d785890a5604640bd811102f2124432d40cb80a6071410240b78046014c00481c502aa056c19282f4816b020c07180b5016e032c0f481bb035504660118653053a04620ddc023001216341a2815a83570d8c1b08023001206ac19f815b0b12194c14e41ab8056008c00485cd166604642c4815b11ca028c31680ef02fb04dc1268aa102d300ac0518a23030e36e209bc96d12d2198c4a740ef826a05bc0778f4c82332ccc09a823902f9032e05b80b501c6014c1af86cb010600ac01180090b5e032c275848b0ca60464957853b02b60cfc1a282391581046605a80b70046032c275865301c60d7c1b18361010600ac004818102a6239419f8345014608e41e680cd05863652065c0e300a60d7c36583610106174412240b781c6014c1af86cb06c2020c01185d1034207a405b834901060d4408c83cd0056173488f80cb01c6014c1af834d0c5a008c0d081e903320d0c0ce80b50d960d8c00284ff00921bdc24580cd0bda2c1495785f90a7601fc5bd8ab10056173488f81c5046a0e0c0618ea50ac226344a7898b078a04da08cc0e300460684029835f0d960d8404185d106b20912065c0e300a60d7c01181a103d2020c365836306c207742e88df3016f13cc12240b581c6014c1af86cb0106008c05a81a1012e07a205ac0e300a60d7c36580830046002404b81e9016a02dc0ad852b092102de1b080b524f6038c029835f0d96025c004833f0222130c24840b581c6014c1af86cb0ba21b7204bc5d109ee1b7204ac0230336014c00481c50419020e05a80e3012e13e40f4802b0b9a020c2ca911f0781020e041864f012a038c02980970bd613e40f48135128617940a1802b004600240e285cd016e0bd40e1847502a6189499d85030b86032c13240b7812e038c27c81e9026a020c32789430bca00ac0e283632626062c05b810b023102de05a80e3012e13e40f485e50056008c06780d10196133205ac09702861944041864f012a038c2f584f903d204d42f2802b0046002400283bb016a011c0dd81ab06c64c4c0b480cb0b6602da0d5c02300a600240e282f5038606ac0a941bb8046014c00481c50b1e068417a81c302b206ae062933a816b050c1dd80210bd6038c27c81e9026a250c015802300a607142e68043021606ac2ca859b2a72066c0d0862505ea070c119892904761d3c5c0863314de206c40e91451b821cb43b98a6b0376113405a8917055a07541468a73010e253a0d5c10b026a250c0a1802300a600240e289b10356083617a829902b6162408841ab80560714989818b023308cc258409781c6025c27e81e90106193c00285cd0056025401181190356012c2f880fb0bf217dc1068ca326761332106c005009604d44a185cd00560e848fc85a90e9e08346dc822180a607147be80551ee63e447c28b151eb108361068c930ff108360b387f88317008c0298009031506ae07184fd03d204d44a181430056008c0298009038a01042f381d90216070c0d0931304660b0c6dc8b8103170d1423a416981c607141039366826b00aca4b802282334c9404bc5cd00560e8407180950106193c3288143004600240028097267619ec0f48943026a01b403580cb23ca179c131804d038631440d081190212133c11c88ab029200bc75282a28293173401583a104fa1b1c66d41358b9a00ac1d08053000a071402485a3021617c460b81dd15f218a41b1823b05ea0a643728b33099e05a40c5410b8056008c081c19f0139032e036806b0c05025e32880830c9e16cc00480050b9a00ac1d080e3012a050c011867b03d2133404b804d0092076406681c3255e068498980b782a6055416685010b12008c0e28653053a08e46844097804600ac07186510106193c2d9867b03d213340a18009000a014c04a81c5012e077412f85e715f20d8c03b860305ea0fbc2978158812f00142e685f122d617e42fb807910d6040a04ac0830046038c00483250632054c0ac858f1765020e328802b0046014c07185d100120714365835f06d20c9418c815302b2163c0f484ef09fa13d423d85b30a760f4c2fb81490dca08c401ccb811cbd00ae01180e3001200ac04a8143010600e405b810b012e032c229824682071e0465740cb810600e400280b70196042c02980e30b9a17e419186cb020607a422a80490891040e04a802b001203ce277867e8197149405b810b010600e404a81430056008c0718009012f07a42778096816f032c0418039000a038c05b8591012a13bc0f484550092114c28d40cb810600e400280e3016e164404a84ef03d21154024844f08a617340c0844900f502de0418039012a050c01580230012025e193865281070254071829f010618ba01cc09509fa00ac011805301c6002400281c50072164407f81e908a6113c22a809700f2054c29286030632040a04bc0e3012a13f401c859103d2113c2298221012a038c27e80390b2207a42278453038a17343018097091e081a04bc0e3012a13f401c859103d2114c22780f308aa10e40a18051025e008410682a1049e18dc5af80b68073025427e80e3007207a4041c0cb012e0c5c08540398356001409a84550096113c22984390056008404a80eb004604c400485250c0603cc19291e10ea60144194819913b2) (ReplayFast.packedGroup 6 0x4304566808302f2011409b81a71f9e2b84820408380a607147228e3b1cca360448e8e6280b7174432b827f038a16cc0c98e4480af015c071807500b6163c0f48023028e4d0c013805314ce020c3da85b30195020e2e886590056173488f83cd1d6613cc4a08e89011203c402289ac80af038c03a805b0b1e07a426a8023028e4d0c01380530b9a09fc02b848b0f6a4e8453383cd01063a240c8805302960a2c4d68a0b141a1a2480e40839146267c4d089a3130e2334184813c80b701d4013802300a6038c2e88009010609fc32b805b03d213cc05a8a9502b102d6922883080b7008c0d0859b01ba016a041c075004e038c2e880090cb2020c2d7859b0b2a11fc1e6805b092606b2041c075004e1744015805301c600242e681e914ce020c05a911f08fe0f34a0980c2816b13542e886590056014c07180090b9a299c041911f08fe0f347599109128202d41848a071416283446c92b713fd01ae0e2832100d6049a05ac02b0b9a447c2e8865912823a9404440758056008c02980e3001207142e6807502aa056c515831705ea0d1419f862d021202d407781e9010605fa05ac02b0b9a18b4051817c80eb009c015802300a6038c2e88501016a16243da808503d2195c13f80b7022e16cc0a68119097a14ec1e98acf03560d1c03a41ab84fe0aa435e4119853a02da08bc2830b9a00ac24d8053038a391471d8e651c960b748998a631cb617cc6c084bd0f46028a05bc0b50f6a009c2e886571c62009c05a87b501c602142c481e9016e002408485d10cae09fca2d85cd00560e8424d80230b6605340bc802b00a62f4c02280a3022e04640d38eb72006379414985e0834f0b7435e4119838a069c79f40b7801204242e8865704fe13541f58053038a02dc065817902323cfc7e781a785ba3ea20bccb25114904660228f69051a07e4451411780a63e52065c5d10cae014c06582771342261c4d186891cc9032e2e886571c7502de13f8023059a05342d980b700a2132c015898d1342268c4c488cd0622156c2c1843d107102de7038d610032388cab68e26816b009c0118653016a02dc14e82391582008c0298009109616340a986e706be4df205bc0230ca60a740118653001208e405b815310962b0205bc5d10472009c05a80230ca6014c0a68171016e1634373836104f6196474340b78b9a08e401186530056447c013805301c6071408c83cd03d23b0c7558ee31d7213cc16e8661134a0e5c4d640b58046194c2e88657053a08e474340858b122f3a041c02b0ba200242e684eb0aed016e14e80090046056c01590c10b2a0f340d3816e804f02d401382290b36163405b40278106173402d802b02f2038c013859503d213c401180b5010a13b408b8197156618b406581ab1f1e020c02d8179004e1654042802b01c607a42768023016a13c408b81971566032c0d58f4d03921fe410a8ab0839305e407180270b2a07a404184ed160906ae01585cd0c5a014c0e28137049a07240d5828d1e7e0b747e58c931b9d0726015898d1146267c4c88989144610f4184837f131617f42fb8935133a08f43d641178b9a00ac2ca85d100460024af5847d028e045c0e48023026216cc13b88a3132225bc46685550f31045e6f981170b66388a08bc1170615072608b827b057e37ca0bcc0850ba2020c02d8027016a032c004847b079a05e40c881c9026a069c42e41c982f2016c04183cd010a00242e8847b0056173488f8027016a032c011805301c607a40e481d50cb607cc0a38e890186052c4c389a3132209844cc40c3818628320f9c0e300a6045c0158023001217340ac853b04f60f4c15f85f70bdd075602980e30d9607cc1928eb283930f3427d86e113da2c140e4417980b6009c01180e3033627c40f4408580b6009c01180e3001202140bc819b18da04320bcc05b0106009c04283cd1d12016c0418027010a0f3402986f7016a032c07181a703d205e427981b381123d34145901a834f008c02985d10012071409a858f033e11fc0c8870f034e40347f489bf2069064601585cd223e014c0e28f3f0ac23eac7e882dd135905e601585cd223e038c00481e909e6122c27b810d011205e48e38f6b0056173488f8267282626b20bccec31f660a2c80240898056173488f86c71eed016e01380b50106008c07182990572016c14e819b03d213cc6f940858b2a0d6202dc05301c617441b382b70cb61b2a013c0b50196020c011805301c617440048153064a1b2c0bc81e903220d6432d8027056e0a62013c0e300a6002401180cb02a60c9436585d10cb6064427884ed0936135401585cd04b60f5c02d8085035606cc01389e70cc627aa013c02b038a17340138081011204dc1179229046506ce48686631221009e19580230262236c41a8026835726d433189b8804f008c09881ab1172009c01085d283570aac33c40858046032c0158131131a228c4cf8987134623c42c18309010a087c5d8408591e200ac4c68081010a061c0d9887280b7002408480cb00b600ac05b85011e9a06ac4c688a3133e261c4d189911312160c3788aed066210f441488330ffe21442a88889131617dc4ce41ab8b9a00ac1d081ab200a403482f8711202d06ae1458e88832300ac011813100a6002400281c502f604441e6809704723b8c7558eb91d360b744da88a5135a261c87d89a915da)) (q (ReplayFast.packedGroup 6 0x112034c02300a6002453386e70b1a056a022c0270046465c01c802f0ba201a44d6808324fa195c02240838ba2196402240698046465c01c802b0b9a447c01780e300121b840f48135033e05bc0ad852b21dd00e6034803900b101a60d7802f0056008c07180a3013e067c31a811d03d10166026802b068206dc2814039807201340d780270056008c02980e30ba200140e285cd00b206d4034862d079a0d0456f82f50cb20c5c18a808302a2067c04990c103d201dc6198b18810700ac2e68039035e00bc080809c80d300ac0298a67109628ac05140598056008c0cb89d9231900e60d7802f0056008c02980e309fa07a40cf80a3145632ec01c405789b201a201cc0e3005e0024664402f804e015c0a18039005e179c02681dd0bd601645778a930c01016602b8143005e00e402681dd005629b42f3802301c600242e6820b0c52016427780cb03d243042ca85930e9e05545c085c71666030a02cc0590056173488f8057005e179c01c820b0c52008c071834506860cfc05a8b810ca608e40f4867b1db1016601c8057028600bc2f3802706e21802026c053038a05aa017c03900ae009c01580e3017e07a427a804d00b2028c0174059809a008c0298341145603740a680f0809b008c029814502a22a54078402f8012015c07180bf03d213bc01c81431976043427a8059000a020c02685cd00560e845ce823902921e0401782a3019e158412a8ea50f2102fe0028083009a173401583a10072015c0a18cbb166617c405f825d22d61e0413e898d10e6253c043873f198a332c05986c6817f00e402b814319762ccc09a8005010601342e6802b0742008c02980e3033e028c51580cb0a5608e40a4816f005e36441514083817e015c27c8083078102d601c802b0b9a0d141a183410c5a2e0405a859c817f015c04185e501c613e40f480390056008c0298009038a173488f84c70b2a16242c9838d053a28ac0aa8b8101460c5c17a8363019e080a041c005008e038c02b84f903d200e4015802300a607142e68a6d0bca020c0cf80a3017e0d045158b550461020e02b85e501c613e40f48135007200ac02981c50b9a020c17a834506860cfc1a0862517022ccc3a780c382d20ac453740b5826a1d3c59980570056008c0718501019614ac52b8239030e2d145374083804e0c54300403980ae050c013802b0046038c00480050b9a02d4860815b0106030c01c81e90342067c2cd8595052e447c08b804d0bca041a08bc057016a020c01c81430012008c0ad80e303d2067c0d08159000a17ac0ec8049038605c406640398012008c0ad81590056014c00285cd09f213d4024804d00d619ec2f38a670c4a21940d580388187020c0048023016a056c02b80e3000a066c0f484f909de0124091804c8107002401180b502b600ac86080570286038c2e680c30bd6179c0ee8af90742094c12f8629013e1d3c08b819b03d213d433d81ab0105045e2e6802b0c5243041d0874f06c60024011815b00a617443e98a5903622e042ca8a6f08fe0ac44d18999130e265436381170d1a12b481340c38012008c05a815b0056430402b8143004e014c07185cd018607a40cd81a1033e166c2ca8297223e041c2f2916b0f0209f44d18999130e1b1c3468d22820f00ac0e285cd0c4a08cc5668b8114de0ac44c688a31342268c4c38919133a253c0dc82b304860c12061c009004602d40ad815900ae009c0618143106213e427a85cd00560e8427780530ba219745338c8f1eea0eb467b40c3801213bc011815b02860c9a05ac02700ae038c05a8023028e163c0f484f5018603c62e8865d0b6638c2061c67b04fd02d607180570196050c0158023001200142e681530ca602d414b80f1020e163431686250bce095c2f2804d0386030c0b881c0820f038c02b80cb0046194c05a805303d213d402c86e7031d03c607180570196008c32980b500a6041c0f486e901e1041e05a80e300ae032c011865302860a5c11c81350b1a041c0b74117805607144c6894f130e24d40f08a48820f008c329805702860a5c2e6802b0a06447c0518acd04720b9c0b440b5804600240a9802b004e0d7c05a809d00d602dc9dd40f189ea01640c740b586c6008c07180570196194c0158053000a173405a858d06960d3c0f4823909f21b8c31485e724ae013416188de816b0d8c01180e300ae032c329802b0b9a447c0e280b5068e08cc06186248197162431d40c380ae179c00282390bca495c0268781029102d61b180090046054c013802b016a0b0c1ab80cd016f01b430240b58056015c01180e3016a3794566852f176502d602b802301c602d429a852f03d213bc329818e816b0d4c01585cd0c5a0d8c194850100ae009c011813100a6002400281c5016a375c6e48e031bd637c416e866107f243ec4dc88db0ebe216c85e9087053a37dc329846f00b102d60158057004e014c0028b810bce179402692570f0233346628cc707f6198203ac02b1b72059c6da8db307f6255a02cc02301c61744004847d0a5618ec23d405780ae016414e405b80a607147b48f9505ba3d6a02cc0e3004601d40cd81e900ae041c0cb802b00a617345338bff2a722acc0d782b71ba2016202bc075004e00ac011805301c6174400481c50b9a015c075819b032e04340f484eb097e195c533827f156618b402d8147028a) (ReplayFast.packedGroup 6 0xe60048053038a332c6838d111a5226fc66f4009804e1904004802f804e173422f85f10bda097c0a181dd0053031c124802708b6036a004c06b008200e401384390056008c02981c516da476c1198b81005e0c6c22b83b3077a0f4c3a780091b720b0c014819910f621a4436888d10be221c358823f0b060cec15988112172214417e86d905ea0b4443a4029805600a44ab89151682347c1fe8d24805300ac0e28087115a24840148d0704263442004c06b0056008c8ed8027007207141198041170200bc18d83b308ae0f4c3a783bd074e002457c805903ea09642f58367035e0ae410381091252169c028818300b615147a48137051a021c4c6402f805601ac0e2802323b608cc0208b810072010c02281c50466014c00285cd005e01242f68ccb1a0e34646888d290286084c16e81dd009a2542017c02f004d0166013800506c20d8c60581dc8083009c2d880530dd20d44020404580d60714015802323b608cc5c08db9005601ac0e2802323b608cc5c08043004200e401380050c0656440a181dd06d204cc022805301c6071430086510d96193c0c08f490b66084c7214045838a08cc013802f0235010e01c8027008600bc3c040438072009c579806b038a00ac01191db0466010c0cc804111c1010e0e28233004e16c401580530dd22e0467a40418072008c029800913c6194a01cc027005600142e68039008a047c020845708b2116c02580430c4a18a41a788f68087009c02083e1004e010422d8039005602740e28233058616fc2e680e312f201d2020c039008a01a401583d3004e07140208c7900860ed402c802b0046014c0048005038a17343128629184a0d3c17a878302b6054c03d93ba808300ac013846300822972034c641004d011601c8045004e1164230845d0c7e00ac1e9809d0b9a0e840e280598466024a022c039004e01642df845700d2008c004806d02b62864022406d8b9a01345f285f080b300e401385bf0056008c00483d3008a056c0d7812e808b01ac0e280590466009c01c85b10056014c07185cd0a7644a404980270b9a117c41681430089016601c80270056008c8c691db0a06016405e835f277d01ae01385b10056014c2e6959a80d3002401c80270b7e0632022c6350be100e601385bf007201141b7812e80b700ac013845707a60e9c0e28fc91c023fd4814903304260ff48644045838a008c0cc8197045e00ac2e680ff223e03f4013805314ce01ac022805b1b9a37246e78dc30d9e2e044f5845d0271016e0e28023032e03f407f8199045e014c533806b008a016c7a44045808a016c7c7805512da219c4a7405b8056173488f80271702288c649845d08b225b44ab895d15ee0f4c20086672041011601585cd223e009c0e28db91702288c22e845907a62b341468ded1bb6085457b40398056173407f911f0046066407e8197004e071401c8045045e01ac02d83cd02c20ef45c08f4900d237ac6f1828d0d8d01a601585cd223e3dcc01581c50d8e2bdc1468b1a80b700ac0138f8f0c822e02022c027019200140ec93328073009c2d88228805f115c30140278046038c004802f008a01a402d802702220484552402780b600ac2e68045223e00e4017802300a6038c2e880091362009c04a8a59010607a4373860709ee13ec04b808906be0d140c5815307a63dd40c08acf00da1b1c4e782c3051a29fa041c5af29a6020a04ac027008a173402d802f136200ac071862d079a022407781e88113011402d802f136213ec04b81b31d11009e02285d100b600bc4d88039004e014c0049047059604ac93d88610cb216bc27d8bd3023a0f34105819101120c3480d40838046014c00481c503761634898405b853a00ac2e68095007200bc15d8069008a447c013802301c6174409080fd03d2167409a852b016a0d7c19f827b0106124432e8f7511d2016c4d44083805e03f40118069005600e404a884d0b9a011488f80e3024207a409a8acd0b3a14ac3168221010502d694d802e810700e401585cd008a447c04a884d0c5a038c034802f0242020c0f44095805e0aec034802301c600241a58297024203f40f4858d02b6055402685c680d30114017802301c6002403484f703d202d444d4069805e025403490d3025a284a034c5d1004e00bc04a8b9f0cae0a740228361035e01a41e68f92812b0114004802f0046038c04a84fb03d202d60cd818c812b173401780e3016a0d8c1b4836f012a07a427e856a816b00bc5f293251be501ae015802300a607142e6819b0332272a022c0390b9a00ac02283a101c600bc27881e90b2616242ca80530012008c0ad8a2b0c5a04d40358093858601d2035c0e3005e13c40f480390b121654004802302b605540268027019a01ac05b404581c600bc27881e90b12165402980090046056c515804d007200ac02288530585011601c80e3005e13c40f48045098e00ac2e685930b12165402980090046056c515862d010704d403a4045805e002401180e309e207a42ca858902b606bc8b14039805e00ac011805301c6002401c84f103d216542c480a31456056a01cc02f0046038c004803909f607a40cf810b008606340944039805e00ac01180e3007213f40f4819f014627644d840398056008c01c8045033a028a022c039068e0d3c0224039807200bc0348045057654e40bd4045879a))))) (q (q (q (ReplayFast.packedGroup 6 0x6de255828b289251b439d90a10f82514a0d0d47f0342182407480bd28b20fc48c884a9036d068607480bd0342530ca2c844f07e214e41ca84350b32039c0ad81d9059a53946dc41a1a8b20fc40a694792bbe464205ec02d1a960064074870b0fca02f46338ef481d303a40d081d728b23af429c841d1ab23d847b9801904f2085473f8a5f232903a60d081d728b2530c29c83f103c234b4a3f80e90306039c60f41e18342075ca2c8539298607841f8814908ca51fc6dd80e903063dd41e38c1e83c30fc46d8801901ce0766109919d2a5603a20ebc02d06f63bac50d8ef2834306840eb9459029a10747a941d7805a0684a5e8eea834307540a68daf1ea251e40d081b083ab00b46a58ee71dd2006442c8ef4836b085496b41ad832e307a0a4c37b029201aa0c5c28b095646220a6c53929860bc495d92f70bfa2b6c1a786a881d3084c391402d88ca00b40748161029a04c41bd816724b9061ea6f8e88829b11940b58187029a51140d6414d88ca05ac0c382db005a03a423283e925fe064c9ce8501029a42120c3c0e9030e543471280e703164abc97f83f10a02510484793e0830f119401680e907d254349ce8f5281d351fc0da846502d603a40c394df035b1c1c3bd94b1036d03a60da846502d62164a238e8908ca06d40b588591ac638cc24395312b2a057c381946d28921ccc14181ad04ce03a20dac46528fe06d20e4d2931d1106d60b581c90e0e537c3bd94b103690726016816b297a437c7a941c599f2004c71941ad82be126c0008731215a42a423395d8805b06b40b5802d001e039c07e402dabaa36f4aea86850e1651240db87070ed241e4142802c837700646b141b786f63e3c06e8f92805b1c04861870b101e4b2c202821b2542023c016824b03ae1db4428879d0c3106b6073818f02d606dc0d6816b0bba07140d781ba838b54340d641bb9ea639ec5ae8676835b51fc0b581ad036f06e4383877b036e52e40d841b99b6617146dc41b790b206d67bb85c51f1d06ce6ac85c51abd06c67a985c51eb106b60b581ad035f0b6ca7241ad82d6069c0b588590357543c0298f76834f36bc0d0d079051a3d720cdc7e30f8212a45a341938902354454f4191890e38920c7c00f01f9061e6aa9595030d062e0178cea82f3006c6bd416b82d605e402883c31eca571c97f83f10a02424c7b5418792263d720c0c37b02d105fe1ec93351f2505f62408d511eb505ee02e874082f305ac7b28d572b2a1f947b58c67090235447b4416f9ab2005c714416b86f63d840b4ca1b1ed1059e07787af01b105860b083d3218214b41f34161884203dc1f38522821f060c08741578412027a0a6c271094a3dd20a5d1a1243d052686085d70d2d050e11581ea827b086c8c7413980da17647758eed0bae3bc41fd8e1b00364a8409bc381023504d61ed811a82671f0c825412f8c721802096d191248e46d201cc3f1074e00e2094ca8912f1049e3238052824755bc3c9404383d20ecc021411d872206fa08dc70b2909001600289f4823300148e84117800a1932085c00518dd041e002869a8203001441b40ff800a2e9a07ec005170d03c6002940081df00149ef40e3800a425206ec005266d036e00291c4819f001489340cd800a16ea064c00521fd0036002800c818700142ea40bf83b6011a05ec4811aa23bca05bc3fb086102d607d92430e21013640f804c812f00148e7406d80da3bd203ac4292a8501b6036807508ca150c7768ee51dee57cc04b8eeb0862247c25483f307f6366477883f11dee18e49878c7f041208ac3668a6717a63b9c4c0838d0efa2e645ab82d90c62453c46b40979dee3ba414680971dce02d46728b3914da126c1f891d4816b0054a5a87791a95025e774828d08161ea448e90d70936366410a91d91de101d677a80751dde0df477980958c8e41fa03ac06d00ea3b92049c209010f07c446a407580ea3bca041c209039e45343f486cd0ce219aa03ac0751dd90116262804480eb00147778ef71dce0df432390951de2085404180871cce01d477581cd07f602268d48764810f558c7744083851a3ba2026d2970099010e02183a280db3bd403680831dd63bcc2548d5109024c2470d405987b20162041c005239e3bba03ac4c515d603543cf406d80da3bca037c2010d3a4732036c37900d5016e256805a80d700148864069aa4e1efa02dca1f283d01660f891e480ab12a49964053800a457a026d057209a0e6c9e581ca808b191c06a879f0ec1010e0fd83a08083412c1fd91a680731c4463f86710cd100be00288fe8057003c8bd402990560122013c44f18d5008e23793fa8013131406a8478800b008c013802908ae001422d8049001216fc415402980d200ac0118027077a00a42314023804e008c31f806b0047009c0158023038a1734034804d0be2117c22b802f046602740ce87f10c0500be015802700d2173402685f108ae0f4c22f8043008a00bc2d88053122a027c5a0874f008200e2026c0690086009c1b2804d08be016a026c02f12ca002401385b10056008c098805300b221b404f81b10dd223ac1618b810fd625b2017c04d004e0824015809f00de00ba026c209004e00ac3fb80550099016e01385cd08c2097c0ab85ec809b00ac10480270fee059a022c0270056173492840438012009c2df90d3173e1f5a020c6e31701) (q (ReplayFast.packedGroup 6 0x7ae0f581ed06822a3c5ec41f5803241e2056d2850a6e07d2022c2df1e59002600480ad0b8a3d8c05685c5001236d405685c50bb60024022826101ae02b42e2800914223e0c11f8f45137e510c7aa423fa906005411f4261815a171400481391e8a28447c182c329f508fe0b58cf0815b0b9413082d10006003c0048f7d1f1e02b474282a10b92275c11f88a6815b00247be85e31f2203ac0568ef10a6a4b7c4eb82ab06d508fe293851d0006131455a8607112e177c00f840d047d0aae9f7841905f5098617582d100060bfc13085e3060a0c1c18482ab1d110c2610d8003051a56643b28767100e208c8c7941f07e2126c1cf911f0b92229c1e9847b0a4e1ada182c2ab1cf1098617f800300123a042ec826085ff000c18285e306120bfc1834309860a0c247a6430b8c8e3e4a184c00f0006178c18380ad1dca275c7a5864711f10c1e0938f94860b00240938f7e85571764150c003098a4fd49d7912908320a8429a82ab112d0bf60938fcc85f730242b687b103d212ec23c42d185a20b960938f6885a30b44508839505ca06e47c88f4905f63a1406a93eb1f1e24740d842fb85f6035c15694fb1de10bee1ca81b9137e4fac0d842e585d60bec17280fd01ae035417e81271d0d0bf610d828b0ec60b7c17e4303a9ba3d7217fc21b06f203ac4df828b0ec60b3416f82fd0a6a275c1eb815b01861064879864703de3d6a17ec1271de50b9607e80d701aa3b941728e78815b0b7c05642fb9e9e086c07e80d51c6a3a2c00d94e885d7049c6dd42e7815a3e3a172c18505be0b94a5d80ad21521404719815f25fe358a172d47f0e2a1b3c97f8501194d0b8e16d952285af0b6c05640459d0201147bf42d585ba548a168c00901fe035474080cf027228440048f631c563e0c00d82df0e0e1e4c165d2831f010b0e00d8e2a857b145c51942b7a31629b215ac01519e9002650880088567006c70342ad803638ba004c2ad00120ac62628b38855f006c7124269802a33b2004c2690012003c1e180cf027236b46d88dbf1b7a0b7c846838f0f264184a8542ada4ba0022134c00904d211941bc918100360064a4680ef1a8509a6004924d055a0024adf800f0786033c09c818505be145c1348705051e10047c742ad855a002400d8e270bb60de415781191eb626fc7ca42af851652d4a3f4269830a0b7c13442ada8ba0022134c51728c5098e89483f10f9d00265088008820f3dac9d18f8e801317640048379023100262ec80088113100410d80892b310026134800922520f0c2628262801344a45ae80d5098a0de431c8a89149e4794ae685ff0646041c00442699d0e3da415782691b760a2c15690790e0e1da4a8e94431eb10abe74382af1ed1020e149921f010653f2157c2690e0e1da414592b5039a073c10480fb0fd2453498783b70d0610941b086e6855b41e481f42ab89f62ad2154c3f1235d0a9e1ed950a823b0e1408e42a5876627e2128c36904a10a8e1558be285431dbc4ee429f81ce526a148c4f307490a262c48a4280471574011428586fa0462129c25311b909fe22a882084fb005465242779e96191c16f85170bb246d41f8911f00861234add42758c8e095457f80438976010a139c2df21b646ba134c1271e95099e00f800c84cb191c7ad4261898a098488f426381aa09869fa8bdb149610ca12fd3692ad2100410c953484bb0b348e04087810e079212ac0d704a9096e28091b484ab1484aed424f87e20f72126c5db23b202ccaf5424b86f25364077897e849309d49ec40df895a0a2c8f791f301be48b2038c0d700e1091e05c943106c20d9ca40911b27ed090e29b82332545001663c8004847f0ed41cf423d84024fda11dc2f1277d08e6385880f0f860fec08d904b236a4a8422185750a1213645a586f30dda184a0f1c1f1059a078a11ac3fb25ad010e2ec84c1008508ce0808569021500160cb800484630b3490942298aca1242110c6a51c1a1aaa10fc5d90f6508361f887df07b21ddc103420b87e20f64103d30f2236479205fc11f017d08168d0925e8407060ca6a41e3a7da435499a405987fa18e42eb82132a961dd43e481e300b20f220fdcd510d761be42ff41f985e24aec6e592f683131aec32282f12576382c35381890dd507d69f68e0d19010626322818883e71aec92c41e188020f22096c3fb0259059e850879502cd075e200890283ab12cc1499348835b0eec2ec913e834303ec3888377058e4d940e182230dbe45320b5c37901dd059e1468b23211905861bc8a1a8293006c714402d817a178a00bc017005a02f6324817a805b178c00bc017005a0524016837b002e06840b581610262059c05e897f03590686016801703420526a678eee802f00b400b8eef005a14e40a48f86802f00b40b58d5d017a38b47c4801729bd06b6a6f8f88834305ac0168db7017a29ec7c4416b805a3d9205ec02d1eae54340168d5d017a00b4a1f816a817b005c716402d817a533c01640e9819a01cc080402d805a386c01680e91dd602f41bd80e701de33941d6848708e63bd2074c02d017a19dc5ae8e6704f23ba205ed47f01d206840d680bd298614e4a2c868507e24a8438586fd0e0e4644407904d0ef612ac1f8808106f60f940ea810b28f5075610a90810c32185c0e6879d256232b20d6c1a103aa05347a894c30a72039c13c81ad1cf5) (ReplayFast.packedGroup 6 0x11c418ecdad2a9e36fa039c39501fa003c18e92af07e20c8ca61853907c601cc6008434864728fc190ccfb197a0b54676431d803e03f218dcced1b620c661d68470861b0a0c491430986120dec066800f061a0fc49509191075a33cc2548cf8861b0dec066800f032e028c8ed820900ca480c8ce430986f6080a173c2db05cd0c1e05b8dbe804b00941cc42fda3263d7217dcf83123a3e02172c2d5180e4642168c28318710af6008841a856f0adc67d4025804a023a15bc0131c690ac6254941e8557101410d91aa827b101409e42a59ab203bc67740f781ee27041e942778b9253b202dc28f00b508fe5ae849b037905ae11f8009035a05ac4bf943e847f00247a3414f8c72053c8f24203803e03320d6c00902d63d1c7ab837912fe1c2c38087d10eee17647c3806b1f160b74aa7949303ca024c7c241298252479205ac08d040646d2021c043016a2ce424d924d01bf574c713404382d63e040b580431dda09dc15281ad00120f1c11f8379055636d47158487051a037c74082a1093612fc23490b50fba1f941388f7f103e1e5433690f90ce21a7c7c142ab8e0e1da492f8f80854b09dc0b581ad1f0205ac7aa8e2b090e2ce424d952e84ef05ac7a241e1ab32431c0f0416b84ee0ac415582b104ee05ac15b801b0fc20a9215bcb3914da126c1f893731a810ac613b816b00120ac41ed8b3914da126c1f883c90f9a420c0c9846885630de42ec806b1ac105ae00483c702d509de00483c702d60024a6c8d5d04ee29b2155c3db0556318421b42ab9c6a121c59c8a6d09360fc491042a59a6e2c3c6b2429182c236ea0d5c395035509de38583db07e247aa131c06b1e95092e2438e32833f00248ed911f013a067caf5404380863d8c1318043049609dc59c8f8109363e0c1468b2084ef010c13ac1611efd098e0218f44849b10a4126424b808606b60048f7a808706b402180b4824f157c2b194c0808706b4021950300120de42ec8a6d07e23e1c7c2806b1f161f3c7c440d198b25142021c043035a02d60048f648087010c0d680091e8e3e2c022cf8900120f1c1258044808729b40218b39098e0eec5ae837901a2037405a40d1886617641bc806b0549010e0048b3914da17641dd88910b7e164421984ef0e21002602180d5098a002409380d1083a2c9c9ce839f0b920a4423d40d1824e09d47bf812701a20f0c13a8f6881a300240218a110786049c13a827701a213148ec82631e663ce479d828d0bb22d74a53912905563c42131c3c3024e09d45088009008613148ec8f8d1f263e542ec82628557285454b40d18012010c2628379032e03343e2919705760a641b18347067e028c04d92bf082a0342150c197019a1f148cb811f006e0a641a3809a84ef0f0c09382751422002402184c523b23f3c7d48fcd1f8e17645ae912907e206f43e78f0284eb284402180d5098a0024323876108f60a24954819702c908463e29197032b0aec9a88298824f0ac402141238032354a021c2e5024e3a1c0218123032a1c54a2141c985161a520cac2fd0247010c09185d906f2025474341238086048c14794b528fe510a091c0430bb20de404a8f4a8087048c0218f6a8247176400481230852476404b81948247010c0918e9f061a3ac474785d91d6a284475d8eb704ea0af47364123801228440e481230086284418685d9042209dc8079009042a487c805876504ea1ddc5b88eec84ef010c7b38211001217640218a1102460a4c10a921f20a21da43b2876703e24184403882304ee2aa40918211042a487c3b48043142255bc68e4277967229b424d83f1283e0f241ec83db23ae35ca108c0431ea1072621491d9032b130406741239e82010e004804323b213042148a11019f4c3c5e98c7e8087010c7448043024617641458f5d142206540678275001e0a820cac2d11f1d010e09185d9051a010c0e48a11032a09d410882151db108469728ee0832b00242ec8123008607245088307061a0a3414e8081050209dc7398edd05b6493c90d8b7d0f261e3c10886d10e9620ec0ca85171d910656a318195027e30a43484277851a4a4c73b82dd0d9e2df20e4c04302460a342ec829d1d4e28441838ead0d9e072413a8ea883933ab41848e6a8087048c14685d904ee07240678275001e010c150d5712abe41020e4c27702460c3409381c91f19010e2ec82750086002213bc1271eb5048e2ec812304ee09d47e642779e0a28447e8830d1f7600241508276824717640918e9714220c1c15582751d310aae746830d1d26284474e86cf0bb239a416d828105561f3c28b883f07e22e54830911f08de542c1c58b8c8247048c50882b7019e003c2ec8275051e557c7e742b78bb2048c5088307051e0c3414e8a3b05022df415b82fa861b52f400442fb9f721b3c7de42b794764a0c3c990612ade0adc3678f4e856f0f0c6838fb7056d010e94292a305f6126c0218569059a2cc494181832439048e14e81231f3d0c2614082df16f90c1e975821d223d048e7ce8a111f461b3c14785d904ea3be414082df02462df467e92eb16710c1614594e90e06082439b92730145072609c905303910bfe32492850a6e4a8c9a386c104410bee06b92850a6e4a8c0ac8569268d0bae00d94de85a3414cab18f3c85571b3c9a942a1803638f213ac0d704ea0022091c2df02464a0a130c6cf0a3d))) (q (ReplayFast.packedGroup 6 0x99a13ec0d51d0e191c0bd4261853e009c77a41e19d163e5c16b8ef680e70094039812d81ce3e12039c02500e602b2080c3191ef502b60738f5680e7039c7c58f891eca0b74013948d0036039c7c482dd004e526c0d78f46804f12cc1304025804a3d9c08080251eb201cc7c7802706fa178c0778d5f00323d24a6f8139015a0bfa013cf8f056a3e340568026820300947c88f591ece04046dc8f8f123a3d22080c02500e63d647c88f6706fa3e3c08080ef1abe0064aaf828d1e9104060128f8f072a0ad467a83ad0202009467a83ad056a3d640398f911ece04b423280eb1efa3e4416e826d2abe1c2c8ce910b07e22104104849f10c64634aa28692825b3e3c16e80fd001e1c1c3c9908d1e910406af7910a804f3bc4a6f8f48804b01cc01280270bc63d541be827d19d603bca3c812c81b70a340f083812135009e0128073004e3d7c7a88e7b01b63d541fd8bf51eb9036e73d83951eba12cc13082df1eb63b9c32382d4804f00940398f51004e0a047aa83fb1ebe0df406d81390f9e3d7206dcdaf07f6040406d8d5528f20a868368c148503009401380731eaa0fec7a88f5f06fa3d743e78139050203bc1508d5509360b2a140c27d19d5009e0128f5f1ea2009c6d78f3f1eba0876acc879b0279040692e8a3f19d5009e0128f5f1ea201cc0808ee705020b7c013410186a60402013c07306fa003400780251ebe3d7436782e5043a1084013430b89162d22013c3f125420e141c08f5b171a2e24245802685cb1b3c1be800d001e1c2c42094110d250096012822100e50b2e1ed923884430df418c8217801e0032107c649247a088423e4065819a019400f402580e600941078e810586085c7b187070f260b9409c82db05950b960568f7e842f3d8c7c195631e89083e0c780730bc6009410b835b05ca083c13342e58bc60d5a143ca790d25085e012807313ae04641438395042e0c2c16a4217872a085c16ac53508fa11fc27584d10b220f5a143c5350bc63a2c7b68f970e0e1e4c941828f09660b34a90952c84cf3a24ab18f4c842f191c1eb83f117ea3a1a012c33b042e3d8c10b80251b6a0864202807302ea0b9409c4025842e00947b1423386fa08cc23e4025842e009409c81af1e8909763238f7e804b085c039837d004a03bc12182039f063d1410a820284870df41214217804a085c039825d050e099c1ad82d506390a1e32485330ffa4dbc110c2210ace1aec9a342679eda3bdc1718dbe84bb00bc2f1853513ae09741438267063a36c2133c26706a90a1e7b582d51b79099e16e811884bb35946df8e35080a0864afb919d0e42097210bc025005e01cc08085e306b60d5c196820f8d9e0b743858707233a21043bd8793042a085c10795c50d261a3c0f2826f186e0c3c35c8287251d04661be81191ed1040629a8197183e4b7a012c02519e20eb408084711b69040601280731e8a3d8c10a81750272065c08082031f064a149518b31097a05cc056849884070b748398f8082030df40ba8203027101960cb919502020c5c03282f50682026a012c07304ce0c6c638802508160c846768ee91b623d041d68c1d16e10d7616e832185aa36b46de821520e50c6e1338321004a1a1418d4025804a3db41acc0171e8100961ab801719d23b940128dac86430c84133c5e304ce0d4c1ac835b9eda3d0420594e486b30d5c205870b233a1f0c10a8c7319d1099e1be826686af3d3c0d78ef686ab1014402435386fa14d407492de80e701cc1a7c2ad1f0a0cbc7c7433181de358a0c9c0ef1aa501ce0c980731ef60fec716801b04d901ce0c98f651eae01cc01794d91e8e005c10a954d1f1506d662c95548327064c1988e25090e3d74254834e83270cc40c987150631064e1fd80b703263d3c0da8f6c86a312a405b8e351b7e006c9db41938952064c1a7c469246e1f721a5c487052900de0cb8036866301cc1988f551eba00bca3c832e867b006419a403782120444090803712621322198c3310677003c00d80fd1c550cc61988339865e3e02198c331066b389c243870b0fca319c7b54331865e3d3400b82152a9a3e5a197c70b0f8612a49388329870a48b2039c073056a33d47c283ad221612a47c7407380e63d5c67583ad002a577c885407380e6497418cc3fb04db4a84052c38123d9027e7338ee904f23b92039c0730652027c18c80a519da32f467282db080a0b8cab48389220502961d680152542442c20284a91b79009610c840505c60b6cab4877520ae1c84012409f865e33cc77783ad06f600340078f6525420fdc20183f10e0e1e4c38087770e8e1bf438c910b189e314c16d8175289a082410b809f01463e240528183093e09b401a90a902822edc42a432f86f60034007832f19da33940ba821519d10cbe1bd800d001e2a1c25487010eee0cb47748f41002e2dc47b6432d8e021ddc7a694b11de901ce03983299ef60c9c67883ad07361efc8418469090e38aa193c4a91f0101ce0398326863333cc6db897f06310c9e1938f651e8e3a0c00b95631f150c9e193801719d239e451281ff1e950c9e1948a47064e0eb4196943d1cf90cb6a1e8e792a9e3a2a194d2af25fe0fc4280934f21263a22193d58b19a50c9600a8a3e8647065c93b91968613388c7a6848718cd01ce18480728643291c18d801728b233a41f88a3e8637291c190831b075a) (q (ReplayFast.packedGroup 6 0x510c7a641659d1207247a6415387f62fd403940cb804a0104034808502a601041be8025019604d41984153804a0104034808502a6014496491cd04120b340b280eb07f60f0c040846519f23d3462f83ad2882426c3dc87bd04720a0c38b88070272185c0cb92c1181e04220b2c3fb07861f3c8d588090272126c280819702ca11e20a9c041004a032c67c8d63075a0f6c95940cb87f60f0c1ca87cf027208440cb849b098646ac104918d244a026a042c3fb06fa3d3c0428cfb28821f0c0b38f96810b03bc09a8d6480d301a402080251ec602147b4406980d200940658f831e8a3a047c0828b04cd032e0128041026e02161be8647012a229c4eb851d0a4e03dc2df848b08f602140658c7b0cae4cf413d82bf06c217d417b85f903d905367a78e791e9a12cca514069804a01a409bcf9310b23d2a034c025008201a408ecf45023321647c040f9a96a0a347c040db817208f2052c7bb236a145c7cb91bb1d1501ce42c8e7880d303541be8647012a229c28e8527061603da02ec3f100d10106020834e80ab0ff4052404180aa01040738f6500ba0a040f0829e80bb01040738f891eca015401282af00e50156020802501ce3d947c4805d1f1601540738f891eca03ac039d48d00360b9a02ec0e700ba3e1a020c04100e63d9407c8f7b1b6e3d1c7c4821b080a036a07cc0f90203005c7a340f99eca3e246db8f8b043a3d1a039c041004a01cc07c88e9020236c47b5811d065d040608088e9004a047408c812d826e06fa091c4871af504066da88e9004a36f48d98139031236ea07cd50d002e048c00b832f1e9901ce02080731eda3dac25482aa80e7010403980f8814b02940df40f991d2040407c812d015a3e0208ec389071e0e4496e832723e903e67c183511f2d02b608e923480e701cc13c8f4d04fa3d3a039c041004a02b407c81eb004a080403940f99d163a240bf8e66815b009405680252a9201cc04fd2ff04020fa496485a926c101ce03981232b3a06ea039c073080a0cbc7a6821b20f24c1c37e828309360b5a039cdad2b3a36f2020c041004a3d947c48f47051a2164a5a94d880ab3a0c25994a304c23d1a020c02500aa01047b183fb05fa027c73e84ab283a01cc3de8f690272201c32282f12576082430c86cd2735027e7b183fb072a3dac25491b302720bc495d919504123d0429880612311010602a8025013e12ac2ee8139029a4aec10480f907f601049a7818b0d9a14046408f4a81f34aec10482f11e8a0a2c07c8a910f16060c1d383ad02260ba40ad815319e22bbc9dd414d80aa027c2ee81d5027104ce2438e34813f0154012809f02320fec0da8139257604cc10482351d1104ce1ca819705e24aec17491950b6a140429890910646126c15d87c482333e047a280b782ce1f0c3f29271070a319a04fc055004a046404f80b71f020fec2889091093608440da8138816f02dc7a2828d02ce209c158409f9f063d3c7cb84a902ce04ca02ac055013e3dac0cd8359104a0be204fc0550bba03ac0128395099e089c0a6809e80ab01547b5837b001a003c1974055804a02b40ca8017029a3b9400b837b00aa0c2471187db090e1cc483b8271094a3d2a02acf4d032633a402a908f061106561838f4d032a0bfc24d830f050604440d28a152bd24302187d46d2a6252d46b142ff86f600340079306832b3d341ca819705fe0c3c24d8111032a1f12187c19706f600341ca944921420e7499683f119f2028ca0d803685ff1f0417f946c860f0e54254959d1e9e05fc77283070fc60c22183c825283e0bfe1418197232e0c8caa4810909e214bc45f406989660a4c03491ba825b12a405b812c85fb3db47b580b71ec50be67b68f4105260ac2155cf41055636c213ec4ab04f9089e075829d11860094255944921421e5413782cd03de082411381cd0dca3d345298f4e85cf21647a342e58022356a16bc721237e044216ac35f06d208dc9b642cb99f636fc6b28f4f04360af2157cf891ef60a3c25983fb24ca308c3de87bf059a1f2c411866f0d9a3e1c32292150d590a067c58f891ef60fec5fa41d581d60a7414084ab055e3e0c7a783fb269e0754a998c22855f0a3c1ca80eb099e1b3c0138b83059a11d2140cf972b863e0213ed4a303362092133c4b3283e09860b38826846b39e411a8e8083c33e2c7c491431ef504060808dbc82ff145416f95b8825b0aac7a240ad815a3a0a08cce831d123a2c05b8e8082030c1c6da40ad9d12567473c406185060c8a012c02500c202b406b80d50232119409681012942493405e870b1ec61f0c9328f6a825b03541578e7b017a3d541fd82fc820304b40f082db02021c54a2b80bd0e1607c47c087d102fe4a520f0c0d7017a04e2096c0d508ca526c74492931cf1040614784b303c102b6012812d004a1f9c01280ad00c2039c7c48267051e12cc080948b04c23bba080c0e700363e1c080805d80ba56a2133c0e71f12526c9498f4684c30b6c0f0c51f1846184486b407387f644ea030c02500e6035c06a806102333d647b382ad1de20b9c742406180c23d7c06a8e7b1ea2035c77382df004e3d72030c0d703c23db4774924d0e161f440308f6300ba04620f0c0d501ae078400d8715056638d417c802683c3035406b81e108160984133827d004e0c647c0427d9d02450c744426781ae102c06a827d004e) (ReplayFast.packedGroup 6 0x46f2034c03700a6019403483c703d64fac100801e80d3019401b8069017e145492e95511c4a0b8c6bd40bf9dce36646728e1b0816086482c4069856e3bdc6df82e31ebd0196029803700ca3d9471382691dd202fcabe8f6280cb01a4029803700ca02fcaf9813905be033492e80cb01d21c0ca1d917b090209dc54f40cd82d63dea05fc41d20aa0a24af4406580a6019405f81ad1ef502fe034803700ca04e416f95f324ba009c05f81531c4a4064675406580a610741e38064817f02f4a718f5480b7016c09f406980a63db415b8069078e03fc07c801e80d33db401b8ef71ebe53bca728f4e80b703945404053804e3dc401b8eeb1ef23d8416f8e290a2a036a01bc03700b601a403982d5008655242ec8a6d07762ce40298419081a1ec435a84ef0c9617b42f981db06ea09ec2fc865e80e752f4021406980b600dc0138f79004e3dc47b08e2900d23dbc2888f4327c21f7c3e59509285e4da46ac8db3003a02e410092c9039216d405f8e7e80d3009c7b88f611c52039c2438f4304f239fc0178d5900d222dc84193e10a020332034d5092a9200bc1bd93bf02160b34280852f2166421407b86af04e23dd4079865f09d6084202dd25d00d200dc02d8f6d02fe3d942888f41225e126c7b58211202a39f202dc07300d200dc0b580cb01f2144408393e900b604d2083c511199e4f843ef883b239a0b348d88cf880b701a40398037019603e408391cd059a4b24104820102d6016c8398164820f4734166820102d614445ae81bd0936131c8cc86d304964f7430240f99e9e52d41468f968197007c04fc379078e003202dce231cf2016c7a6407380d200dc0138e291ef23dc428893e10fbe1f2c41d942f1ab2473416680ca80d3497401b806900e63d8c1e3809f01d303e47a2409f803e03fa039c03700e63d04a5e8db10436027ca5e8db1003e047473e814b020d01ce01b94bd00e6027e39785b7013d01ce01b94bd003e047407480731b6e3d1c9d18e8281d333a465e93a319a501ce01b94bd003e047407483f100e60b2a074c037297a007c08e90c10a0201cc074411d81a64faa074ce351aca4f8484188b680e701cc7a68dbd020e3a22039c0e900e6016c46190791c4503a66bd805b1b0901a601b80271c523d847b88f6f00d23d0c07480cd804e3dc407383d521824fbc21a859925fe307a034c0271c523dc401b837b1ec23d0c13c8e7f019a007c03480e98a024f843f281671eed01a61bd80e907a900de0138037023a01a40078269056e01840b585110192460409182dd27a20712091ce25002633aa08ec3c3008638a47b08f791ee20d2c7a94069806e01a409e817f02d60474288812302f505fe7b28f6d2a8e36c20bdd3e91b5d04f60348037027a3d947138f6d2a2e33b209ec16b027a14440a98e251e7e4f843ee881f02f639ec80a8f5c82f72d740de8f5d0936541a0a9c2952a9e05362438e22827b05ac7af8e351e9e121cab8922d047e3a2a091c51105ba0a5438d8122823b3d7c6df8707078e1c2c37e877b0fa21c8412f4069804e01a47bc4037804e00dc00780bd029203f41e3924c817b3dbc7158043002633c2030ce29002633ba01bc027006e018408e80bd1eca389c09bc4870e161f94632411d817a3d447b28c43187e389c7b68ced1e8236c410a870b01ce23443f2880f2a4607440e993e105a60b6437d85010d1a45140ec843f0c2902f605e835d1b7e3d3c1028f96817b069c79f40619ec23de47a98f4329ba36ca01bc0371eaa080c7b14037806e10745368037083a01847b280e700cb03fc957801e80c300dc1e3803701fe4b3400f403786f604c40138f611ef23dc47a98f43017a09e416e82151cfe033403090d7050600da030cf711ec209e473f8f791ea60b741bd80650a5e01843b140dba7c21f7c41d80cba3623dda05ecf611ea63d0cab195ca80d33d847a9954f1e85009e0348027055901a60138068814b21647c740699e9200947c788591ecd009e0208465004a009c0388069078604e418c800f00360294a46947f249a49740fe945d03ae036c0bc40a580820884034c041004e1924034801b014a05ec71540a58036178c7154069804e01040128069014a02f47b140a5817a0472034c041004e178c7b18041004a178c08e405d840207aa013c05d00360104232806901ae52349268e351c360b7c013871480d30174007804106fa003202ec04100d2035c06a805d078604e41fd80a480bb010403480cb1eda3d8c23294a11e8204dc02e8f6a81970104034802501aa032a09bd0c1025b11dc0bd40cb8dfa1c1c40f814d295a025642c8e8880d301041be802500d202540658db10542355c09680ef19d904b61fd83ad28824b743de83d9100e4b2410082092afd032e04a8069004a032c09681359b5a52d41468dbc819704b409a8d2c812b01a404a8db11eda3d047b59579027902560348025012a4b248e68341046e095cad7817f1f0502560348025019605fc0c48153004a01041be8137012a229c280818b1ac63bd416f90ad1c65062e367821d1dca0b7c1434153804a054c0204189804a01a46d688591b7905fe6da8f45043a3e020a9c37d13ae02547a5821d1f25032e7a7808590b23e5a034c04106fa009403483fb010a3db409a8d5701de4b24676820928821ef4403918f1ed5021603480250082021406581531d12)))) (q (q (ReplayFast.packedGroup 6 0xc40a083fd002e034409c92bb04124b5c7c940318282005c7bf401182d2009a000c49b0506000438b87012186029c0088397006a00cc0e38113021e022a008c2830022000438b80a7057a02340e381832bae00c2077c0ef0e0d05ae7a580271eb601647bf41418282009c1bd80130c96038a0a0cf93002605020b4c0591eb905067bf8f87123e3e52044c91d1eed018e17d8f54802700240a080631ea602247bb80091e8605a40098609051a2164a5a8019036505a60048f608113002403181411ea602247a18f771ec20a34a5a8a551ab207d47b9408980c600247b78f791e863ddc7b0808902cb3dcc004815f8bae0a147ba415386fa19240a7406382a6191c0a0814b02be3e4c323802700c63da46b0801910b1018e31c91cd040255cc031415f84ca054e09a8026829f038c013414b804e0df47a5864701c50506065837d0282192407141418bae0a147b48f4b1f2a24747c941298b8a176c094814e827b3a0c09dc0091cfd04de1708068826b0df40714129a4822d74094411d80aa0ce2085c7c3104e042a01cc81f0071045617893ec821712a49fe803924e1041e3a4907121060b7c28a91b904de0b440a0410580120f1a080c00900bd03e60118f8c81ef008c67a40f580460ad2079c16119ed03be1728cf081d3008c71740698a2e01a2072c0271ee5036e0138f6e8197002405fc027002502d60118f588157008c7b340a980463df204fc5131aa212045c2846b07b21f7ca929334811f1b0c64d407180463e42037d499079501a615483dc80cb0f6c21b405f819a3d92020c0411ee1016e0118f8480a712cc8c992172a59011e05c801d008d004e0098f72808b12ccacb87a6806f056c2e3815480471824009c027004600247b080131b66052402940138046002401380131e86005c7b78e291ec201140a4805b1ea601c4775837d288639fc7ba80d501de35641078501006e0b34310405b80120df4ab88e7f01aa03bc12195c11dd50116013802300123d8403080451b66014e0298f42808b008c004802700c23d84009805b001201847b08f43042a05d4ab88eeb233a39fc29b92048047008c02f804300de004a011c05f0026009c7148f710292039c0328023008a36cc20094c51dd6096c0fc4045804e3d847a19365008a007405c92cf047901167149365090e35641ed8b8528863bac11d8e7e8047009c7b081491ea63d0c0118db3040a3dda011c0270026017c7b081491ea63d0cab88e7f004600743d780450922554c1f694c0808b35447ba4023804e004c0328f6102923d4c7148f711e8655c473f8215090e35641ed8b851dd63dd40cb80271ee2039c6a88045059a0bb486b937d050605540119196808b191402240659ede005c7a1405f8026017c03480651eca33b41348db101ce023c7a881811ec632a42008ee905e202d4a65408f81ce1c2c37e87010fa21c843bb81811ec632a412f8ee880cb01a402f8013011e019492e829102d60f0c65493e9027214041e381f8811f01a402f801300ca023c92e8daf1e7e41e414681aa811f49740478ce9197a081467c408f8e0e1bf43bd880d0e420a4420082192a46488c04782bd059e02ac0548401280e07dc3bf863680cb017c00985d900ca01be00b81611e9501a602f801300d201ae0b08f6880d3017c034801300d60f0c04f83790bb2058454f80bf0272144c89f8b8508d60ecc1ec87df0f9653d41f8911f018601bc00f8af501fe2264082809c817f4b3c065406980be0de4009816900d2017c009809f017e3b9c0918f3f002e087c7aa40bf8026017c04f806900d60f0c09c85d906f2531c85294b104c5027e08080cc80d71764a57806480d3004c342813100d2310c61f8ced04d23d447a082150e0e46743b4877b2bea073484081d103a60cac18087a480d3004c02f837900d2286c7ad4069a4ba1764a5780cd013e1764a57806506f201ac7a582152ae200ac8ce82311d0d01961bc806b1efd017e00980271ec23dc4030805f1b663d0c00b821b1ede32a420093e929d23bac28095cb03f207647a9405f804e3d847b8806119de38a46248c450026017c7a180171ede01947759555287250ec1fa83ff2886216424184851e1901960ef80811c521a1409882f1257608240328e7f2b96065c17491cd277d019614581150ec607343c587690ece129c39c907101ea0924135405f804e3d847b880611ea63d0c10a81752ae23bac383919d1cfe1da416681cd232a0a0c2809561232d01760ff8f74808b009c7b880e7232a14c419181f31ee9004e009802700123de47b08149008a016e7a98f430012437a022c00905ba3d0c10a804521ad014e83c8045851a3dda01bd42f0e9a4222009c03700a60de400980451eca389c7b68ee90a2a039c9f080ef210622dc6ab404580a6016c02e805f00ca01147a3406585be564c6bd8e23043604ec3b1405f80b638d47a7805f0036021202fcf4f1ebe4a4c7cb405d80a601cc009405b80a6004c01b8eef1c36006c09b4013806e004c7b28e271eda09a477485152aa1004e0328053006e004c09c80cd00ba497402d925d1b6a55f46bd405b9952016c715405d856e36fc6548f828027019401b80691c5a3e2c6798db71dde004c16f82e30e061c047ab87490e3a017c02e8d5c80bf004c0af80a7211254a402f405b85be145438587070e061f943c9874900b6) (q (ReplayFast.packedGroup 6 0x19620c6c00b023e0ae4086418b8b9e196c18f865683130b1c164804683070df41bc84cf053a062c0c1818b06fa0a74741837d06f2133c0c4418b9d120df414e8379099e06340c58f76831b0df47c4418b8956265c1458f6a831339fc2548b6b132d060e1be83790526265c25984ad1ee1060601485eb286105fe05c8933194105ee0bd817d85760ae4023417b867e00742e381c3062a513a0bcc0b9062605ac56f88a9038505ae16082bf008d05a61a383490135057674282791f09054e2408d512bd9053e2eb8cd116aa14fa0a4c22303de017e8a6834500bd05060118f48827f125409a40ed932e22cc0768906826b133caf6856113dd04ce31c8d51296e14140d082010df1049e00b80b51ea90246a1385270121048e0179230809b3d740138f5b0bae0a147ab828d016a3d7c01385110952175c236804d0fb902d605a80f5024e3d747ab817d0245049e0a980b481eb009c0a980f5024e009c0008143040251fa093c8591f2503d6000814304020f0c11592bb02723544240947f287650fa05ac0b500bb03d405f80f500020f0c0a1822b04024aec6ac813907b629547b8805d170903d6011800100ea03d205acf53016a224c7ad40f5878603940218f8f01ea2162091c039004d017e02f942a823b1714000804319f600247c591d90936005438587e5026611a208dc32f07120e4423940df84564fe406f8423284e24eca5240dfa732108ca13822b02861a842fd862a80df02e400e851705c201ba055c0ab022600247b280010b8a4764021849b04d2037a08bc5c50012016a089c1131ec1045600a80190549044e7b480270026493419a8f6481df3e0401cc4a918ce11cc8fa80390fb901be465815d027e2a643a481f10f9a01ba060d1b70e161c1c1f887d10ef603bc10340a18a8600bc050853a80c708b4454405584aa191c02a81970a560c2c0f480c10ae1014e149870700c6014a087c135017d016614180588217108ca0b41038b6a028a045d05701160c3499640a1817210ac081405787b648b4385958b023612a43e887b723d6028402b839281f3191c84b40ef87b2013a034c2e10eee1f2c41d8068819f31fc0678a670b2616bc0c640cd890e2e12064c09b032e50c2061c05f085d02f6383877b0e16210416e8511049e46da05bc00908521bbc8ec800503824e4a056c4871556013a002c19706f21bbc2148004814f30cc11440a581ae14dc52a820e8113022486040918846033a046c1070e05022e82b904d124e5102044c52f019d0216145907480c71da4925405fa61e165c8a640598412312a02ac0d3046500fe00480cc80670024126402f803a049a009c647026900060098001005e36dc1be86470012053c6d940318332070a017c001005e36cc0bc8d7b090e1c0c8418c671b7900be0008291072a00046df80231af606e42438db5224a1f948f480431979004e6dd8001802600bc0008f7100b6171402f402f800200bc7a1837900463d2401880dd1e9500c601780011e86008c7a485c51e8a388c7a7851128ba5542017c001006200bc02a803f1ea60524019403f802e3dbc0a48213007d015671480551ec23ddc24e828d23fe387a02acf791ea602247b04033802e3dbc38587e51aa21204a1d846b1dd6140408a402f806200cc017802300aa1c347ac4055802e008c7be8213055a00fe380919d28aa1f2c0f1402f806600bc0118f67055a029201ec5110e021c2c3e587e5079600d61c59124805f00cc000803500463df40178f66806b00cc01a8023055900d638587e5004601c45878e2e806700c44498033006a17147b180431f020a34a5a828d01de51b201ac0330b8a010c92e85db2aca02147b6403386f200c406e8001006617147aa8f831ec602f4a6e40338b8a176c01a8139008600cc15b81232a824294a6340358b8a010c019800f04d20adc09180c9137e4602019c7070e161da43bd87e5006a44949b18033032100d67af8f6d24be3e5a018c0011eea00c400b8f7f0062005c009803500862a7c92e943b0e1604e43f2846b0a0200f407381f8807b1c2c3f28469093611ac2808017287604e495d820905e21bf439085db01ce056c0c19141012100d601880170086497438387691eb63da492f8f92806300047ba80311f2a004c54f9125246a1f941f8870b14da4972018c0311efd00be0d8802f0b8a3e44073818f29b900be7bc94dd01ce006400a8d59005e33ba018c0011eea171407c4001802600c40008f47006a005c7bd80270d76016431c86011eae08040fd81a0806b3d1c7b28f8b1f12247446240338426524a000c00100233d34a2e832e800300c4000803307fa00d46a8848123ea12a4008403587fa00d461391b4806b0f0c2808513022a04e2019c0331c6a006c02a403387fa02b2000c001002e047400b82c2800300c400080331ec6009c2eb837b01863d447b5863902164284852910123f6073c0f895cf0fd100ce031802706f6175c31c8033169a0fa497f92af0d8a045c280858b07e207a42f69093077e3e5c7ae81c529b900ce01380330e16042c1818f96806751c40dd891d28f100060008f63004e0cf40198d568003000405b8f808003009c00080338c7256ba000d59d01ce009c0db8e890376358c383870b28da51241418001093633e49f5810d007a00fc07d403180263e1c7a580310282005c0b540319ed2) (ReplayFast.packedGroup 6 0x9d2015c001005602d47a88c05004e01ac7b0402b802a039c00080ab0e0e1da43c9802f02c2176407f802b03561404146908d039a0b341048215232a00cc7c6402f802a1c1c3bd86fd000200bc6a886bb09022c2c28093ed059a07940f381f1042a04bc072402f802a3dd41d6808b287a3a1a008c02f004e29540088f46805f3d0c2ec8f4306f2098a014d4b7014e354200ed2671e9a12cc885400d87b6422c38f82a6801700740068029032a1824086837d06f201440108001010202e4834800b1cf2133c14e856113c2265c441844101621c9c428802f141e18745e08a04805f0cdc85f828f1e81002e0ca8029000241a4116822501720274086837d0b9e0dec2e5801d23b6011c0d28121023e070c4a2800b0c4a459c2fb845900fe062c0f495ed005e27cc3528efc801700040ca802920d208b41128047023e070c4a281210172027457381a523b6064c086800b003a299c036893d006207a40bb940f1ffa513a018c22d044a070c35f894506fa173c1bd85b908ae14f424891f906da094c32e4029800201240148031024200dc047819503260434005801d017210ac20b809b034605fc0f4802f00961b9c036893d222a3ff49ba82f280db01fc0c78f4a8097012401480310242065420b842b03d200bc1bc837d0992023c05c809b034605fc04080370c1204342e5801d0c4e459c03f818f2bda06444ad89ef10fe27f44c985750482199c32a404986f6172c014806d011e0654304810d06fa0de40288021099e0a742b0895f0092020405c804a80930de41be8561099e39e42e58dad030a22ec483403786f6172c014806d011e04341be837906c200dc73c8ca11b5a06a40c140378052047c018cbbf0016011c9d68ab48053023c0ca8193021a0df4005837906f6172c01480c7018a02e413f842f187a16b4059858b0b2e1244018836102c600dc08f8bbe806f1a141be8379027e0a742b0867d132e280450789ef14121384151403186fa002c1bc8037022239e4095856101d900a6014808f032a18240868051004200c4040809b23ce0674024829700970df41bc84cf0ac2220c4cb8241015e0ccc3c3872680930df42e7816b0312049409f94612a7500c60478195021a0df4005837b003a00c41af836106c609ec02483450dbe11d2024c37906f630f41be800b0b96189c229842f0b5a4d5c059858b092200dc088818080630de41bd8c3d011e06540c9801d006201dc03d807902e6012453b914c8093012c162804880f7172c22783ed0bf60a6c313407786f20dec61e800b0b9601dc03d8173089e441414d842f0c4e4d5c084816280630de41bd8c3d011e06542e5801d0b8601ec03b86d302e2165c49681c28053023c0ca800b06f20dec2e5801d0132030c050815b02b24d5c0b880c9187a10bc9d4844f00960124014807b058a096401840c980160264050815902e605c42e58195011e056c9ab80c310de04341be801d00a2020420b91e7033a07a4a30895b2bda048c03d812503860964064412582d6062409a41238c12173c2a289670bee18f49f181c2814302640618131011e06541be837b003a0144091809b0142051c34288c900ee01e42fe816d12d5048e2c580990186023c086837d06f20dec00e8c3d220a10bc03c85b92aa614ec0a9895a8187002c1bc837b018e02e413f842f0b16056a04cc08f032a064c086837d06f20dec2e582cd28ba026406380b9085e30f42d680b30b1612444af896312b6119c8ce8f9a8133023c00e8193032a048c1bc837b0b96026c61e809902e6030c03d81250c4e0d1453b804b00920b141b8412595064532061c37906f6026c22780c28133002c04c8154824704c41bc837b0b96014413f9357068605440a2886f00ee01e44b188c9062a113c2a782f5085e0204084862712ce1a6497a831112d504262e78a830bee1a9204cc37900f2026c882408f83260074047837906f60d3413f80990b321e0c3aa842e811f0434a2e81950326002c1bc837b0b96023c06380c5017208bc21783410b1606340ad806c811f0654047842b0001023e0c9800b06f20dec00e808f187a4ea402580290a1e4eb4088408f83320654311810d06fa002c1bd8417044a08b4091857102f2028404781c302d60422047c5cf011d0426a30800b024a06240be810882f351840c9810d0016056c0b1817902f60bbc09281890213042409a41238b6e048a0ccc1950c3e00740cc83ed00f228c42ff4199832a00741bd837906fa064c086945d0b9601b4128818d033208b430f85710a7a4d04a30819b00ee28c4300419b86fa173c1bd85fd0b863ff495593e31dfa06420cccc25085e16e422792e8831b187c10483f10016172c215838d1b5a142c3e3818c8303060409a4195821a05020c9c10d02825224000413f86fa0de409f413586fa173c1bc865b026906461be95ed092a27ca0c6c1111cf1060e0c284cf06fa0de42b0890682d3009c7a1410d8156000405c818306fa0de41bd8047023e04840b4810d15f606347bd8f6f1f0212a41468996831b065c1bd85cb00da0df40c680b501a23e241758e2c831b0dec2e5806d06fa150caf9899b051a03447c4410d86fa002c1bc809d0222164426440478172002c0238aef03224eac086818d02d305a414c4191834a2efc04e418f8b9e062c122407f86fa173c24a9553092215942b3807f27e6))) (q (q (ReplayFast.packedGroup 6 0x175c055800124ba1bf400880bd023a0054ac5808b1d15003600383c30156009c00a8043003a0b7416d8139004633d4015800c803b001c013801506f2015c00f82150039007e8ce8006803b02ac013801506f2015c3819071211a3e3a00cc1df000d004e1bc8056800f001c00e80130002009c00a8073000e007407b801380260024014800101be0064678800b2906046200cc0290096007c0004013801200047b28ced02864fe406f800b062a3d8c6ab801907b6125c7b48139180a004a00ec007003a00540008075008d007600080270456009cac08324800f3cfc00e8015000e014c01b401d8036001e003800100463d642eb8639003a00548ec84291eb60e34312931301e100760118f59003a389424380391eb900760048f56802b3d0c7ba8009002a3de401683c3003a3d4c0558f71002200c200ac009002a00747a9802d1ee202ac0b780bf0bae02f200ac0091e8600bc1e1801d1ea63dc4055800b19de3dd400a8f79005600c604f8138802b00240058cef002a3dc401785112aa238a2017cf43005b3dbc0168001001202ac00b8f7905ba3dc413c8e7f1eee0a343b18209042a24ec072402d803a3d4a00fd3f90456017a00ec01d003e000200ecf6100123dc401481df007a02d40008d591eee3de41ed8065093645fc02782110f9a016c7754013829219f44a3400d823a3e42004c01300120074000400980120144013800d005a0df4017800b00ae00c412e80e28063009c13683f100b900be013800d005a0df401880192b2a1c1c3e187d110821dec3c980e30bae191c7ca802f1efd00c61be80e30c8e3582004c009022500be000813721f2524c02c8138805b1924004810e803b00b404880ca802700240af80be801b0154009802f0092005c006800906fa3d4c0008f79003a0394a1385351dd601ac01840258002509c0124049802601240174045808a0002024c017001a00040488024805f004c017800d000200940168090808b234c01240138012004c7a1806300260024005806100260114024805480c70154022801300c60126024800902c9018e004816e808b004c004800d1ea5004e02880550296004c006802514aa3e5400680250bae0a2c16e90f90ec602143c687930f1e08240e79057103e41843bb8045010e3e02009c013004d015609d800d004a004c7434051801a002479f80371ea50036000800d00da009a006c0090002003400fd489017d00361be80290002119402880091ab205bc7b081df016a3de405f9443027a018c0a181f11c520f0c006801f027201547ba405180a2009c000806da7f208ac0364051801200f67b7803d2b060002023c03d01d200a40ef80a9004602fc7b3803f090e02d403891250fca059c7c7403d800252f405f402980a23d2c01e80291e9d00f6a2e804700a200f47a24047808e3d1a036c5d7012e017a023c06d06fa011a036c00902d1000e001808c80d7000c08a405580060152031c00323a5017600180ce80b7000c08340578006085a029c00301f901460288f4700120004ac1816880a3119400080df02810136a2c8088809703d402e4049aae202aa019d4df015500c698280aa803b558c055400b8006002a00dc0ff0007039c001801d0066002401880011ec23dac9268052800700cc00480bf0002000c09694268007000c00e80330012006c7a9804d1ea9006e00e803301ae04e40008009017e00c414593f9028608ac166831500361a1417b834301460fc41398f6f18463e0200dc01d0066002405f800127f20b34018828b295a09bc04287c10f1a073c40f801d0066002405f8031051629542eb8f79008a3e5a001c01b0f26000c383401b8066035c00e801b1c36493c7194003803a00c4145878d0f1e41343bb81cb039e000401980d7006203ac001925d048e51fa00dc01d0066000400480bf01ae00c452a801b260a024409c401d9c463d0401980d70012007405f8ce9009229547a7404980023b9401880eb05be01247a2810b284e24046a9404985be0004070851707e242b46a9806f20d208ac79f401d806600bc1d68021005e0074018404781f23d2a019cf65006203ac06c8f470516004402d8f8b006609bc3c6904d103e020c7c4403380020b3416e93f91ead00c6073948d0092039c01980d500360a7c7b2805b020a3dc47c494df1eae00c4023404981ce00cc06a8f46806300c402040478066034c09c80d501ce3dec0008e2d1eca03d49fc81432be60b3418a90ad05ee35741b080630346040c05c83f112fe46d201bcf55009a3d42019c2b31cf200cc04a8e7c806739e414f8e7b030e39f2018c0df000100be0048f42805304cc0a040118022005c0148101017e00040178017005229542eb8639180a3d947c48127051a3e1c6a895a90a0a52dc00581f10aca1e1461990511c12055a017c029002e00bc52a8f7b000233cc0808f71075a18e47c38d51296e0f6488e86ff0e2203ec1f8867d27660772017c0170052040405280408053005c0158029005e010c67c402f805200ac67c802f00523e4a017c0e7001600bc01481ba805f3544240802f01ce002c01480171f02015c6b1402f9eee00a601480bf002e00ac0b0804319ed00a631c811b01ce00ac2328017005e00c40148f748063000400b8043016d00be00580f319dd00ae00b802b005e3dbc06d8f7f1aa21204077402f802e) (ReplayFast.packedGroup 4 0xf6ca6c80ab007e0104aca870723da1f443bd83f1001e3bbc004800700224c3c3078f8a801f001ca2b809302e9002e00480070156001401f80150082002c4bf8cf3064a0fc4007930f002208240ba8eee801f001c00480ab000a00fc00a8f7b0002002c4bf87010dfa33cc02085d71f160b74ab68e832abe022c0348c0c800b006408b8015008a00240038117008202ac00b8f8b05ba0004a6c956d1d0601f449d4003800a000400194bd002a009c006c4230099001600280a9000a003400a811b1f0100362eb80010006006c02186ef0852067c05b80bb0076019c8f24003800a000c00a800d02363e0400c8009000e009c2eb80ab0002005c01284232732157c29f858d0c5a08240ba800f00a5003600c8007015604e400b80251dee140416e90871de9000e00380ab000604e400b85c51dee3bc416e821520e63bd2001c009000e02ac006801700a617140078003035e0572001c379000e02ac16d94e500063e42006c00706f2001402b80331f0100161e1801f003a00341e180ab000200840098023002a1bbc021842900360c146698197000a476c63c80670251008e194910a8027004c38480148043008492e800b28fd00860038001001a126c8ec8015023600440608f96803b0f0c00e801f81a204e2001c057000500760038021001a)) (q (ReplayFast.packedGroup 2 0x2c7a280111e9e05047a38e23029a02b491a80050415002e00080030015000600180011dca00240038f470a26388c0a094c5019a08349f040019e8a00641bd8001297a3d2c00a8169004a4e6406e86390012157c0a7400b800252f40068168800b1dec83087e3006a013a001c003001200147bd800b1aba) (ReplayFast.packedGroup 0 0x2400380030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44945 : (runProg 6 (evenMask 217) (s44945,get4 s44945 0) p44945).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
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
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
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
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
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
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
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
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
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
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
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
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [63] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 58] [15] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 58] [63] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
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
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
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
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h34 h50 h67 h69 h74 h82 h83 h89 h98 h116 h117 h118 h123
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u50 (R u49 (R u34 Z2525 34) 49) 50)
  have u54 := (R u50 (R u49 (R u34 Z2528 34) 49) 50)
  have u58 := (R u50 (R u49 (R u34 Z2530 34) 49) 50)
  have u18 := (R u50 (R u49 (R u34 Z2532 34) 49) 50)
  have good : Claims4 f s44945 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3763,(R Z7701 u89 89),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u118 Z1131 118),Z4676,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1993,(R Z6198 u74 74),Z1993,Z1993⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),(R Z7168 u123 123),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩⟩,⟨⟨Z300,Z4026,Z300,Z300⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z4915,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨Z2136,(R Z6502 u89 89),Z2136,Z2136⟩,⟨(R u116 Z3098 116),(R (R Z7312 u18 18) u82 82),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z548,Z4226,Z548,Z548⟩,⟨(R u32 Z1521 32),Z5122,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2295,(R Z6809 u83 83),Z2295,Z2295⟩,⟨Z3321,(R Z7419 u83 83),Z3321,Z3321⟩⟩,⟨⟨(R Z723 u74 74),Z4458,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u50 (R u34 Z1724 34) 50),Z5687,(R u50 (R u34 Z1724 34) 50),(R u50 (R u34 Z1724 34) 50)⟩,⟨(R u48 Z2408 48),(R (R Z7050 u58 58) u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3530,(R (R (R Z7544 u18 18) u82 82) u123 123),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z141,Z3854,(R Z7774 u123 123),Z141⟩,⟨Z1177,Z4726,Z1177,Z1177⟩,⟨Z2018,(R (R Z6293 u18 18) u82 82),Z2018,Z2018⟩,⟨Z2831,(R Z7198 u74 74),Z2831,Z2831⟩⟩,⟨⟨(R Z351 u67 67),Z4070,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R (R (R Z1412 u83 83) u89 89) u123 123),Z4934,(R (R (R Z1412 u83 83) u89 89) u123 123),(R (R (R Z1412 u83 83) u89 89) u123 123)⟩,⟨Z2198,(R Z6622 u123 123),Z2198,Z2198⟩,⟨Z3147,Z7334,Z3147,Z3147⟩⟩,⟨⟨Z600,Z4282,Z600,Z600⟩,⟨(R u96 Z1559 96),Z5184,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2328,(R Z6854 u123 123),Z2328,Z2328⟩,⟨Z3384,Z7454,Z3384,Z3384⟩⟩,⟨⟨Z766,Z4506,Z766,Z766⟩,⟨(R Z1814 u67 67),Z5966,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u48 Z2460 48),Z7073,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3595,(R (R Z7576 u83 83) u123 123),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z184,Z3872,(R Z7850 u58 58),Z184⟩,⟨(R u32 Z1209 32),Z4751,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2039 48),(R (R (R Z6358 u18 18) u82 82) u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u118 (R u116 Z2878 116) 118),(R (R Z7227 u74 74) u89 89),(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩⟩,⟨⟨Z386,Z4124,Z386,Z386⟩,⟨(R u96 Z1451 96),Z4996,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2226,Z6736,Z2226,Z2226⟩,⟨(R u118 Z3192 118),(R Z7367 u58 58),(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4346,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1600 96),Z5258,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2345,(R Z6916 u74 74),Z2345,Z2345⟩,⟨Z3434,(R (R (R (R Z7490 u18 18) u82 82) u83 83) u89 89),Z3434,Z3434⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4562,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1866 u98 98),Z6038,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u112 Z2482 112),(R (R Z7096 u83 83) u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3649,(R (R Z7615 u58 58) u83 83),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3976,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u96 Z1245 96),Z4817,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2076 112),(R (R (R Z6394 u18 18) u82 82) u123 123),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3005,(R (R Z7288 u74 74) u123 123),Z3005,Z3005⟩⟩,⟨⟨Z476,Z4182,Z476,Z476⟩,⟨Z1486,Z5065,Z1486,Z1486⟩,⟨(R u48 Z2254 48),(R Z6777 u123 123),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3253,(R Z7396 u58 58),Z3253,Z3253⟩⟩,⟨⟨Z678,Z4402,Z678,Z678⟩,⟨(R u96 Z1644 96),Z5330,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2377 112),(R (R (R Z6956 u18 18) u58 58) u82 82),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3467,(R (R (R Z7513 u18 18) u82 82) u89 89),Z3467,Z3467⟩⟩,⟨⟨Z1044,Z4628,Z1044,Z1044⟩,⟨(R u118 Z1953 118),(R (R Z6114 u18 18) u82 82),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u116 Z2663 116),(R Z7120 u89 89),(R u116 Z2663 116),(R u116 Z2663 116)⟩,⟨Z3703,Z7659,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3822,(R Z7708 u89 89),(R u65 Z31 65)⟩,⟨Z1148,Z4684,Z1148,Z1148⟩,⟨Z2001,(R (R Z6221 u58 58) u74 74),Z2001,Z2001⟩,⟨Z2787,(R (R Z7175 u74 74) u83 83),Z2787,Z2787⟩⟩,⟨⟨Z320,Z4038,Z320,Z320⟩,⟨Z1371,Z4921,Z1371,Z1371⟩,⟨(R Z2159 u58 58),(R (R Z6526 u89 89) u123 123),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3109,(R (R (R Z7318 u18 18) u82 82) u123 123),Z3109,Z3109⟩⟩,⟨⟨(R Z559 u67 67),Z4234,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1531 32),Z5142,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2304,(R (R Z6815 u58 58) u83 83),Z2304,Z2304⟩,⟨Z3326,Z7425,Z3326,Z3326⟩⟩,⟨⟨Z739,Z4474,Z739,Z739⟩,⟨(R u50 (R u34 Z1728 34) 50),Z5724,(R u50 (R u34 Z1728 34) 50),(R u50 (R u34 Z1728 34) 50)⟩,⟨(R u112 Z2428 112),Z7056,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3540,(R (R (R Z7550 u18 18) u82 82) u123 123),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z158,Z3858,(R Z7792 u123 123),Z158⟩,⟨Z1189,Z4735,Z1189,Z1189⟩,⟨Z2022,Z6314,Z2022,Z2022⟩,⟨(R Z2836 u117 117),(R (R (R Z7206 u18 18) u74 74) u82 82),(R Z2836 u117 117),(R Z2836 u117 117)⟩⟩,⟨⟨Z359,Z4082,Z359,Z359⟩,⟨(R u32 Z1419 32),Z4957,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2203,Z6649,Z2203,Z2203⟩,⟨(R Z3155 u117 117),(R Z7340 u58 58),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z613 u74 74),Z4298,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨Z1572,Z5211,Z1572,Z1572⟩,⟨Z2333,Z6880,Z2333,Z2333⟩,⟨Z3394,Z7467,Z3394,Z3394⟩⟩,⟨⟨Z771,Z4522,Z771,Z771⟩,⟨(R u34 Z1819 34),(R Z5978 u83 83),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u48 Z2469 48),(R Z7080 u123 123),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3616,(R (R (R Z7585 u58 58) u83 83) u89 89),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3876,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u32 Z1216 32),Z4760,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2047 48),(R (R Z6367 u18 18) u82 82),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2936 113),(R (R Z7244 u74 74) u89 89),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z398,Z4136,Z398,Z398⟩,⟨(R u96 Z1458 96),Z5004,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2236 u123 123),Z6741,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3203,Z7373,Z3203,Z3203⟩⟩,⟨⟨Z650,Z4362,Z650,Z650⟩,⟨(R u96 Z1604 96),Z5264,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2349 48),(R Z6930 u123 123),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3446,(R (R (R Z7497 u18 18) u82 82) u83 83),Z3446,Z3446⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4578,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z6048 u18 18) u82 82),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2512 113),(R Z7103 u83 83),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3663,(R (R Z7628 u83 83) u123 123),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z286,Z3986,Z286,Z286⟩,⟨(R (R Z1275 u9 9) u17 17),Z4861,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6414 u83 83),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7294 u83 83),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R Z484 u9 9),Z4196,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1500,Z5070,Z1500,Z1500⟩,⟨(R u48 Z2261 48),(R (R (R Z6793 u18 18) u82 82) u83 83),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3261,(R (R (R Z7400 u18 18) u82 82) u89 89),Z3261,Z3261⟩⟩,⟨⟨Z693,Z4410,Z693,Z693⟩,⟨(R u96 Z1649 96),Z5416,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2387 112),(R (R Z6969 u83 83) u123 123),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3505,(R (R (R (R Z7519 u18 18) u58 58) u82 82) u89 89),Z3505,Z3505⟩⟩,⟨⟨Z1070,Z4642,Z1070,Z1070⟩,⟨(R u118 Z1960 118),Z6138,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u116 Z2673 116),Z7138,(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3715,(R Z7665 u123 123),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3826,(R Z7714 u89 89),(R u1 Z36 1)⟩,⟨Z1159,Z4694,Z1159,Z1159⟩,⟨Z2007,(R (R Z6238 u18 18) u82 82),Z2007,Z2007⟩,⟨Z2807,(R Z7180 u74 74),Z2807,Z2807⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4052,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1377,Z4926,Z1377,Z1377⟩,⟨(R (R Z2184 u74 74) u98 98),Z6574,(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7323 u83 83),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z564 u67 67),Z4250,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1535 32),Z5146,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2312,Z6825,Z2312,Z2312⟩,⟨Z3335,(R Z7431 u58 58),Z3335,Z3335⟩⟩,⟨⟨Z747,Z4486,Z747,Z747⟩,⟨(R u50 (R u34 Z1732 34) 50),Z5744,(R u50 (R u34 Z1732 34) 50),(R u50 (R u34 Z1732 34) 50)⟩,⟨(R u112 Z2432 112),Z7061,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3559,(R (R Z7563 u18 18) u82 82),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3862,(R Z7801 u123 123),(R Z162 u3 3)⟩,⟨(R Z1196 u83 83),Z4740,(R Z1196 u83 83),(R Z1196 u83 83)⟩,⟨Z2026,(R Z6338 u58 58),Z2026,Z2026⟩,⟨(R (R Z2861 u52 52) u54 54),(R (R (R (R Z7212 u18 18) u58 58) u74 74) u82 82),(R (R Z2861 u52 52) u54 54),(R (R Z2861 u52 52) u54 54)⟩⟩,⟨⟨Z375,Z4098,Z375,Z375⟩,⟨(R u32 Z1426 32),Z4961,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2208,(R (R Z6717 u18 18) u82 82),Z2208,Z2208⟩,⟨(R (R Z3179 u54 54) u58 58),(R Z7345 u89 89),(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩⟩,⟨⟨Z618,Z4314,Z618,Z618⟩,⟨(R u32 Z1576 32),Z5217,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2337,(R Z6898 u58 58),Z2337,Z2337⟩,⟨Z3412,Z7473,Z3412,Z3412⟩⟩,⟨⟨Z775,Z4536,Z775,Z775⟩,⟨(R Z1843 u52 52),Z5994,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2474 112),(R (R (R Z7084 u18 18) u82 82) u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3620,(R Z7601 u83 83),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z247,Z3880,Z247,Z247⟩,⟨(R u96 Z1229 96),Z4773,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2061 112),(R (R Z6374 u18 18) u82 82),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2985,(R Z7261 u74 74),Z2985,Z2985⟩⟩,⟨⟨Z405,Z4150,Z405,Z405⟩,⟨Z1473,Z5015,Z1473,Z1473⟩,⟨(R Z2240 u123 123),Z6764,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3223,Z7379,Z3223,Z3223⟩⟩,⟨⟨Z660,Z4378,Z660,Z660⟩,⟨(R u96 Z1608 96),Z5271,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2359 48),Z6945,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3452,(R (R (R Z7501 u18 18) u82 82) u89 89),Z3452,Z3452⟩⟩,⟨⟨Z995,Z4598,Z995,Z995⟩,⟨(R Z1919 u69 69),Z6070,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u113 Z2519 113),(R Z7107 u89 89),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3670,(R (R Z7632 u83 83) u123 123),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z290,Z3998,Z290,Z290⟩,⟨Z1307,Z4904,Z1307,Z1307⟩,⟨Z2116,(R Z6446 u83 83),Z2116,Z2116⟩,⟨Z3052,Z7300,Z3052,Z3052⟩⟩,⟨⟨Z522,Z4206,Z522,Z522⟩,⟨Z1512,Z5078,Z1512,Z1512⟩,⟨(R u112 Z2275 112),(R (R Z6798 u18 18) u82 82),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7407 u18 18) u82 82),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z705,Z4426,Z705,Z705⟩,⟨(R u96 Z1653 96),Z5459,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2399,(R (R Z6990 u89 89) u123 123),Z2399,Z2399⟩,⟨Z3512,(R (R Z7532 u18 18) u82 82),Z3512,Z3512⟩⟩,⟨⟨Z1095,Z4654,Z1095,Z1095⟩,⟨Z1977,(R Z6174 u74 74),Z1977,Z1977⟩,⟨(R u116 (R Z2677 u114 114) 116),Z7148,(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩,⟨Z3733,(R Z7671 u123 123),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3830,(R Z7729 u89 89),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1164,Z4710,Z1164,Z1164⟩,⟨Z2014,Z6259,Z2014,Z2014⟩,⟨(R (R Z2813 u51 51) u53 53),(R (R Z7186 u74 74) u123 123),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z346,Z4062,Z346,Z346⟩,⟨(R (R (R Z1408 u83 83) u89 89) u123 123),Z4930,(R (R (R Z1408 u83 83) u89 89) u123 123),(R (R (R Z1408 u83 83) u89 89) u123 123)⟩,⟨(R (R Z2188 u74 74) u98 98),Z6598,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨Z3135,(R (R Z7329 u58 58) u83 83),Z3135,Z3135⟩⟩,⟨⟨Z588,Z4266,Z588,Z588⟩,⟨(R u96 Z1549 96),Z5163,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2316,(R Z6835 u89 89),Z2316,Z2316⟩,⟨Z3352,(R (R Z7441 u58 58) u89 89),Z3352,Z3352⟩⟩,⟨⟨Z762,Z4494,Z762,Z762⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5853,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2436 112),(R (R Z7068 u18 18) u82 82),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3566,(R Z7570 u83 83),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z179,Z3868,(R (R Z7830 u58 58) u123 123),Z179⟩,⟨(R Z1200 u83 83),Z4744,(R Z1200 u83 83),(R Z1200 u83 83)⟩,⟨Z2030,(R (R (R Z6350 u18 18) u82 82) u83 83),Z2030,Z2030⟩,⟨(R u118 (R u116 Z2867 116) 118),(R (R Z7223 u74 74) u83 83),(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩⟩,⟨⟨Z380,Z4110,Z380,Z380⟩,⟨(R u96 Z1444 96),Z4971,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2214,Z6732,Z2214,Z2214⟩,⟨(R (R Z3184 u54 54) u58 58),(R (R Z7351 u89 89) u123 123),(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨Z634,Z4330,Z634,Z634⟩,⟨(R u32 Z1580 32),Z5236,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2341,(R (R Z6904 u74 74) u83 83),Z2341,Z2341⟩,⟨Z3428,(R (R Z7486 u58 58) u123 123),Z3428,Z3428⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4550,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1853,(R Z6022 u123 123),Z1853,Z1853⟩,⟨(R u112 Z2478 112),(R (R Z7091 u18 18) u82 82),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3642,(R Z7608 u83 83),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z263,Z3884,Z263,Z263⟩,⟨(R u96 Z1238 96),Z4779,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2070 112),(R (R (R Z6390 u18 18) u58 58) u82 82),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2994 u114 114),(R Z7274 u74 74),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4166,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z1481,Z5060,Z1481,Z1481⟩,⟨(R u48 Z2247 48),(R Z6768 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3235,(R Z7392 u58 58),Z3235,Z3235⟩⟩,⟨⟨(R Z669 u69 69),Z4394,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u32 Z1637 32),Z5303,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2363 48),(R (R Z6950 u18 18) u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3460,(R (R Z7508 u18 18) u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u116 Z1034 116),Z4614,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1924,(R Z6094 u123 123),Z1924,Z1924⟩,⟨(R u116 (R u113 Z2604 113) 116),(R Z7115 u58 58),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,⟨Z3684,(R (R Z7640 u58 58) u89 89),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4014,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1333 u18 18) u58 58),Z4910,(R (R Z1333 u18 18) u58 58),(R (R Z1333 u18 18) u58 58)⟩,⟨Z2131,Z6466,Z2131,Z2131⟩,⟨(R (R Z3078 u52 52) u58 58),(R (R (R Z7307 u18 18) u82 82) u83 83),(R (R Z3078 u52 52) u58 58),(R (R Z3078 u52 52) u58 58)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4216,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R Z1517 u89 89),Z5100,(R Z1517 u89 89),(R Z1517 u89 89)⟩,⟨(R u112 Z2285 112),(R (R (R Z6804 u18 18) u82 82) u123 123),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7411 u83 83),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z718 u74 74),Z4442,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5654,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2404 48),(R (R Z7034 u58 58) u123 123),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3522,(R (R Z7538 u18 18) u82 82),Z3522,Z3522⟩⟩,⟨⟨Z1124,Z4666,Z1124,Z1124⟩,⟨Z1988,(R Z6185 u74 74),Z1988,Z1988⟩,⟨(R u118 Z2775 118),(R Z7155 u58 58),(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z3759,(R (R Z7685 u58 58) u123 123),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3764,(R (R Z7702 u58 58) u89 89),(R u65 Z21 65)⟩,⟨(R u118 Z1137 118),Z4678,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1994,(R Z6201 u74 74),Z1994,Z1994⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),Z7169,(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩⟩,⟨⟨Z308,Z4028,Z308,Z308⟩,⟨Z1360,Z4916,Z1360,Z1360⟩,⟨Z2140,(R Z6506 u89 89),Z2140,Z2140⟩,⟨(R Z3101 u123 123),(R (R Z7313 u18 18) u82 82),(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨Z550,Z4228,Z550,Z550⟩,⟨(R u32 Z1522 32),Z5132,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2300,(R Z6810 u83 83),Z2300,Z2300⟩,⟨Z3323,(R (R Z7420 u58 58) u83 83),Z3323,Z3323⟩⟩,⟨⟨Z724,Z4462,Z724,Z724⟩,⟨(R u34 Z1725 34),Z5697,(R u34 Z1725 34),(R u34 Z1725 34)⟩,⟨(R u48 Z2409 48),Z7053,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3531,(R (R Z7545 u18 18) u82 82),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z153,Z3855,Z7775,Z153⟩,⟨Z1178,Z4730,Z1178,Z1178⟩,⟨Z2019,(R (R Z6294 u18 18) u82 82),Z2019,Z2019⟩,⟨Z2833,(R (R (R (R Z7202 u18 18) u74 74) u82 82) u83 83),Z2833,Z2833⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4074,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1413,Z4935,Z1413,Z1413⟩,⟨Z2199,(R Z6641 u58 58),Z2199,Z2199⟩,⟨Z3150,Z7335,Z3150,Z3150⟩⟩,⟨⟨Z601,Z4286,Z601,Z601⟩,⟨(R u96 Z1560 96),Z5185,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2329,Z6855,Z2329,Z2329⟩,⟨Z3385,(R Z7459 u123 123),Z3385,Z3385⟩⟩,⟨⟨Z767,Z4510,Z767,Z767⟩,⟨(R Z1815 u67 67),Z5970,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u48 Z2462 48),Z7074,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3613,(R Z7577 u83 83),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z185,Z3873,(R Z7851 u123 123),Z185⟩,⟨(R u32 Z1210 32),Z4754,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2041 48),(R (R (R Z6359 u18 18) u82 82) u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u118 (R u116 Z2879 116) 118),(R Z7234 u74 74),(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩⟩,⟨⟨Z389,Z4126,Z389,Z389⟩,⟨(R u96 Z1452 96),Z4997,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2228,(R Z6737 u89 89),Z2228,Z2228⟩,⟨(R u118 Z3193 118),(R Z7368 u123 123),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z645,Z4350,Z645,Z645⟩,⟨(R u96 Z1601 96),Z5259,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2346,(R (R Z6918 u18 18) u82 82),Z2346,Z2346⟩,⟨Z3437,(R (R (R Z7492 u18 18) u82 82) u83 83),Z3437,Z3437⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4566,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1871,Z6039,Z1871,Z1871⟩,⟨(R u112 Z2483 112),(R Z7098 u83 83),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3651,(R (R Z7616 u83 83) u123 123),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3978,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u96 Z1247 96),Z4839,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2079,(R (R (R Z6395 u18 18) u82 82) u123 123),Z2079,Z2079⟩,⟨Z3006,(R (R (R Z7290 u58 58) u74 74) u123 123),Z3006,Z3006⟩⟩,⟨⟨Z477,Z4186,Z477,Z477⟩,⟨Z1488,Z5066,Z1488,Z1488⟩,⟨(R u48 Z2255 48),Z6778,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3258 u123 123),(R Z7397 u123 123),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z679,Z4404,Z679,Z679⟩,⟨(R u96 Z1645 96),Z5342,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2378 112),(R (R (R Z6957 u18 18) u82 82) u123 123),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3500,(R (R (R Z7514 u18 18) u82 82) u89 89),Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4630,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1954,Z6122,Z1954,Z1954⟩,⟨(R u116 Z2664 116),(R Z7124 u89 89),(R u116 Z2664 116),(R u116 Z2664 116)⟩,⟨Z3704,Z7660,Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3823,(R (R Z7709 u58 58) u89 89),(R u65 Z32 65)⟩,⟨Z1149,Z4686,Z1149,Z1149⟩,⟨Z2002,(R (R Z6226 u74 74) u123 123),Z2002,Z2002⟩,⟨Z2795,(R Z7176 u74 74),Z2795,Z2795⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4042,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1374,Z4922,Z1374,Z1374⟩,⟨Z2165,(R Z6530 u89 89),Z2165,Z2165⟩,⟨Z3115,(R (R Z7319 u18 18) u82 82),Z3115,Z3115⟩⟩,⟨⟨(R Z560 u67 67),Z4238,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1532 32),Z5143,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2305,(R (R Z6816 u83 83) u123 123),Z2305,Z2305⟩,⟨Z3327,Z7426,Z3327,Z3327⟩⟩,⟨⟨Z740,Z4478,Z740,Z740⟩,⟨(R u50 (R u34 Z1729 34) 50),Z5733,(R u50 (R u34 Z1729 34) 50),(R u50 (R u34 Z1729 34) 50)⟩,⟨(R u112 Z2429 112),(R Z7057 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3543,(R (R Z7551 u18 18) u82 82),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z159,Z3859,(R (R Z7794 u58 58) u123 123),Z159⟩,⟨Z1190,Z4736,Z1190,Z1190⟩,⟨Z2023,Z6318,Z2023,Z2023⟩,⟨(R Z2837 u117 117),(R (R (R Z7207 u18 18) u74 74) u82 82),(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨Z360,Z4086,Z360,Z360⟩,⟨(R u32 Z1420 32),Z4958,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2204,Z6650,Z2204,Z2204⟩,⟨(R Z3156 u117 117),(R Z7341 u123 123),(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z614 u74 74),Z4302,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1573 32),Z5212,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2334,(R Z6883 u123 123),Z2334,Z2334⟩,⟨Z3395,Z7470,Z3395,Z3395⟩⟩,⟨⟨Z772,Z4526,Z772,Z772⟩,⟨(R u34 Z1820 34),Z5982,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u48 Z2471 48),Z7081,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3617,(R (R (R Z7586 u83 83) u89 89) u123 123),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3877,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u32 Z1218 32),Z4763,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2048 48),(R (R Z6369 u18 18) u82 82),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z2942 u89 89) u123 123),(R (R (R Z7245 u58 58) u74 74) u89 89),(R (R Z2942 u89 89) u123 123),(R (R Z2942 u89 89) u123 123)⟩⟩,⟨⟨Z401,Z4138,Z401,Z401⟩,⟨Z1463,Z5005,Z1463,Z1463⟩,⟨Z2237,Z6744,Z2237,Z2237⟩,⟨Z3207,(R Z7374 u58 58),Z3207,Z3207⟩⟩,⟨⟨Z651,Z4366,Z651,Z651⟩,⟨(R u96 Z1605 96),Z5265,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2350 48),(R (R Z6932 u18 18) u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3447,(R (R (R (R Z7498 u18 18) u58 58) u82 82) u83 83),Z3447,Z3447⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4582,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6050 u83 83),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2513 113),(R (R Z7104 u58 58) u83 83),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3665,(R Z7629 u83 83),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z287,Z3990,Z287,Z287⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4862,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6422 u83 83),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7295,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z512,Z4198,Z512,Z512⟩,⟨Z1501,Z5071,Z1501,Z1501⟩,⟨(R u112 Z2269 112),(R (R Z6794 u18 18) u82 82),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3262 u123 123),(R (R Z7402 u18 18) u82 82),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨Z694,Z4416,Z694,Z694⟩,⟨(R u96 Z1650 96),Z5422,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2388 112),(R Z6971 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3506,(R (R (R (R Z7520 u18 18) u82 82) u89 89) u123 123),Z3506,Z3506⟩⟩,⟨⟨(R (R Z1091 u69 69) u117 117),Z4646,(R (R Z1091 u69 69) u117 117),(R (R Z1091 u69 69) u117 117)⟩,⟨(R u118 Z1966 118),Z6142,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u116 Z2674 116),Z7141,(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3716,Z7666,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3827,(R (R Z7716 u89 89) u123 123),(R u1 Z37 1)⟩,⟨Z1160,Z4698,Z1160,Z1160⟩,⟨Z2009,(R Z6242 u83 83),Z2009,Z2009⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z7181 u74 74),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z334,Z4054,Z334,Z334⟩,⟨Z1380,Z4927,Z1380,Z1380⟩,⟨(R Z2185 u74 74),Z6586,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7324 u83 83),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z565,Z4254,Z565,Z565⟩,⟨(R u96 Z1546 96),Z5147,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2313,(R Z6827 u123 123),Z2313,Z2313⟩,⟨Z3337,Z7433,Z3337,Z3337⟩⟩,⟨⟨Z748,Z4488,Z748,Z748⟩,⟨(R u34 (R Z1734 u33 33) 34),Z5745,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u112 Z2433 112),Z7064,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3560,(R (R (R (R Z7564 u18 18) u58 58) u82 82) u123 123),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3863,(R Z7813 u123 123),(R Z163 u3 3)⟩,⟨(R Z1197 u83 83),Z4741,(R Z1197 u83 83),(R Z1197 u83 83)⟩,⟨Z2027,(R Z6342 u123 123),Z2027,Z2027⟩,⟨(R (R Z2862 u52 52) u54 54),(R (R (R (R Z7213 u18 18) u74 74) u82 82) u123 123),(R (R Z2862 u52 52) u54 54),(R (R Z2862 u52 52) u54 54)⟩⟩,⟨⟨Z377,Z4100,Z377,Z377⟩,⟨(R u32 Z1430 32),Z4968,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2209,(R Z6718 u83 83),Z2209,Z2209⟩,⟨(R (R Z3180 u54 54) u58 58),(R Z7346 u89 89),(R (R Z3180 u54 54) u58 58),(R (R Z3180 u54 54) u58 58)⟩⟩,⟨⟨Z621,Z4318,Z621,Z621⟩,⟨(R u32 Z1577 32),Z5225,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2338,(R Z6899 u123 123),Z2338,Z2338⟩,⟨Z3417,(R Z7483 u58 58),Z3417,Z3417⟩⟩,⟨⟨Z777,Z4538,Z777,Z777⟩,⟨(R u116 Z1850 116),Z5998,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u112 Z2475 112),(R (R Z7086 u18 18) u82 82),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3632,(R (R Z7603 u83 83) u123 123),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z259,Z3881,Z259,Z259⟩,⟨(R u96 Z1232 96),Z4774,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2064 112),(R (R Z6375 u18 18) u82 82),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2988,(R (R Z7262 u58 58) u74 74),Z2988,Z2988⟩⟩,⟨⟨(R u65 Z443 65),Z4154,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1475,Z5045,Z1475,Z1475⟩,⟨(R Z2241 u123 123),(R (R Z6765 u18 18) u82 82),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3228,(R Z7380 u58 58),Z3228,Z3228⟩⟩,⟨⟨(R Z665 u69 69),Z4382,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1624,Z5277,Z1624,Z1624⟩,⟨(R u48 Z2360 48),(R (R (R Z6946 u18 18) u82 82) u83 83),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3454,(R (R Z7503 u18 18) u82 82),Z3454,Z3454⟩⟩,⟨⟨Z997,Z4602,Z997,Z997⟩,⟨(R (R Z1920 u69 69) u117 117),Z6074,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u113 Z2520 113),Z7110,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3672,(R Z7634 u89 89),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z291,Z4002,Z291,Z291⟩,⟨Z1310,Z4905,Z1310,Z1310⟩,⟨Z2122,(R Z6450 u89 89),Z2122,Z2122⟩,⟨(R (R Z3074 u52 52) u58 58),Z7303,(R (R Z3074 u52 52) u58 58),(R (R Z3074 u52 52) u58 58)⟩⟩,⟨⟨Z531,Z4210,Z531,Z531⟩,⟨(R Z1513 u89 89),Z5083,(R Z1513 u89 89),(R Z1513 u89 89)⟩,⟨(R u112 Z2279 112),(R (R Z6799 u18 18) u82 82),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z7408 u18 18) u58 58) u82 82),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z706,Z4430,Z706,Z706⟩,⟨(R u96 Z1654 96),Z5492,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2401,(R Z6991 u89 89),Z2401,Z2401⟩,⟨Z3515,(R (R Z7535 u18 18) u82 82),Z3515,Z3515⟩⟩,⟨⟨(R (R Z1117 u18 18) u54 54),Z4656,(R (R Z1117 u18 18) u54 54),(R (R Z1117 u18 18) u54 54)⟩,⟨Z1978,(R (R (R Z6177 u18 18) u74 74) u82 82),Z1978,Z1978⟩,⟨(R u116 (R Z2678 u114 114) 116),(R Z7150 u123 123),(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩,⟨Z3735,Z7672,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3831,(R (R (R Z7730 u58 58) u89 89) u123 123),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1167,Z4714,Z1167,Z1167⟩,⟨Z2015,Z6266,Z2015,Z2015⟩,⟨Z2821,(R (R (R Z7188 u18 18) u74 74) u82 82),Z2821,Z2821⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4064,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R (R Z1409 u89 89) u123 123),Z4931,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨Z2189,Z6602,Z2189,Z2189⟩,⟨Z3137,(R (R Z7330 u83 83) u123 123),Z3137,Z3137⟩⟩,⟨⟨Z590,Z4270,Z590,Z590⟩,⟨(R u96 Z1556 96),Z5173,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2319,(R (R Z6837 u89 89) u123 123),Z2319,Z2319⟩,⟨Z3372,(R (R Z7442 u89 89) u123 123),Z3372,Z3372⟩⟩,⟨⟨Z763,Z4496,Z763,Z763⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5955,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2437 112),(R Z7069 u83 83),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3572,(R Z7571 u83 83),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z180,Z3869,(R Z7831 u58 58),Z180⟩,⟨Z1201,Z4745,Z1201,Z1201⟩,⟨(R u48 Z2032 48),(R (R Z6353 u18 18) u82 82),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u118 Z2869 118),(R (R (R Z7224 u58 58) u74 74) u83 83),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z382,Z4114,Z382,Z382⟩,⟨(R u96 Z1445 96),Z4972,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2217,Z6733,Z2217,Z2217⟩,⟨(R u118 Z3189 118),(R Z7352 u89 89),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4334,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1581 32),Z5242,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2342,(R (R Z6906 u74 74) u89 89),Z2342,Z2342⟩,⟨Z3430,(R Z7487 u58 58),Z3430,Z3430⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4554,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u116 Z1854 116),Z6026,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u112 Z2479 112),(R (R (R Z7092 u18 18) u58 58) u82 82),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3644,(R (R Z7610 u83 83) u123 123),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z267,Z3885,Z267,Z267⟩,⟨(R u96 Z1241 96),Z4785,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2071 112),(R (R (R Z6391 u18 18) u58 58) u82 82),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2996 u114 114),(R (R Z7275 u58 58) u74 74),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z471,Z4170,Z471,Z471⟩,⟨Z1483,Z5062,Z1483,Z1483⟩,⟨(R u48 Z2248 48),Z6770,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3236,(R Z7393 u123 123),Z3236,Z3236⟩⟩,⟨⟨(R Z670 u69 69),Z4396,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u32 Z1639 32),Z5304,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2364 48),(R (R Z6951 u18 18) u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3463,(R (R (R Z7509 u18 18) u58 58) u82 82),Z3463,Z3463⟩⟩,⟨⟨(R u116 Z1035 116),Z4618,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u34 Z1931 34),Z6098,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u113 Z2613 113),(R Z7116 u123 123),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3697,(R (R Z7641 u89 89) u123 123),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4018,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z4911,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨Z2133,(R Z6482 u58 58),Z2133,Z2133⟩,⟨(R u116 Z3092 116),(R (R Z7308 u18 18) u82 82),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z541,Z4218,Z541,Z541⟩,⟨(R Z1518 u89 89),Z5106,(R Z1518 u89 89),(R Z1518 u89 89)⟩,⟨(R u112 Z2286 112),(R (R Z6805 u18 18) u82 82),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3317,(R (R Z7412 u83 83) u89 89),Z3317,Z3317⟩⟩,⟨⟨(R Z719 u74 74),Z4446,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5658,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2405 48),(R (R (R Z7039 u18 18) u74 74) u82 82),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3524,(R (R Z7539 u18 18) u82 82),Z3524,Z3524⟩⟩,⟨⟨(R u118 Z1125 118),Z4670,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1989,(R Z6186 u74 74),Z1989,Z1989⟩,⟨(R u118 Z2776 118),(R Z7156 u123 123),(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z3760,(R Z7686 u58 58),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3820,(R (R Z7703 u89 89) u123 123),(R u65 Z22 65)⟩,⟨(R u118 Z1141 118),Z4680,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1996,(R Z6202 u74 74),Z1996,Z1996⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),(R Z7172 u123 123),(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩⟩,⟨⟨Z309,Z4030,Z309,Z309⟩,⟨Z1362,Z4917,Z1362,Z1362⟩,⟨Z2143,(R (R Z6522 u58 58) u89 89),Z2143,Z2143⟩,⟨Z3105,(R (R Z7316 u18 18) u82 82),Z3105,Z3105⟩⟩,⟨⟨Z551,Z4230,Z551,Z551⟩,⟨(R u32 Z1523 32),Z5139,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2302,(R Z6811 u83 83),Z2302,Z2302⟩,⟨Z3324,(R (R Z7421 u83 83) u123 123),Z3324,Z3324⟩⟩,⟨⟨Z735,Z4466,Z735,Z735⟩,⟨(R u50 (R u34 Z1726 34) 50),Z5712,(R u50 (R u34 Z1726 34) 50),(R u50 (R u34 Z1726 34) 50)⟩,⟨(R u48 Z2410 48),(R (R Z7054 u18 18) u82 82),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3534,(R (R Z7548 u18 18) u82 82),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z154,Z3856,(R Z7780 u123 123),Z154⟩,⟨Z1184,Z4733,Z1184,Z1184⟩,⟨Z2020,Z6302,Z2020,Z2020⟩,⟨(R Z2834 u117 117),(R (R (R Z7203 u18 18) u74 74) u82 82),(R Z2834 u117 117),(R Z2834 u117 117)⟩⟩,⟨⟨Z353,Z4078,Z353,Z353⟩,⟨(R u32 Z1414 32),Z4938,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2200,(R Z6642 u58 58),Z2200,Z2200⟩,⟨(R Z3152 u117 117),Z7336,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z611,Z4290,Z611,Z611⟩,⟨(R u96 Z1561 96),Z5186,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2330,Z6859,Z2330,Z2330⟩,⟨Z3388,Z7460,Z3388,Z3388⟩⟩,⟨⟨Z768,Z4514,Z768,Z768⟩,⟨(R Z1817 u67 67),(R (R Z5974 u18 18) u82 82),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u48 Z2464 48),Z7075,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3614,(R (R Z7579 u83 83) u89 89),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z187,Z3874,(R (R Z7852 u58 58) u123 123),Z187⟩,⟨(R u32 Z1212 32),Z4757,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2044 48),(R (R Z6365 u18 18) u82 82),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2924 113),(R (R Z7235 u58 58) u74 74),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z391,Z4130,Z391,Z391⟩,⟨(R u96 Z1456 96),Z5002,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2230,Z6739,Z2230,Z2230⟩,⟨(R u118 Z3201 118),Z7369,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z647,Z4354,Z647,Z647⟩,⟨(R u96 Z1602 96),Z5261,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2347,Z6923,Z2347,Z2347⟩,⟨Z3439,(R (R (R Z7493 u18 18) u82 82) u83 83),Z3439,Z3439⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4570,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1873,Z6042,Z1873,Z1873⟩,⟨(R u112 Z2485 112),(R Z7099 u83 83),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3656,(R Z7617 u83 83),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z284,Z3982,Z284,Z284⟩,⟨Z1250,Z4843,Z1250,Z1250⟩,⟨Z2083,(R (R Z6397 u18 18) u82 82),Z2083,Z2083⟩,⟨Z3009,(R (R Z7291 u58 58) u74 74),Z3009,Z3009⟩⟩,⟨⟨Z478,Z4190,Z478,Z478⟩,⟨Z1489,Z5068,Z1489,Z1489⟩,⟨(R u48 Z2259 48),(R (R Z6779 u18 18) u82 82),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3259 u123 123),(R (R (R Z7398 u18 18) u82 82) u83 83),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z680,Z4406,Z680,Z680⟩,⟨(R u96 Z1646 96),Z5353,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2385 112),(R (R Z6958 u18 18) u82 82),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3501,(R (R (R Z7515 u18 18) u82 82) u89 89),Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4634,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u118 Z1958 118),(R Z6126 u89 89),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u116 Z2671 116),(R (R Z7125 u58 58) u89 89),(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3706,Z7663,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3824,(R (R Z7710 u89 89) u123 123),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1151,Z4690,Z1151,Z1151⟩,⟨Z2004,(R Z6230 u74 74),Z2004,Z2004⟩,⟨Z2796,(R (R Z7177 u74 74) u89 89),Z2796,Z2796⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4046,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1375,Z4923,Z1375,Z1375⟩,⟨Z2168,Z6569,Z2168,Z2168⟩,⟨Z3121,(R Z7320 u83 83),Z3121,Z3121⟩⟩,⟨⟨(R Z562 u67 67),Z4242,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1533 32),Z5144,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2307,(R Z6817 u83 83),Z2307,Z2307⟩,⟨Z3328,Z7427,Z3328,Z3328⟩⟩,⟨⟨Z745,Z4482,Z745,Z745⟩,⟨(R u34 Z1730 34),Z5737,(R u34 Z1730 34),(R u34 Z1730 34)⟩,⟨(R u112 Z2430 112),Z7059,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3555,(R (R (R Z7561 u18 18) u58 58) u82 82),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z160,Z3860,(R Z7796 u123 123),Z160⟩,⟨Z1194,Z4737,Z1194,Z1194⟩,⟨Z2024,Z6322,Z2024,Z2024⟩,⟨(R Z2839 u117 117),(R (R (R Z7208 u18 18) u74 74) u82 82),(R Z2839 u117 117),(R Z2839 u117 117)⟩⟩,⟨⟨Z366,Z4090,Z366,Z366⟩,⟨(R u32 Z1424 32),Z4959,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2205,(R (R Z6702 u58 58) u123 123),Z2205,Z2205⟩,⟨(R Z3157 u117 117),Z7342,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨Z616,Z4306,Z616,Z616⟩,⟨(R u32 Z1574 32),Z5213,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2335,(R (R Z6887 u18 18) u82 82),Z2335,Z2335⟩,⟨Z3397,(R Z7471 u58 58),Z3397,Z3397⟩⟩,⟨⟨Z773,Z4530,Z773,Z773⟩,⟨(R u34 Z1822 34),(R Z5986 u89 89),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u112 Z2472 112),(R (R (R Z7082 u18 18) u82 82) u83 83),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3618,(R Z7597 u83 83),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3878,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u32 Z1219 32),Z4769,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2050 48),(R (R Z6370 u18 18) u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2973,(R (R (R Z7246 u74 74) u89 89) u123 123),Z2973,Z2973⟩⟩,⟨⟨Z403,Z4142,Z403,Z403⟩,⟨Z1466,Z5006,Z1466,Z1466⟩,⟨(R Z2238 u123 123),Z6747,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3211,(R Z7375 u123 123),Z3211,Z3211⟩⟩,⟨⟨Z654,Z4370,Z654,Z654⟩,⟨(R u96 Z1606 96),Z5266,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2351 48),(R Z6935 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3449,(R (R (R (R Z7499 u18 18) u82 82) u83 83) u123 123),Z3449,Z3449⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4586,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6054,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2514 113),(R (R Z7105 u83 83) u123 123),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3666,(R (R (R Z7630 u58 58) u83 83) u123 123),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z288,Z3994,Z288,Z288⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4863,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6434 u83 83),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3023 u51 51) u57 57),(R Z7296 u89 89),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z518,Z4200,Z518,Z518⟩,⟨Z1502,Z5072,Z1502,Z1502⟩,⟨(R u112 Z2273 112),(R (R (R Z6795 u18 18) u82 82) u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7403 u18 18) u82 82),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z695,Z4418,Z695,Z695⟩,⟨(R u96 Z1651 96),Z5432,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2389 112),(R Z6980 u123 123),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3508,(R (R (R Z7521 u18 18) u82 82) u89 89),Z3508,Z3508⟩⟩,⟨⟨(R (R Z1093 u69 69) u117 117),Z4650,(R (R Z1093 u69 69) u117 117),(R (R Z1093 u69 69) u117 117)⟩,⟨(R u118 Z1970 118),(R Z6158 u58 58),(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u116 (R Z2675 u114 114) 116),(R Z7143 u123 123),(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,⟨Z3719,Z7669,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3828,(R (R Z7727 u58 58) u89 89),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1161,Z4702,Z1161,Z1161⟩,⟨Z2010,(R Z6250 u89 89),Z2010,Z2010⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z7184 u74 74),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z335,Z4056,Z335,Z335⟩,⟨Z1385,Z4928,Z1385,Z1385⟩,⟨(R (R Z2186 u74 74) u98 98),(R Z6590 u58 58),(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨Z3132,(R Z7325 u83 83),Z3132,Z3132⟩⟩,⟨⟨Z567,Z4258,Z567,Z567⟩,⟨(R u96 Z1547 96),Z5158,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2314,Z6828,Z2314,Z2314⟩,⟨Z3339,(R Z7435 u89 89),Z3339,Z3339⟩⟩,⟨⟨Z749,Z4490,Z749,Z749⟩,⟨Z1765,Z5746,Z1765,Z1765⟩,⟨(R u112 Z2434 112),(R Z7066 u123 123),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3561,(R (R (R Z7565 u18 18) u58 58) u82 82),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3864,(R Z7817 u123 123),(R Z164 u3 3)⟩,⟨Z1198,Z4742,Z1198,Z1198⟩,⟨Z2028,Z6346,Z2028,Z2028⟩,⟨(R Z2865 u52 52),(R (R (R Z7214 u18 18) u74 74) u82 82),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z378,Z4102,Z378,Z378⟩,⟨(R u32 Z1432 32),Z4969,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2211,(R Z6720 u89 89),Z2211,Z2211⟩,⟨(R Z3181 u58 58),(R Z7349 u89 89),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨Z622,Z4322,Z622,Z622⟩,⟨(R u32 Z1578 32),Z5226,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2339,(R Z6901 u74 74),Z2339,Z2339⟩,⟨Z3424,(R Z7484 u123 123),Z3424,Z3424⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4542,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1851,Z6002,Z1851,Z1851⟩,⟨(R u112 Z2476 112),(R (R Z7087 u18 18) u82 82),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3639,(R Z7604 u83 83),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z261,Z3882,Z261,Z261⟩,⟨(R u96 Z1235 96),Z4775,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2065 112),(R (R Z6386 u18 18) u82 82),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2991,(R (R Z7263 u74 74) u123 123),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z447 65),Z4158,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1476,Z5057,Z1476,Z1476⟩,⟨Z2242,(R Z6766 u83 83),Z2242,Z2242⟩,⟨Z3233,(R Z7381 u123 123),Z3233,Z3233⟩⟩,⟨⟨(R Z666 u69 69),Z4386,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u32 Z1630 32),Z5280,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2361 48),(R (R Z6947 u18 18) u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3455,(R (R Z7504 u18 18) u82 82),Z3455,Z3455⟩⟩,⟨⟨(R Z1014 u52 52),Z4606,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6076,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u117 117),Z7111,(R (R (R u113 Z2521 113) u114 114) u117 117),(R (R (R u113 Z2521 113) u114 114) u117 117)⟩,⟨Z3675,(R Z7636 u89 89),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z293,Z4006,Z293,Z293⟩,⟨Z1313,Z4906,Z1313,Z1313⟩,⟨Z2125,Z6458,Z2125,Z2125⟩,⟨(R Z3075 u58 58),(R Z7305 u123 123),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4212,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R Z1514 u89 89),Z5091,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u112 Z2280 112),(R (R Z6802 u18 18) u82 82),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7409 u18 18) u82 82) u123 123),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z707,Z4434,Z707,Z707⟩,⟨(R u96 Z1655 96),Z5603,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2402 48),(R Z7007 u123 123),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3519,(R (R (R Z7536 u18 18) u58 58) u82 82),Z3519,Z3519⟩⟩,⟨⟨(R Z1119 u54 54),Z4658,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1980,(R (R (R Z6178 u18 18) u74 74) u82 82),Z1980,Z1980⟩,⟨(R u116 (R Z2680 u114 114) 116),Z7151,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,⟨Z3756,(R Z7683 u123 123),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3832,(R (R Z7732 u89 89) u123 123),(R u65 Z62 65)⟩,⟨Z1172,Z4718,Z1172,Z1172⟩,⟨Z2016,(R Z6282 u58 58),Z2016,Z2016⟩,⟨Z2822,(R (R Z7191 u74 74) u89 89),Z2822,Z2822⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4066,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R (R (R Z1410 u83 83) u89 89) u123 123),Z4932,(R (R (R Z1410 u83 83) u89 89) u123 123),(R (R (R Z1410 u83 83) u89 89) u123 123)⟩,⟨Z2191,(R Z6617 u58 58),Z2191,Z2191⟩,⟨Z3138,(R Z7331 u83 83),Z3138,Z3138⟩⟩,⟨⟨Z591,Z4274,Z591,Z591⟩,⟨(R u96 Z1557 96),Z5176,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2326,(R Z6838 u89 89),Z2326,Z2326⟩,⟨Z3375,(R Z7443 u89 89),Z3375,Z3375⟩⟩,⟨⟨Z764,Z4498,Z764,Z764⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5958,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2453,Z7070,Z2453,Z2453⟩,⟨Z3589,(R Z7574 u83 83),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z181,Z3870,(R Z7832 u123 123),Z181⟩,⟨(R u32 Z1203 32),Z4746,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2035 48),(R (R Z6354 u18 18) u82 82),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u118 Z2870 118),(R (R (R Z7225 u74 74) u83 83) u123 123),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z383,Z4118,Z383,Z383⟩,⟨(R u96 Z1446 96),Z4981,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2219,(R (R Z6734 u18 18) u82 82),Z2219,Z2219⟩,⟨Z3190,Z7362,Z3190,Z3190⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4338,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1582 32),Z5248,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2343,(R (R Z6914 u58 58) u74 74),Z2343,Z2343⟩,⟨Z3432,(R Z7488 u123 123),Z3432,Z3432⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4556,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u116 Z1863 116),Z6030,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u112 Z2480 112),(R (R (R Z7093 u18 18) u82 82) u123 123),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3645,(R Z7611 u83 83),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3886,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u96 Z1242 96),Z4799,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2073 112),(R (R (R Z6392 u18 18) u58 58) u82 82),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2997 u114 114),(R (R Z7276 u74 74) u123 123),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z472,Z4174,Z472,Z472⟩,⟨Z1484,Z5063,Z1484,Z1484⟩,⟨(R u48 Z2249 48),Z6771,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3251,Z7394,Z3251,Z3251⟩⟩,⟨⟨Z671,Z4398,Z671,Z671⟩,⟨(R u32 Z1642 32),Z5305,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2375 112),(R (R Z6952 u18 18) u82 82),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3464,(R (R (R Z7510 u18 18) u82 82) u123 123),Z3464,Z3464⟩⟩,⟨⟨(R (R Z1036 u82 82) u83 83),Z4622,(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,⟨Z1933,Z6110,Z1933,Z1933⟩,⟨(R u116 Z2659 116),Z7117,(R u116 Z2659 116),(R u116 Z2659 116)⟩,⟨Z3699,Z7653,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4022,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1355 u82 82) u89 89),Z4912,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2134,Z6490,Z2134,Z2134⟩,⟨(R u116 Z3093 116),(R (R (R Z7309 u18 18) u82 82) u89 89),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z544,Z4220,Z544,Z544⟩,⟨Z1519,Z5107,Z1519,Z1519⟩,⟨(R u112 Z2287 112),(R Z6806 u83 83),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3319,(R Z7415 u83 83),Z3319,Z3319⟩⟩,⟨⟨(R Z720 u74 74),Z4450,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5662,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2406 48),(R (R Z7042 u74 74) u89 89),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3525,(R (R Z7542 u18 18) u82 82),Z3525,Z3525⟩⟩,⟨⟨Z1129,Z4672,Z1129,Z1129⟩,⟨Z1990,(R Z6188 u74 74),Z1990,Z1990⟩,⟨(R u118 Z2780 118),Z7157,(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z3761,(R Z7687 u123 123),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3821,(R Z7704 u89 89),(R u65 Z23 65)⟩,⟨(R Z1142 u82 82),Z4682,(R Z1142 u82 82),(R Z1142 u82 82)⟩,⟨Z1999,(R Z6206 u74 74),Z1999,Z1999⟩,⟨(R u118 (R Z2786 u114 114) 118),(R (R (R Z7174 u18 18) u74 74) u82 82),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z310,Z4034,Z310,Z310⟩,⟨Z1364,Z4920,Z1364,Z1364⟩,⟨(R u34 Z2145 34),(R (R Z6525 u89 89) u123 123),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨Z3108,(R (R (R Z7317 u18 18) u58 58) u82 82),Z3108,Z3108⟩⟩,⟨⟨Z557,Z4232,Z557,Z557⟩,⟨(R u32 Z1530 32),Z5141,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2303,(R Z6814 u83 83),Z2303,Z2303⟩,⟨Z3325,(R Z7422 u83 83),Z3325,Z3325⟩⟩,⟨⟨Z737,Z4470,Z737,Z737⟩,⟨(R u34 Z1727 34),Z5720,(R u34 Z1727 34),(R u34 Z1727 34)⟩,⟨(R u48 Z2411 48),(R Z7055 u83 83),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3536,(R (R (R Z7549 u18 18) u58 58) u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z155,Z3857,Z7781,Z155⟩,⟨Z1188,Z4734,Z1188,Z1188⟩,⟨Z2021,(R Z6306 u89 89),Z2021,Z2021⟩,⟨(R Z2835 u117 117),(R (R (R (R Z7204 u18 18) u74 74) u82 82) u89 89),(R Z2835 u117 117),(R Z2835 u117 117)⟩⟩,⟨⟨Z354,Z4080,Z354,Z354⟩,⟨(R u32 Z1418 32),Z4956,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2202,(R Z6646 u123 123),Z2202,Z2202⟩,⟨(R Z3153 u117 117),Z7339,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R Z612 u74 74),Z4294,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1570,Z5203,Z1570,Z1570⟩,⟨Z2332,(R Z6867 u123 123),Z2332,Z2332⟩,⟨Z3392,(R Z7466 u123 123),Z3392,Z3392⟩⟩,⟨⟨Z769,Z4518,Z769,Z769⟩,⟨Z1818,(R (R Z5975 u18 18) u82 82),Z1818,Z1818⟩,⟨(R u48 Z2467 48),Z7078,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3615,(R (R Z7584 u83 83) u89 89),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3875,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u32 Z1215 32),Z4758,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2045 48),(R (R Z6366 u18 18) u82 82),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2927 113),(R (R Z7239 u74 74) u89 89),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z392,Z4134,Z392,Z392⟩,⟨(R u96 Z1457 96),Z5003,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2233,Z6740,Z2233,Z2233⟩,⟨(R u118 Z3202 118),Z7370,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z648,Z4358,Z648,Z648⟩,⟨(R u96 Z1603 96),Z5263,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2348,Z6925,Z2348,Z2348⟩,⟨Z3445,(R (R (R Z7494 u18 18) u82 82) u83 83),Z3445,Z3445⟩⟩,⟨⟨Z941,Z4574,Z941,Z941⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R Z6046 u18 18) u82 82),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u112 Z2487 112),(R Z7100 u83 83),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3660,(R (R Z7627 u58 58) u83 83),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z285,Z3984,Z285,Z285⟩,⟨Z1255,Z4854,Z1255,Z1255⟩,⟨Z2084,(R (R Z6406 u83 83) u89 89),Z2084,Z2084⟩,⟨Z3018,(R (R Z7293 u18 18) u82 82),Z3018,Z3018⟩⟩,⟨⟨(R Z481 u9 9),Z4194,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨Z1490,Z5069,Z1490,Z1490⟩,⟨(R u48 Z2260 48),(R Z6780 u83 83),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3260 u123 123),(R (R Z7399 u18 18) u82 82),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z692,Z4408,Z692,Z692⟩,⟨(R u96 Z1648 96),Z5368,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2386 112),(R (R Z6960 u83 83) u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3503,(R (R (R Z7518 u18 18) u82 82) u89 89),Z3503,Z3503⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4638,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1959,Z6134,Z1959,Z1959⟩,⟨(R u116 Z2672 116),(R (R Z7126 u89 89) u123 123),(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3708,(R Z7664 u58 58),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3825,(R Z7711 u89 89),Z35⟩,⟨Z1152,Z4692,Z1152,Z1152⟩,⟨Z2006,(R (R Z6237 u18 18) u82 82),Z2006,Z2006⟩,⟨Z2797,(R Z7179 u74 74),Z2797,Z2797⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4050,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1376,Z4924,Z1376,Z1376⟩,⟨(R Z2183 u98 98),Z6570,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z7321 u83 83) u89 89),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R Z563 u67 67),Z4246,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1534 32),Z5145,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2311,(R Z6818 u89 89),Z2311,Z2311⟩,⟨Z3333,Z7430,Z3333,Z3333⟩⟩,⟨⟨Z746,Z4484,Z746,Z746⟩,⟨(R u50 (R u34 Z1731 34) 50),Z5743,(R u50 (R u34 Z1731 34) 50),(R u50 (R u34 Z1731 34) 50)⟩,⟨(R u112 Z2431 112),Z7060,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3557,(R (R (R Z7562 u18 18) u82 82) u123 123),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z161,Z3861,Z7799,Z161⟩,⟨(R Z1195 u83 83),Z4739,(R Z1195 u83 83),(R Z1195 u83 83)⟩,⟨Z2025,Z6324,Z2025,Z2025⟩,⟨Z2840,(R (R (R Z7211 u18 18) u74 74) u82 82),Z2840,Z2840⟩⟩,⟨⟨Z374,Z4094,Z374,Z374⟩,⟨(R u32 Z1425 32),Z4960,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2206,(R Z6714 u74 74),Z2206,Z2206⟩,⟨Z3158,(R Z7344 u89 89),Z3158,Z3158⟩⟩,⟨⟨(R Z617 u74 74),Z4310,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1575 32),Z5215,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2336,Z6897,Z2336,Z2336⟩,⟨Z3399,(R Z7472 u123 123),Z3399,Z3399⟩⟩,⟨⟨Z774,Z4534,Z774,Z774⟩,⟨Z1827,(R Z5987 u89 89),Z1827,Z1827⟩,⟨(R u112 Z2473 112),(R (R Z7083 u18 18) u82 82),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3619,(R Z7598 u83 83),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3879,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1221 32),Z4770,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2058 112),(R (R Z6373 u18 18) u82 82),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2984,(R Z7257 u74 74),Z2984,Z2984⟩⟩,⟨⟨Z404,Z4146,Z404,Z404⟩,⟨Z1471,Z5007,Z1471,Z1471⟩,⟨(R Z2239 u123 123),(R (R (R Z6750 u18 18) u74 74) u82 82),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3222,Z7376,Z3222,Z3222⟩⟩,⟨⟨Z656,Z4374,Z656,Z656⟩,⟨(R u96 Z1607 96),Z5267,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2352 48),(R Z6944 u123 123),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3451,(R (R (R Z7500 u18 18) u82 82) u83 83),Z3451,Z3451⟩⟩,⟨⟨Z989,Z4594,Z989,Z989⟩,⟨Z1899,(R Z6058 u89 89),Z1899,Z1899⟩,⟨(R u113 Z2518 113),(R Z7106 u83 83),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3668,(R (R Z7631 u58 58) u83 83),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z289,Z3996,Z289,Z289⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4868,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2110,(R (R Z6442 u83 83) u123 123),Z2110,Z2110⟩,⟨(R (R Z3025 u51 51) u57 57),Z7299,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z519,Z4202,Z519,Z519⟩,⟨Z1508,Z5077,Z1508,Z1508⟩,⟨(R u112 Z2274 112),(R (R Z6797 u18 18) u82 82),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7404 u18 18) u82 82),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z697,Z4422,Z697,Z697⟩,⟨(R u96 Z1652 96),Z5436,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2390 112),Z6981,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3510,(R (R Z7531 u18 18) u82 82),Z3510,Z3510⟩⟩,⟨⟨(R (R Z1094 u69 69) u117 117),Z4652,(R (R Z1094 u69 69) u117 117),(R (R Z1094 u69 69) u117 117)⟩,⟨(R Z1972 u98 98),Z6166,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u116 (R Z2676 u114 114) 116),Z7145,(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,⟨Z3721,(R Z7670 u58 58),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3829,(R (R Z7728 u89 89) u123 123),(R u1 Z40 1)⟩,⟨Z1163,Z4706,Z1163,Z1163⟩,⟨Z2013,Z6258,Z2013,Z2013⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z7185 u58 58) u74 74),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z336,Z4058,Z336,Z336⟩,⟨(R (R Z1407 u83 83) u89 89),Z4929,(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨(R (R Z2187 u74 74) u98 98),(R Z6594 u123 123),(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨Z3134,(R Z7328 u83 83),Z3134,Z3134⟩⟩,⟨⟨Z587,Z4262,Z587,Z587⟩,⟨(R u96 Z1548 96),Z5160,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2315,(R Z6830 u89 89),Z2315,Z2315⟩,⟨Z3351,(R Z7437 u89 89),Z3351,Z3351⟩⟩,⟨⟨Z761,Z4492,Z761,Z761⟩,⟨Z1770,Z5800,Z1770,Z1770⟩,⟨(R u112 Z2435 112),Z7067,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3564,(R (R (R Z7566 u18 18) u82 82) u123 123),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z178,Z3866,(R Z7828 u123 123),Z178⟩,⟨(R Z1199 u83 83),Z4743,(R Z1199 u83 83),(R Z1199 u83 83)⟩,⟨Z2029,(R (R (R Z6349 u18 18) u82 82) u83 83),Z2029,Z2029⟩,⟨(R (R Z2866 u52 52) u54 54),(R (R (R Z7216 u74 74) u83 83) u89 89),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨Z379,Z4106,Z379,Z379⟩,⟨(R u96 Z1440 96),Z4970,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2212,(R Z6729 u123 123),Z2212,Z2212⟩,⟨(R Z3182 u54 54),(R (R Z7350 u58 58) u89 89),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z628,Z4326,Z628,Z628⟩,⟨(R u32 Z1579 32),Z5228,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2340,(R (R (R Z6903 u18 18) u74 74) u82 82),Z2340,Z2340⟩,⟨Z3427,Z7485,Z3427,Z3427⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4546,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u116 Z1852 116),Z6014,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u112 Z2477 112),(R (R Z7088 u18 18) u82 82),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3641,(R Z7605 u83 83),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z262,Z3883,Z262,Z262⟩,⟨(R u96 Z1236 96),Z4777,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2067 112),(R (R (R Z6389 u18 18) u58 58) u82 82),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2993 u114 114),(R Z7268 u74 74),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R u65 Z450 65),Z4162,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1477,Z5058,Z1477,Z1477⟩,⟨(R u48 Z2243 48),Z6767,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3234,Z7382,Z3234,Z3234⟩⟩,⟨⟨(R Z668 u69 69),Z4390,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1634 32),Z5298,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2362 48),(R (R (R Z6948 u18 18) u82 82) u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3456,(R (R Z7505 u18 18) u82 82),Z3456,Z3456⟩⟩,⟨⟨(R (R Z1015 u18 18) u52 52),Z4610,(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z6090 u58 58),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u116 (R u113 Z2602 113) 116),Z7114,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,⟨Z3680,(R Z7639 u89 89),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4010,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1330 u58 58),Z4907,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨Z2128,Z6465,Z2128,Z2128⟩,⟨(R Z3077 u52 52),Z7306,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4214,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R Z1515 u89 89),Z5097,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2281 112),(R (R (R Z6803 u18 18) u58 58) u82 82),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7410 u18 18) u82 82),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z717,Z4438,Z717,Z717⟩,⟨(R u96 Z1658 96),Z5636,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2403 48),(R Z7014 u123 123),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3521,(R (R (R Z7537 u18 18) u82 82) u123 123),Z3521,Z3521⟩⟩,⟨⟨(R (R Z1121 u18 18) u54 54),Z4662,(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨Z1983,(R (R (R Z6180 u18 18) u74 74) u82 82),Z1983,Z1983⟩,⟨(R u118 Z2774 118),Z7154,(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z3758,Z7684,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z87 u74 74) u82 82) u98 98),Z3852,Z7769,(R (R (R Z87 u74 74) u82 82) u98 98)⟩,⟨Z1173,Z4722,Z1173,Z1173⟩,⟨Z2017,(R Z6286 u123 123),Z2017,Z2017⟩,⟨Z2823,(R Z7193 u74 74),Z2823,Z2823⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4068,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R (R Z1411 u83 83) u123 123),Z4933,(R (R Z1411 u83 83) u123 123),(R (R Z1411 u83 83) u123 123)⟩,⟨Z2197,(R Z6618 u58 58),Z2197,Z2197⟩,⟨Z3141,(R Z7332 u89 89),Z3141,Z3141⟩⟩,⟨⟨Z599,Z4278,Z599,Z599⟩,⟨(R u96 Z1558 96),Z5183,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2327,Z6852,Z2327,Z2327⟩,⟨Z3380,Z7453,Z3380,Z3380⟩⟩,⟨⟨Z765,Z4502,Z765,Z765⟩,⟨(R Z1813 u67 67),(R Z5962 u74 74),(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u48 Z2456 48),(R Z7071 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3591,(R (R Z7575 u58 58) u83 83),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z182,Z3871,(R (R Z7849 u58 58) u123 123),Z182⟩,⟨(R u32 Z1206 32),Z4749,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2038 48),(R (R (R Z6357 u18 18) u82 82) u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u116 Z2872 116),(R (R Z7226 u74 74) u83 83),(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨Z385,Z4122,Z385,Z385⟩,⟨(R u96 Z1450 96),Z4992,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2224,(R Z6735 u83 83),Z2224,Z2224⟩,⟨Z3191,Z7363,Z3191,Z3191⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4342,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1599 96),Z5252,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2344,(R (R Z6915 u74 74) u123 123),Z2344,Z2344⟩,⟨Z3433,(R (R (R Z7489 u18 18) u82 82) u83 83),Z3433,Z3433⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4558,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u116 Z1864 116),(R Z6034 u74 74),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u112 Z2481 112),(R (R Z7094 u18 18) u82 82),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3647,(R Z7614 u83 83),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3974,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u96 Z1244 96),Z4805,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2074 112),(R (R (R Z6393 u18 18) u82 82) u123 123),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z2998 u114 114),(R (R Z7287 u58 58) u74 74),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z475,Z4178,Z475,Z475⟩,⟨Z1485,Z5064,Z1485,Z1485⟩,⟨(R u48 Z2253 48),Z6775,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3252,(R (R Z7395 u58 58) u123 123),Z3252,Z3252⟩⟩,⟨⟨Z676,Z4400,Z676,Z676⟩,⟨(R u96 Z1643 96),Z5306,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2376 112),(R (R Z6955 u18 18) u82 82),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3465,(R (R Z7511 u18 18) u82 82),Z3465,Z3465⟩⟩,⟨⟨Z1042,Z4626,Z1042,Z1042⟩,⟨(R Z1948 u54 54),Z6111,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u116 Z2662 116),(R Z7119 u89 89),(R u116 Z2662 116),(R u116 Z2662 116)⟩,⟨Z3701,(R Z7658 u123 123),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4024,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z4913,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨Z2135,(R Z6498 u89 89),Z2135,Z2135⟩,⟨Z3094,(R (R Z7311 u18 18) u82 82),Z3094,Z3094⟩⟩,⟨⟨Z545,Z4222,Z545,Z545⟩,⟨(R u32 Z1520 32),Z5116,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2292,(R (R Z6807 u83 83) u89 89),Z2292,Z2292⟩,⟨Z3320,(R Z7416 u83 83),Z3320,Z3320⟩⟩,⟨⟨Z721,Z4454,Z721,Z721⟩,⟨(R u34 Z1723 34),Z5666,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u48 Z2407 48),(R Z7049 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3528,(R (R (R Z7543 u18 18) u58 58) u82 82),Z3528,Z3528⟩⟩,⟨⟨(R u118 Z1130 118),Z4674,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1991,(R (R Z6190 u74 74) u89 89),Z1991,Z1991⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),(R Z7167 u58 58),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩,⟨Z3762,(R Z7697 u89 89),Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44945 ok44945)
