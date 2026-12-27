import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s23753 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 878297595049787416) (lf 90117) (lf 90117)) (node (lf 846773498580074636) (lf 1107974028415385612) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1504253957957607438) (lf 7305793436785970806798) (lf 1504253957957607438) (lf 1504253957957607438)) (lf 68727329169461)) (node (node (lf 918828892453707914) (lf 7895981161854204739600) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 65424767508503) (lf 137452108128324) (lf 65424767508503) (lf 65424767508503)) (node (lf 16443449557) (lf 137454926610454) (lf 16443449557) (lf 16443449557)) (lf 140204578824415)) (node (node (lf 1253401) (lf 8855211860285916020764) (lf 1253401) (lf 1253401)) (node (lf 4228341791) (lf 84671522357256) (lf 4228341791) (lf 4228341791)) (node (lf 120410684874907) (lf 134151425392676) (lf 120410684874907) (lf 120410684874907)) (lf 3309861)) (node (node (lf 1351717) (lf 8855274911780210950174) (lf 1351717) (lf 1351717)) (node (lf 963883583378350274) (lf 90169349013516) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1777825) (lf 137454524383336) (lf 1777825) (lf 1777825)) (lf 3375457))) (node (node (node (lf 9740205143287027277828) (lf 918841536971112478) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1071953480082833550) (lf 1044923633766301710) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8781650092566125297862) (lf 127552879132686) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 9298276040562678857908)) (node (node (lf 113810124955787) (lf 7600761203478323494936) (lf 113810124955787) (lf 113810124955787)) (node (lf 135801968320663) (lf 127556905869416) (lf 135801968320663) (lf 135801968320663)) (node (lf 122609976631495) (lf 1044946174559977498) (lf 122609976631495) (lf 122609976631495)) (lf 3219847)) (node (node (lf 50031738740763) (lf 7896044218846057807900) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325151) (lf 108860778528776) (lf 17114325151) (lf 17114325151)) (node (lf 14832853205) (lf 1071984265803923494) (lf 14832853205) (lf 14832853205)) (lf 3244331)) (node (node (lf 1324087980348211239) (lf 9298140884738121613342) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 119310502125765) (lf 1071965572361142284) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642281) (lf 1126035160866668626) (lf 66528037642281) (lf 66528037642281)) (lf 3457393))) (node (node (node (lf 1812062219) (lf 6862873421732043227152) (lf 1812062219) (lf 1812062219)) (node (lf 11879686289) (lf 891801247240732698) (lf 11879686289) (lf 11879686289)) (node (lf 16174948559) (lf 909817294748942358) (lf 16174948559) (lf 16174948559)) (lf 2039929)) (node (node (lf 114908697043081) (lf 7895990173451506008088) (lf 114908697043081) (lf 114908697043081)) (node (lf 16711622809) (lf 1949857) (lf 16711622809) (lf 16711622809)) (node (lf 5973401673) (lf 7305793448880598712356) (lf 5973401673) (lf 5973401673)) (lf 3178765)) (node (node (lf 33537051025421) (lf 7379454321087469649950) (lf 33537051025421) (lf 33537051025421)) (node (lf 1515697) (lf 135249057988616) (lf 1515697) (lf 1515697)) (node (lf 8523604047) (lf 137452511068228) (lf 8523604047) (lf 8523604047)) (lf 3547567)) (node (node (lf 89464347826477860678565896) (lf 8855419042361449857082) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8560226109437932765320) (lf 16778362892) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1117020815994978472) (lf 137455464202358) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3449251))) (node (node (node (lf 42334217707533) (lf 6346391609265000529936) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416622757) (lf 11006148641) (lf 12416622757) (lf 12416622757)) (node (lf 1089990970954113218) (lf 1044946174291542038) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 1144052860663513274)) (node (node (lf 47830836387863) (lf 7895918118056491204636) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094074909) (lf 76974940848136) (lf 4094074909) (lf 4094074909)) (node (lf 1794139) (lf 945866983428735012) (lf 1794139) (lf 1794139)) (lf 3408153)) (node (node (lf 86441664369572614550765582) (lf 8043564129339985739806) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1459208065542299652) (lf 82472767504396) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 761945) (lf 137452511084614) (lf 761945) (lf 761945)) (lf 3359055)) (node (node (lf 8560118005452542083208) (lf 725164211797442572) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1495245659191222284) (lf 6051225688587089690638) (lf 1495245659191222284) (lf 1495245659191222284)) (lf 132507191877809) (lf 3473791)))) (node (node (node (node (lf 872488965) (lf 878288799225069596) (lf 872488965) (lf 872488965)) (node (lf 103365704188044) (lf 738668406630522894) (lf 103365704188044) (lf 103365704188044)) (node (lf 114912858300559) (lf 9076680867865308987406) (lf 114912858300559) (lf 114912858300559)) (lf 139104664576181)) (node (node (lf 43432789811215) (lf 8043618164838932889616) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416639143) (lf 945864784204152902) (lf 12416639143) (lf 12416639143)) (node (lf 1761367) (lf 90170288537626) (lf 1761367) (lf 1761367)) (lf 9445881518900173848766)) (node (node (lf 10268893321) (lf 7527055294175667142684) (lf 10268893321) (lf 10268893321)) (node (lf 4228243487) (lf 8560027915313891016712) (lf 4228243487) (lf 4228243487)) (node (lf 8191345281055680184474) (lf 1108016361223667748) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3227943)) (node (node (lf 29140078338053) (lf 8043681222930297585694) (lf 29140078338053) (lf 29140078338053)) (node (lf 1646665) (lf 1125990076191637516) (lf 1646665) (lf 1646665)) (node (lf 1876163) (lf 2048202) (lf 1876163) (lf 1876163)) (lf 3490145))) (node (node (node (lf 110511187435657) (lf 900827139132686376) (lf 110511187435657) (lf 110511187435657)) (node (lf 7583703087) (lf 1107974028549603342) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092566125265038) (lf 134149948997646) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1684415537923154006)) (node (node (lf 927837191354318991) (lf 6346391613663047041048) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 3825541145) (lf 15973564449) (lf 3825541145) (lf 3825541145)) (node (lf 118211661586583) (lf 127553684439066) (lf 118211661586583) (lf 118211661586583)) (lf 3318163)) (node (node (lf 87421711769739) (lf 9297996768450533867548) (lf 87421711769739) (lf 87421711769739)) (node (lf 499745) (lf 1044946173352017928) (lf 499745) (lf 499745)) (node (lf 14832804045) (lf 16778575910) (lf 14832804045) (lf 14832804045)) (lf 3506479)) (node (node (lf 100617059377319) (lf 7527055302971760164908) (lf 100617059377319) (lf 100617059377319)) (node (lf 114912455614601) (lf 13557137420) (lf 114912455614601) (lf 114912455614601)) (node (lf 1621357445551554600) (lf 16779116648) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3178869))) (node (node (node (lf 10403029131) (lf 5829873768000938803216) (lf 10403029131) (lf 10403029131)) (node (lf 16174686353) (lf 10805788698) (lf 16174686353) (lf 16174686353)) (node (lf 14027432081) (lf 9076536757075279380502) (lf 14027432081) (lf 14027432081)) (lf 113643749955257345633878072)) (node (node (lf 7674638256168252850316) (lf 9371765728147973521432) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12685107355) (lf 2048161) (lf 12685107355) (lf 12685107355)) (node (lf 5973286937) (lf 107763145932836) (lf 5973286937) (lf 5973286937)) (lf 3244303)) (node (node (lf 12684861595) (lf 6862963501421172195358) (lf 12684861595) (lf 12684861595)) (node (lf 9445588753034933305504) (lf 5682236762817187397644) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070927) (lf 1126015368717549636) (lf 14967070927) (lf 14967070927)) (lf 3293509)) (node (node (lf 128104447402149) (lf 88520216551438) (lf 128104447402149) (lf 128104447402149)) (node (lf 120410416455883) (lf 9076897039547911536652) (lf 120410416455883) (lf 120410416455883)) (lf 132507191861423) (lf 3187075))) (node (node (node (lf 81000834017453136196747268) (lf 7379409277394614468624) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1548469) (lf 891803990382395425) (lf 1548469) (lf 1548469)) (node (lf 64327135158341) (lf 1107996569074843670) (lf 64327135158341) (lf 64327135158341)) (lf 2072701)) (node (node (lf 1252047977422454807) (lf 9297870667660967264284) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8389107741) (lf 1125976881783472136) (lf 8389107741) (lf 8389107741)) (node (lf 1558297154291458074) (lf 1107996570014367780) (lf 1558297154291458074) (lf 1558297154291458074)) (lf 3522841)) (node (node (lf 8191210140627843104918) (lf 8043591150937750011934) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377247941) (lf 6051225687487578062860) (lf 125908377247941) (lf 125908377247941)) (node (lf 663585) (lf 134153707094086) (lf 663585) (lf 663585)) (lf 3539279)) (node (node (lf 385069) (lf 882782497342234636) (lf 385069) (lf 385069)) (node (lf 121509793849541) (lf 84671925010446) (lf 121509793849541) (lf 121509793849541)) (lf 16846332147) (lf 878287698908119056)))) (node (node (node (node (lf 4630618117) (lf 963877533110681628) (lf 4630618117) (lf 4630618117)) (node (lf 11142112670088899641358) (lf 882783596853862414) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 122609439695047) (lf 9076689875064563744782) (lf 122609439695047) (lf 122609439695047)) (lf 136905641205941)) (node (node (lf 9961593105864873598986) (lf 5829873772398985314328) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 135802102669479) (lf 17248600134) (lf 135802102669479) (lf 135802102669479)) (node (lf 47834326425623) (lf 7748515301152875118618) (lf 47834326425623) (lf 47834326425623)) (lf 1056881)) (node (node (lf 7969822190145161576584) (lf 8855220867485170778140) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819325103) (lf 7231871349203642138632) (lf 12819325103) (lf 12819325103)) (node (lf 6241869901) (lf 107763280150566) (lf 6241869901) (lf 6241869901)) (lf 3375401)) (node (node (lf 99517413531813) (lf 7896134291938117009438) (lf 99517413531813) (lf 99517413531813)) (node (lf 40136939708425) (lf 7748515293456293724172) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241477) (lf 1108019662308687988) (lf 15638241477) (lf 15638241477)) (lf 3211625))) (node (node (node (lf 109961364504713) (lf 981891933633462330) (lf 109961364504713) (lf 109961364504713)) (node (lf 3288670225) (lf 891795194289332246) (lf 3288670225) (lf 3288670225)) (node (lf 5436465169) (lf 1108016359747272718) (lf 5436465169) (lf 5436465169)) (lf 140204444672183)) (node (node (lf 82209907429036952849072136) (lf 7379409281792660979736) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416639145) (lf 16778870945) (lf 12416639145) (lf 12416639145)) (node (lf 135804116066455) (lf 134150754304026) (lf 135804116066455) (lf 135804116066455)) (lf 3457285)) (node (node (lf 102815008776331) (lf 8855419025868775440412) (lf 102815008776331) (lf 102815008776331)) (node (lf 1564861) (lf 1107996568135319560) (lf 1564861) (lf 1564861)) (node (lf 14832738461) (lf 1071965576119238724) (lf 14832738461) (lf 14832738461)) (lf 3506491)) (node (node (lf 12215238823) (lf 8043618184630142189620) (lf 12215238823) (lf 12215238823)) (node (lf 128107132035269) (lf 137452510609420) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835899593) (lf 1126035162343063656) (lf 136904835899593) (lf 136904835899593)) (lf 3162487))) (node (node (node (lf 13624369291) (lf 7379400270195359711248) (lf 13624369291) (lf 13624369291)) (node (lf 133053390700724) (lf 891802890870751265) (lf 133053390700724) (lf 133053390700724)) (node (lf 1728595) (lf 7748515298953851863062) (lf 1728595) (lf 1728595)) (lf 9445854497302812229816)) (node (node (lf 14295670941) (lf 6346391615862070296604) (lf 14295670941) (lf 14295670941)) (node (lf 16845889723) (lf 5534653800828964536328) (lf 16845889723) (lf 16845889723)) (node (lf 16711885015) (lf 1126007669988556836) (lf 16711885015) (lf 16711885015)) (lf 3457297)) (node (node (lf 14832345229) (lf 7895981169550786134046) (lf 14832345229) (lf 14832345229)) (node (lf 1728707) (lf 8559928838321111941132) (lf 1728707) (lf 1728707)) (node (lf 17114587351) (lf 134153572876356) (lf 17114587351) (lf 17114587351)) (lf 3260743)) (node (node (lf 128104447402121) (lf 725164211529007112) (lf 128104447402121) (lf 128104447402121)) (node (lf 981897982156300482) (lf 6051207674188580175886) (lf 981897982156300482) (lf 981897982156300482)) (lf 131957436039342) (lf 3441021))) (node (node (node (lf 95118293049483) (lf 8043492064049366286352) (lf 95118293049483) (lf 95118293049483)) (node (lf 2007221) (lf 130853025095718) (lf 2007221) (lf 2007221)) (node (lf 14564368595) (lf 127553416003606) (lf 14564368595) (lf 14564368595)) (lf 139105067245789)) (node (node (lf 100615985504407) (lf 7600815248872875294748) (lf 100615985504407) (lf 100615985504407)) (node (lf 16980091067) (lf 8559928836122088685576) (lf 16980091067) (lf 16980091067)) (node (lf 138003542139083) (lf 1071972171041620004) (lf 138003542139083) (lf 138003542139083)) (lf 3293467)) (node (node (lf 270367) (lf 9150404802561591132190) (lf 270367) (lf 270367)) (node (lf 1026937276696404162) (lf 8559982881516640485388) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1827025) (lf 137454927003718) (lf 1827025) (lf 1827025)) (lf 3293523)) (node (node (lf 385035) (lf 111061480079372) (lf 385035) (lf 385035)) (node (lf 121509793800333) (lf 909817294212071438) (lf 121509793800333) (lf 121509793800333)) (lf 16577880275) (lf 878300893047848976)))) (node (node (node (node (lf 13745036271621) (lf 878296495940796446) (lf 13745036271621) (lf 13745036271621)) (node (lf 131404458746023) (lf 891801246435426318) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405532717199) (lf 8560235084195285319694) (lf 131405532717199) (lf 131405532717199)) (lf 139104664330421)) (node (node (lf 96217938927759) (lf 6641530511643681980440) (lf 96217938927759) (lf 96217938927759)) (node (lf 12282290327) (lf 137452241600545) (lf 12282290327) (lf 12282290327)) (node (lf 135804250415315) (lf 7748524308352129875994) (lf 135804250415315) (lf 135804250415315)) (lf 2105585)) (node (node (lf 32437539397643) (lf 8043600157037493141532) (lf 32437539397643) (lf 32437539397643)) (node (lf 12819292319) (lf 107761266884616) (lf 12819292319) (lf 12819292319)) (node (lf 8389369941) (lf 130855441055782) (lf 8389369941) (lf 8389369941)) (lf 3506473)) (node (node (lf 125356406538405) (lf 8855401012569777553438) (lf 125356406538405) (lf 125356406538405)) (node (lf 57729259970569) (lf 1126007668377944076) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 15973630034) (lf 15369543845) (lf 15369543845)) (lf 3285391))) (node (node (node (lf 1138699) (lf 6198790635077291409424) (lf 1138699) (lf 1138699)) (node (lf 11879702697) (lf 137449759227926) (lf 11879702697) (lf 11879702697)) (node (lf 5436416017) (lf 6051225692985136201750) (lf 5436416017) (lf 5436416017)) (lf 1144050661371822294)) (node (node (lf 97316511015049) (lf 9371657641756916432920) (lf 97316511015049) (lf 97316511015049)) (node (lf 12416622745) (lf 1108000967859552338) (lf 12416622745) (lf 12416622745)) (node (lf 9076770979996205891734) (lf 7231871364596804927524) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3383707)) (node (node (lf 981886983952629915) (lf 6346436652957855711262) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2105535) (lf 127552476479496) (lf 2105535) (lf 2105535)) (node (lf 8523604059) (lf 13557596228) (lf 8523604059) (lf 8523604059)) (lf 3440961)) (node (node (lf 57727112241161) (lf 8043681238323460374586) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595131529) (lf 1126027459587538956) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803241) (lf 16779214964) (lf 136905372803241) (lf 136905372803241)) (lf 3309943))) (node (node (node (lf 15944059559941) (lf 8043483056850111528976) (lf 15944059559941) (lf 15944059559941)) (node (lf 1482805) (lf 945846087204503585) (lf 1482805) (lf 1482805)) (node (lf 185823505596499) (lf 909835986446893078) (lf 185823505596499) (lf 185823505596499)) (lf 140204578857179)) (node (node (lf 14228553880) (lf 7379409283991684235292) (lf 14228553880) (lf 14228553880)) (node (lf 4094124085) (lf 7305541231908302716936) (lf 4094124085) (lf 4094124085)) (node (lf 14564368537) (lf 1071965573971755044) (lf 14564368537) (lf 14564368537)) (lf 3227927)) (node (node (lf 34636696870935) (lf 7379481342685233922078) (lf 34636696870935) (lf 34636696870935)) (node (lf 46734143692805) (lf 6051207673089068548108) (lf 46734143692805) (lf 46734143692805)) (node (lf 17114587295) (lf 13557612614) (lf 17114587295) (lf 17114587295)) (lf 3457353)) (node (node (lf 128104984289417) (lf 137449759113224) (lf 128104984289417) (lf 128104984289417)) (node (lf 981897982089117834) (lf 8559964868217642598414) (lf 981897982089117834) (lf 981897982089117834)) (lf 1657395039200477232) (lf 3359103))) (node (node (node (lf 112710479126669) (lf 6641602564839673528336) (lf 112710479126669) (lf 112710479126669)) (node (lf 16443154597) (lf 891820489163980868) (lf 16443154597) (lf 16443154597)) (node (lf 134704470319301) (lf 134150485868566) (lf 134704470319301) (lf 134704470319301)) (lf 2089087)) (node (node (lf 117658348617879) (lf 7379472334386467536924) (lf 117658348617879) (lf 117658348617879)) (node (lf 12684992669) (lf 6051207670890045292552) (lf 12684992669) (lf 12684992669)) (node (lf 122610245066907) (lf 1071984265669705764) (lf 122610245066907) (lf 122610245066907)) (lf 3178789)) (node (node (lf 1319071) (lf 7600896314765679738910) (lf 1319071) (lf 1319071)) (node (lf 179225630408775) (lf 7305649320498383061004) (lf 179225630408775) (lf 179225630408775)) (node (lf 1810641) (lf 14094516306) (lf 1810641) (lf 1810641)) (lf 3539285)) (node (node (lf 4094009357) (lf 9395511308) (lf 4094009357) (lf 4094009357)) (node (lf 990906280989720716) (lf 1071946880797409294) (lf 990906280989720716) (lf 990906280989720716)) (lf 1990867) (lf 878287699444989976))))) (node (node (node (node (node (lf 17314168836) (lf 878300893584719896) (lf 17314168836) (lf 17314168836)) (node (lf 103365905588388) (lf 675618011645919246) (lf 103365905588388) (lf 103365905588388)) (node (lf 12322848423588720590862) (lf 7748515294555805351950) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 1675407239156768852)) (node (node (lf 918828892453732493) (lf 9150359758868735950864) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 65425170161703) (lf 111063962533921) (lf 65425170161703) (lf 65425170161703)) (node (lf 14832804037) (lf 1126034057328492566) (lf 14832804037) (lf 14832804037)) (lf 140204578824383)) (node (node (lf 10330573028833030774806) (lf 9297933718055750565916) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8523341883) (lf 7231862342004387381256) (lf 8523341883) (lf 8523341883)) (node (lf 138003407855771) (lf 135250937036836) (lf 138003407855771) (lf 138003407855771)) (lf 3326245)) (node (node (lf 29140078370853) (lf 9150422816960100646942) (lf 29140078370853) (lf 29140078370853)) (node (lf 113263121064130) (lf 1071946880663191564) (lf 113263121064130) (lf 113263121064130)) (node (lf 1712289) (lf 1949898) (lf 1712289) (lf 1712289)) (lf 3408225))) (node (node (node (lf 9740205152083120300036) (lf 954870333990141982) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1071961176731410574) (lf 9529729038) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8191291231262545068174) (lf 1071984264193310734) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2023543)) (node (node (lf 783713206245908618) (lf 7895909108658213191704) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 9076653869361651826838) (lf 1654817) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068499) (lf 13557252122) (lf 135804653068499) (lf 135804653068499)) (lf 3227907)) (node (node (lf 10404224882845128286218) (lf 8043618171436002656284) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 516153) (lf 1071965572092706824) (lf 516153) (lf 516153)) (node (lf 14832853197) (lf 15973269542) (lf 14832853197) (lf 14832853197)) (lf 3309867)) (node (node (lf 161631296618535) (lf 9371927861033094037534) (lf 161631296618535) (lf 161631296618535)) (node (lf 128106595147973) (lf 1126008767889588236) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129453998121) (lf 15973810280) (lf 62129453998121) (lf 62129453998121)) (lf 3482023))) (node (node (node (lf 122891) (lf 7526956208386795044880) (lf 122891) (lf 122891)) (node (lf 16174686381) (lf 111061009440794) (lf 16174686381) (lf 16174686381)) (node (lf 14027448465) (lf 7748371183765775745046) (lf 14027448465) (lf 14027448465)) (lf 66528440393833)) (node (node (lf 114910844559497) (lf 7896026202248525037592) (lf 114910844559497) (lf 114910844559497)) (node (lf 1531963) (lf 2105582) (lf 1531963) (lf 1531963)) (node (lf 5973401625) (lf 909834887874773028) (lf 5973401625) (lf 5973401625)) (lf 3244301)) (node (node (lf 51129237069837) (lf 7895963155152276619294) (lf 51129237069837) (lf 51129237069837)) (node (lf 1515681) (lf 16778330120) (lf 1515681) (lf 1515681)) (node (lf 6375989279) (lf 115461874925636) (lf 6375989279) (lf 6375989279)) (lf 3178821)) (node (node (lf 97318121824421) (lf 9150566947541339553850) (lf 97318121824421) (lf 97318121824421)) (node (lf 8560262138234951729288) (lf 1099009160358297612) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1117024664621220008) (lf 1126035163148370036) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3473785))) (node (node (node (lf 42334217805837) (lf 6420178585559972954128) (lf 42334217805837) (lf 42334217805837)) (node (lf 1515701) (lf 130852889853985) (lf 1515701) (lf 1515701)) (node (lf 1744981) (lf 13557219350) (lf 1744981) (lf 1744981)) (lf 1144052860663316666)) (node (node (lf 47832447000599) (lf 8043492070646436053020) (lf 47832447000599) (lf 47832447000599)) (node (lf 8389107765) (lf 1071933686255026184) (lf 8389107765) (lf 8389107765)) (node (lf 51133398278171) (lf 13557334052) (lf 51133398278171) (lf 51133398278171)) (lf 3424537)) (node (node (lf 87421577519247) (lf 6862999530218191224862) (lf 87421577519247) (lf 87421577519247)) (node (lf 1459212463588810756) (lf 1071939184081682444) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 761889) (lf 115462009143366) (lf 761889) (lf 761889)) (lf 3440975)) (node (node (lf 8560118009301034123400) (lf 738678858970333196) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12249052440094493409292) (lf 7231817309306648477710) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 1153054011731607728) (lf 3506559)))) (node (node (node (node (lf 2483101701) (lf 878304192388087836) (lf 2483101701) (lf 2483101701)) (node (lf 846773498580074636) (lf 738678859104550926) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 131405666967751) (lf 1126007668512161806) (lf 131405666967751) (lf 131405666967751)) (lf 139104933028053)) (node (node (lf 43433863553039) (lf 7600977371862391160848) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416639127) (lf 1044943972181000225) (lf 12416639127) (lf 12416639127)) (node (lf 48934106587207) (lf 9076536759274302636058) (lf 48934106587207) (lf 48934106587207)) (lf 1056895)) (node (node (lf 101715094462601) (lf 7600842270470639566876) (lf 101715094462601) (lf 101715094462601)) (node (lf 8523341871) (lf 90169080578056) (lf 8523341871) (lf 8523341871)) (node (lf 9224371956933029675162) (lf 137454926725156) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3260711)) (node (node (lf 1315075283132653572) (lf 7600977379558972555294) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 44535120453701) (lf 91268860657676) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990851) (lf 134156392153204) (lf 1990851) (lf 1990851)) (lf 3514795))) (node (node (node (lf 110512261177481) (lf 963877534184423468) (lf 110512261177481) (lf 110512261177481)) (node (lf 3288703017) (lf 137448483201038) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092016033906830) (lf 135249460641806) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1684412239320891446)) (node (node (lf 927837191354310794) (lf 6420178589958019465240) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8120639529) (lf 15973564577) (lf 8120639529) (lf 8120639529)) (node (lf 135804116164759) (lf 1071984264998617114) (lf 135804116164759) (lf 135804116164759)) (lf 3326211)) (node (node (lf 102815008792731) (lf 9371783744745506291740) (lf 102815008792731) (lf 102815008792731)) (node (lf 466977) (lf 13557104648) (lf 466977) (lf 466977)) (node (lf 16980353237) (lf 137454926741542) (lf 16980353237) (lf 16980353237)) (lf 3424565)) (node (node (lf 100067236446375) (lf 8043618180232095678508) (lf 100067236446375) (lf 100067236446375)) (node (lf 128107668906183) (lf 130855440842764) (lf 128107668906183) (lf 128107668906183)) (node (lf 1621361843598065704) (lf 1108016365787070568) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3277173))) (node (node (node (lf 13624254603) (lf 6198808649475800924176) (lf 13624254603) (lf 13624254603)) (node (lf 8855234388183685070992) (lf 130852689494042) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16174948553) (lf 1125990076862726166) (lf 16174948553) (lf 16174948553)) (lf 136905775554793)) (node (node (lf 12147990681) (lf 8043618169236979400728) (lf 12147990681) (lf 12147990681)) (node (lf 16845873339) (lf 2105594) (lf 16845873339) (lf 16845873339)) (node (lf 8120901657) (lf 1071964474460110884) (lf 8120901657) (lf 8120901657)) (lf 3260687)) (node (node (lf 14832345243) (lf 7379472335485979164702) (lf 14832345243) (lf 14832345243)) (node (lf 1614019) (lf 6051171644292049518604) (lf 1614019) (lf 1614019)) (node (lf 17114587355) (lf 127556503011396) (lf 17114587355) (lf 17114587355)) (lf 3342661)) (node (node (lf 97318121824393) (lf 16778535041) (lf 97318121824393) (lf 97318121824393)) (node (lf 113813212455051) (lf 1126034056657403916) (lf 113813212455051) (lf 113813212455051)) (lf 140203773255855) (lf 3219847))) (node (node (node (lf 86321394720907) (lf 7526983229984559317008) (lf 86321394720907) (lf 86321394720907)) (node (lf 16443220149) (lf 111061814788129) (lf 16443220149) (lf 16443220149)) (node (lf 12544308438262711230546) (lf 137452510691350) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 1711438235534524476)) (node (node (lf 1252047979033067543) (lf 9371657643955939688476) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12685107381) (lf 7305550239107557474312) (lf 12685107381) (lf 12685107381)) (node (lf 121510733439179) (lf 137452510806052) (lf 121510733439179) (lf 121510733439179)) (lf 3195163)) (node (node (lf 8191210140627843104910) (lf 6863008537417445982238) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8412670172896167502018) (lf 7231817308207136849932) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 106390194915959185433296928) (lf 135253218738246) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3162451)) (node (node (lf 3959791627) (lf 882794047046451212) (lf 3959791627) (lf 3959791627)) (node (lf 112713566560397) (lf 1071941383239188494) (lf 112713566560397) (lf 112713566560397)) (lf 16443662547) (lf 878288798419763216)))) (node (node (node (node (lf 4630814725) (lf 981891931620196380) (lf 4630814725) (lf 4630814725)) (node (lf 97318524477583) (lf 882794047180668942) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405532717255) (lf 1126008768023805966) (lf 131405532717255) (lf 131405532717255)) (lf 136905641074869)) (node (node (lf 87420906365067) (lf 6198808653873847435288) (lf 87420906365067) (lf 87420906365067)) (node (lf 12819292327) (lf 130855171833889) (lf 12819292327) (lf 12819292327)) (node (lf 65426781003799) (lf 1071964473789022234) (lf 65426781003799) (lf 65426781003799)) (lf 2105599)) (node (node (lf 1269787) (lf 6862999529118679597084) (lf 1269787) (lf 1269787)) (node (lf 12819325087) (lf 91268592222216) (lf 12819325087) (lf 12819325087)) (node (lf 8389369947) (lf 1071964474594328614) (lf 8389369947) (lf 8389369947)) (lf 3408169)) (node (node (lf 125906229469349) (lf 8043708244528061857822) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729796874311) (lf 107761535320076) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241445) (lf 137455463907446) (lf 15638241445) (lf 15638241445)) (lf 3260777))) (node (node (node (lf 109962438246537) (lf 1080981571400237142) (lf 109962438246537) (lf 109962438246537)) (node (lf 7583703081) (lf 111060741005334) (lf 7583703081) (lf 7583703081)) (node (lf 5436448841) (lf 137454926544910) (lf 5436448841) (lf 5436448841)) (lf 136905775308983)) (node (node (lf 82209907429036952849055752) (lf 7895918115857467949080) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12416639129) (lf 1044950573076250706) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002144061571270) (lf 135250265948186) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3482023)) (node (node (lf 120407194820747) (lf 9150566931048665137180) (lf 120407194820747) (lf 120407194820747)) (node (lf 1564857) (lf 137452510576648) (lf 1564857) (lf 1564857)) (node (lf 16980353181) (lf 9076689904751377694788) (lf 16980353181) (lf 16980353181)) (lf 3350935)) (node (node (lf 1384489) (lf 8043618185729653817398) (lf 1384489) (lf 1384489)) (node (lf 114912455598217) (lf 115458116829196) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835899561) (lf 16376512628) (lf 136904835899561) (lf 136904835899561)) (lf 3211639))) (node (node (node (lf 909811796654784651) (lf 7600761199080276983824) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 16241836212) (lf 891802896977936420) (lf 16241836212) (lf 16241836212)) (node (lf 50033618231379) (lf 1071964473520586774) (lf 50033618231379) (lf 50033618231379)) (lf 9445854497302006923448)) (node (node (lf 12080873624) (lf 6420178592157042720796) (lf 12080873624) (lf 12080873624)) (node (lf 138001528610971) (lf 5682227753418909384712) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564384921) (lf 909835987386417188) (lf 14564384921) (lf 14564384921)) (lf 3490065)) (node (node (lf 8117414157133615939724) (lf 8043555122140730982430) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1613893) (lf 78074720927756) (lf 1613893) (lf 1613893)) (node (lf 14967038111) (lf 16778821700) (lf 14967038111) (lf 14967038111)) (lf 3293511)) (node (node (lf 97318121808009) (lf 738678858701897736) (lf 97318121808009) (lf 97318121808009)) (node (lf 8043708269824413548682) (lf 7231799294908138962958) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1144046262788145326) (lf 3473789))) (node (node (node (lf 112710479093899) (lf 8855148803294062952464) (lf 112710479093899) (lf 112710479093899)) (node (lf 12416622757) (lf 1107976778603741222) (lf 12416622757) (lf 12416622757)) (node (lf 121510330785989) (lf 1071984264730181654) (lf 121510330785989) (lf 121510330785989)) (lf 1153060609606975676)) (node (node (lf 118209782161559) (lf 7895963154052764991516) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685058221) (lf 78074452492296) (lf 12685058221) (lf 12685058221)) (node (lf 138003542139035) (lf 9076743930354720194596) (lf 138003542139035) (lf 138003542139035)) (lf 3391773)) (node (node (lf 270365) (lf 9371765731446508404766) (lf 270365) (lf 270365)) (node (lf 1026937276964839618) (lf 84671790792716) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 2105567) (lf 9076897071433748742214) (lf 2105567) (lf 2105567)) (lf 3342675)) (node (node (lf 1342104577880981514) (lf 945844441829752844) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 990906280989769924) (lf 7748371179367729233934) (lf 990906280989769924) (lf 990906280989769924)) (lf 2023667) (lf 954870333050617872)))) (node (node (node (node (lf 22541666230281) (lf 878300893987373086) (lf 22541666230281) (lf 22541666230281)) (node (lf 131403384938639) (lf 111060204134414) (lf 131403384938639) (lf 131403384938639)) (node (lf 131406606491847) (lf 115458251046926) (lf 131406606491847) (lf 131406606491847)) (lf 9298276040563618382004)) (node (node (lf 113810124972175) (lf 6862891440528599253016) (lf 113810124972175) (lf 113810124972175)) (node (lf 16577388711) (lf 115462278226002) (lf 16577388711) (lf 16577388711)) (node (lf 119311441748119) (lf 8560181047596826542106) (lf 119311441748119) (lf 119311441748119)) (lf 3162371)) (node (node (lf 50029725442059) (lf 7379535384781250838556) (lf 50029725442059) (lf 50029725442059)) (node (lf 17114325175) (lf 9076680864566774104072) (lf 17114325175) (lf 17114325175)) (node (lf 6241820701) (lf 1107996570148585510) (lf 6241820701) (lf 6241820701)) (lf 3522857)) (node (node (lf 125356406571173) (lf 9150548917749667250206) (lf 125356406571173) (lf 125356406571173)) (node (lf 99135754527527676485877768) (lf 909835985775804428) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1099005867796758692) (lf 134154512400466) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3375473))) (node (node (node (lf 1006739467) (lf 6346364587667236257808) (lf 1006739467) (lf 1006739467)) (node (lf 11879702673) (lf 738675003700289562) (lf 11879702673) (lf 11879702673)) (node (lf 7583965201) (lf 84672461881366) (lf 7583965201) (lf 7583965201)) (lf 1144050661371822262)) (node (node (lf 114908697059465) (lf 6715371531134182948888) (lf 114908697059465) (lf 114908697059465)) (node (lf 16711622837) (lf 137453047652434) (lf 16711622837) (lf 16711622837)) (node (lf 9076798002144061472918) (lf 909818395200110628) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3178761)) (node (node (lf 981886983818403978) (lf 6641584558137745408030) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1548473) (lf 1071984263790657544) (lf 1548473) (lf 1548473)) (node (lf 6376087583) (lf 130855441301572) (lf 6376087583) (lf 6376087583)) (lf 3473729)) (node (node (lf 57727112224777) (lf 8043699252721969889338) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035209) (lf 15973056524) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789159081) (lf 16779231350) (lf 132506789159081) (lf 132506789159081)) (lf 3342711))) (node (node (node (lf 24740152582149) (lf 8855139796094808195088) (lf 24740152582149) (lf 24740152582149)) (node (lf 1387141674337476644) (lf 945846092506480676) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 981902380739748034) (lf 108861718052886) (lf 981902380739748034) (lf 981902380739748034)) (lf 140204578857147)) (node (node (lf 14228553884) (lf 7526983236581629083676) (lf 14228553884) (lf 14228553884)) (node (lf 4094124077) (lf 909804099669688328) (lf 4094124077) (lf 4094124077)) (node (lf 16711885001) (lf 9002902910864219226148) (lf 16711885001) (lf 16711885001)) (lf 3277079)) (node (node (lf 52228882915351) (lf 7527055295275178770462) (lf 52228882915351) (lf 52228882915351)) (node (lf 46734412128261) (lf 7231799293808627335180) (lf 46734412128261) (lf 46734412128261)) (node (lf 778329) (lf 130855441317958) (lf 778329) (lf 778329)) (lf 3490121)) (node (node (lf 6789194545579406164104) (lf 639588115115261964) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1679437) (lf 82472901722126) (lf 1679437) (lf 1679437)) (lf 13577380161131920359472) (lf 3383707))) (node (node (node (lf 774704907479523466) (lf 6715389541134645952528) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1499191) (lf 111063828299809) (lf 1499191) (lf 1499191)) (node (lf 14295916741) (lf 135249997512726) (lf 14295916741) (lf 14295916741)) (lf 1720445434923302974)) (node (node (lf 117659959230615) (lf 7600833263271384809500) (lf 117659959230615) (lf 117659959230615)) (node (lf 16980091037) (lf 909809597227909128) (lf 16980091037) (lf 16980091037)) (node (lf 138003676356811) (lf 9076843009546522525732) (lf 138003676356811) (lf 138003676356811)) (lf 3195173)) (node (node (lf 1319069) (lf 7822257243650597011486) (lf 1319069) (lf 1319069)) (node (lf 179226167279687) (lf 909817294077853708) (lf 179226167279687) (lf 179226167279687)) (node (lf 1810593) (lf 15570911336) (lf 1810593) (lf 1810593)) (lf 3391835)) (node (node (lf 11068316686594672459788) (lf 10805673996) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1695823) (lf 9076536752677232869390) (lf 1695823) (lf 1695823)) (lf 2007157) (lf 878288798956634136))))) (node (node (node (node (node (lf 1597579) (lf 878304192119652376) (lf 1597579) (lf 1597579)) (node (lf 96768634421388) (lf 693632410155433998) (lf 96768634421388) (lf 96768634421388)) (node (lf 114912858300615) (lf 107761669537806) (lf 114912858300615) (lf 114912858300615)) (lf 1675405039931916340)) (node (node (lf 1171471) (lf 9297933711458680799248) (lf 1171471) (lf 1171471)) (node (lf 65424633159703) (lf 111063963279430) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443416773) (lf 7305649328194964455450) (lf 16443416773) (lf 16443416773)) (lf 9445881521099733975230)) (node (node (lf 84628054252200188107210760) (lf 6862972507520915324956) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228309023) (lf 909817293809418248) (lf 4228309023) (lf 4228309023)) (node (lf 138003407790235) (lf 16778559524) (lf 138003407790235) (lf 138003407790235)) (lf 3162407)) (node (node (lf 24741763391493) (lf 9297996769550045495326) (lf 24741763391493) (lf 24741763391493)) (node (lf 117661167575234) (lf 9002749775282748817420) (lf 117661167575234) (lf 117661167575234)) (node (lf 9445732885817342951584) (lf 16376217716) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3440993))) (node (node (node (lf 9740205152083657170948) (lf 963877533244899358) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1071961176664227982) (lf 10805690382) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8781587041621250719886) (lf 1126027459721756686) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 69827109511255)) (node (node (lf 927828394321764490) (lf 8043483061248158040088) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3825655833) (lf 1654945) (lf 3825655833) (lf 3825655833)) (node (lf 122609976631447) (lf 115459056353306) (lf 122609976631447) (lf 122609976631447)) (lf 3260675)) (node (node (lf 10404368998033204142090) (lf 8855274910680699322396) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 516145) (lf 1126008767621152776) (lf 516145) (lf 516145)) (node (lf 16980353243) (lf 134151559610406) (lf 16980353243) (lf 16980353243)) (lf 3506477)) (node (node (lf 161631833489447) (lf 7896026211044618059816) (lf 161631833489447) (lf 161631833489447)) (node (lf 110514274869385) (lf 945866981818122252) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500509225) (lf 134155988795496) (lf 66527500509225) (lf 66527500509225)) (lf 3506545))) (node (node (node (lf 221195) (lf 8043465042451602014224) (lf 221195) (lf 221195)) (node (lf 11879653521) (lf 945844442769276954) (lf 11879653521) (lf 11879653521)) (node (lf 14027432137) (lf 90170020102166) (lf 14027432137) (lf 14027432137)) (lf 113643749955258445950812216)) (node (node (lf 6493974569610265067656) (lf 8855256894083166552088) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 4228341787) (lf 16510099574) (lf 4228341787) (lf 4228341787)) (node (lf 5973385289) (lf 7748515306650433257508) (lf 5973385289) (lf 5973385289)) (lf 3293453)) (node (node (lf 10478164998020239958028) (lf 8043537107742221467678) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1450145) (lf 9076897037348888281096) (lf 1450145) (lf 1450145)) (node (lf 8523603999) (lf 1071972173189103684) (lf 8523603999) (lf 8523603999)) (lf 3195205)) (node (node (lf 101716168335525) (lf 9298140900131284402234) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560262142083443769480) (lf 1108016359613054988) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 140203907735759) (lf 3506553))) (node (node (node (lf 80999653353768227677749252) (lf 6641539514444890226704) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16443187381) (lf 130852890877988) (lf 16443187381) (lf 16443187381)) (node (lf 48933972369477) (lf 130855440924694) (lf 48933972369477) (lf 48933972369477)) (lf 1135045111048782010)) (node (node (lf 47832447049751) (lf 8855148809891132719132) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094009373) (lf 9002641686692668473352) (lf 4094009373) (lf 4094009373)) (node (lf 52232909905947) (lf 130855441039396) (lf 52232909905947) (lf 52232909905947)) (lf 3473689)) (node (node (lf 7010483411371519295630) (lf 7379508364282998194206) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1459212463857246212) (lf 9002686724887965515788) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1056857) (lf 127556637229126) (lf 1056857) (lf 1056857)) (lf 3457359)) (node (node (lf 8560118009301034107016) (lf 1157515273583230988) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912724082885) (lf 7305604285601620901902) (lf 114912724082885) (lf 114912724082885)) (lf 1153054011328954544) (lf 3539327)))) (node (node (node (node (lf 4630585349) (lf 900827138327379996) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 738668412871671822) (lf 1433647) (lf 1433647)) (node (lf 114912858267791) (lf 108861181181966) (lf 114912858267791) (lf 114912858267791)) (lf 139104933028021)) (node (node (lf 43433863667727) (lf 7896125277042280857616) (lf 43433863667727) (lf 43433863667727)) (node (lf 16577405111) (lf 13288128545) (lf 16577405111) (lf 16577405111)) (node (lf 65426915254343) (lf 1125990077131161626) (lf 65426915254343) (lf 65426915254343)) (lf 1056893)) (node (node (lf 12416393353) (lf 7895990175650529263644) (lf 12416393353) (lf 12416393353)) (node (lf 8523341855) (lf 1071946880394756104) (lf 8523341855) (lf 8523341855)) (node (lf 9224371956933029609626) (lf 1126035157779660836) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3309863)) (node (node (lf 1315079681179164676) (lf 7896125284738862252062) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 48933166964805) (lf 7305793435686459179020) (lf 48933166964805) (lf 48933166964805)) (node (lf 16242213058) (lf 135255903780982) (lf 16242213058) (lf 16242213058)) (lf 3539297))) (node (node (node (lf 110512261243017) (lf 963877534318641198) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288702993) (lf 738672804677034006) (lf 3288702993) (lf 3288702993)) (node (lf 5436465229) (lf 16778379278) (lf 5436465229) (lf 5436465229)) (lf 1684415537855774774)) (node (node (lf 9346855575561) (lf 6641539518842936737816) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120639513) (lf 135253487263862) (lf 8120639513) (lf 8120639513)) (node (lf 135804653068487) (lf 1126027460527063066) (lf 135804653068487) (lf 135804653068487)) (lf 3350935)) (node (node (lf 102814874558603) (lf 8043699236229295472668) (lf 102814874558603) (lf 102814874558603)) (node (lf 401441) (lf 130855440809992) (lf 401441) (lf 401441)) (node (lf 14832803997) (lf 909835989533900868) (lf 14832803997) (lf 14832803997)) (lf 3473717)) (node (node (lf 11678318759) (lf 9150548925446248644652) (lf 11678318759) (lf 11678318759)) (node (lf 119310502125705) (lf 1098989369148997644) (lf 119310502125705) (lf 119310502125705)) (node (lf 136905372803301) (lf 137454927282280) (lf 136905372803301) (lf 136905372803301)) (lf 3309941))) (node (node (node (lf 10403045515) (lf 6420169578360718196752) (lf 10403045515) (lf 10403045515)) (node (lf 12550856885) (lf 747687708901818404) (lf 12550856885) (lf 12550856885)) (node (lf 14027399313) (lf 91269531746326) (lf 14027399313) (lf 14027399313)) (lf 136905775456441)) (node (node (lf 14295474329) (lf 8855401009271242670104) (lf 14295474329) (lf 14295474329)) (node (lf 138001394393243) (lf 135255903445110) (lf 138001394393243) (lf 138001394393243)) (node (lf 14564384981) (lf 9002893903664964468772) (lf 14564384981) (lf 14564384981)) (lf 3293455)) (node (node (lf 103914386186381) (lf 7527046288075924013086) (lf 103914386186381) (lf 103914386186381)) (node (lf 1630403) (lf 7231763265011608305676) (lf 1630403) (lf 1630403)) (node (lf 14967070879) (lf 1071984267817189444) (lf 14967070879) (lf 14967070879)) (lf 3162439)) (node (node (lf 128104984289447) (lf 725156514947497992) (lf 128104984289447) (lf 128104984289447)) (node (lf 120410282221707) (lf 1126035156169048076) (lf 120410282221707) (lf 120410282221707)) (lf 139654084813006) (lf 3391869))) (node (node (node (lf 95117487743115) (lf 7822131135164449013776) (lf 95117487743115) (lf 95117487743115)) (node (lf 1482917) (lf 1044926383820439590) (lf 1482917) (lf 1482917)) (node (lf 12544308438262711230532) (lf 115458787917846) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 1711438235534327868)) (node (node (lf 10256777044239291973655) (lf 6420223628153316507676) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 12685107373) (lf 909805199181332488) (lf 12685107373) (lf 12685107373)) (node (lf 138003542139091) (lf 8560235096289913225252) (lf 138003542139091) (lf 138003542139091)) (lf 3244315)) (node (node (lf 8191210140627843072142) (lf 8043600158137004769310) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 954875284611965122) (lf 7305604284502109274124) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1827037) (lf 16778838086) (lf 1827037) (lf 1827037)) (lf 3195219)) (node (node (lf 483373) (lf 891789696731193356) (lf 483373) (lf 483373)) (node (lf 121509793849485) (lf 7231862345302922264590) (lf 121509793849485) (lf 121509793849485)) (lf 2007283) (lf 878294295977984016)))) (node (node (node (node (lf 9592613182895642705925) (lf 1080971123422527516) (lf 9592613182895642705925) (lf 9592613182895642705925)) (node (lf 131403519221927) (lf 882783600947789838) (lf 131403519221927) (lf 131403519221927)) (node (lf 113813078204559) (lf 13557153806) (lf 113813078204559) (lf 113813078204559)) (lf 139104664461525)) (node (node (lf 96216999387275) (lf 6346382606463792283672) (lf 96216999387275) (lf 96216999387275)) (node (lf 12819292311) (lf 130855172579398) (lf 12819292311) (lf 12819292311)) (node (lf 65426780905495) (lf 1126007669317468186) (lf 65426780905495) (lf 65426780905495)) (lf 2105597)) (node (node (lf 32437673631771) (lf 8043591149838238384156) (lf 32437673631771) (lf 32437673631771)) (node (lf 17114325179) (lf 909834885995724808) (lf 17114325179) (lf 17114325179)) (node (lf 6241869853) (lf 108862791794726) (lf 6241869853) (lf 6241869853)) (lf 3424553)) (node (node (lf 98967590600869) (lf 8043735266125826129950) (lf 98967590600869) (lf 98967590600869)) (node (lf 57730333745223) (lf 1071964472849498124) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443547845) (lf 127557442535506) (lf 16443547845) (lf 16443547845)) (lf 3309929))) (node (node (node (lf 109962438312073) (lf 5756068777307456864272) (lf 109962438312073) (lf 109962438312073)) (node (lf 7583703057) (lf 945838390623084566) (lf 7583703057) (lf 7583703057)) (node (lf 7583965261) (lf 1126034056791621646) (lf 7583965261) (lf 7583965261)) (lf 140204310421719)) (node (node (lf 79724190736521) (lf 8043492068447412797464) (lf 79724190736521) (lf 79724190736521)) (node (lf 16711622839) (lf 14094180434) (lf 16711622839) (lf 16711622839)) (node (lf 8191327264458147414166) (lf 16778477594) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3514795)) (node (node (lf 837756402579759242) (lf 9298140883638609985564) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1564849) (lf 115457848393736) (lf 1564849) (lf 1564849)) (node (lf 6376087639) (lf 945866985576218692) (lf 6376087639) (lf 6376087639)) (lf 3375425)) (node (node (lf 22542605918217) (lf 8855401025763917086774) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906181) (lf 9002956940865608237068) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108474212521) (lf 16510730358) (lf 128108474212521) (lf 128108474212521)) (lf 3252619))) (node (node (node (lf 1155085) (lf 7822122127965194256400) (lf 1155085) (lf 1155085)) (node (lf 16241868980) (lf 111061680554017) (lf 16241868980) (lf 16241868980)) (node (lf 185823237144659) (lf 9076680872263355498518) (lf 185823237144659) (lf 185823237144659)) (lf 9445854496202495295672)) (node (node (lf 14228357272) (lf 6641539521041959993372) (lf 14228357272) (lf 14228357272)) (node (lf 16845856923) (lf 6051162634893771505672) (lf 16845856923) (lf 16845856923)) (node (lf 14564368585) (lf 7748524313849688014884) (lf 14564368585) (lf 14564368585)) (lf 3522833)) (node (node (lf 1302559) (lf 8855211861385427648542) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 1071934786035105804) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587343) (lf 945866985710436422) (lf 17114587343) (lf 17114587343)) (lf 3342663)) (node (node (lf 101716168319113) (lf 747686057956655112) (lf 101716168319113) (lf 101716168319113)) (node (lf 927853687049044106) (lf 7305586271203111387150) (lf 927853687049044106) (lf 927853687049044106)) (lf 139654017433774) (lf 3506557))) (node (node (node (lf 112711552835723) (lf 9297870661063897497616) (lf 112711552835723) (lf 112711552835723)) (node (lf 12685058213) (lf 137450093854753) (lf 12685058213) (lf 12685058213)) (node (lf 134705007206611) (lf 1126027460258627606) (lf 134705007206611) (lf 134705007206611)) (lf 1153060609606779068)) (node (node (lf 118209782210711) (lf 8043537106642709839900) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058205) (lf 9002650693891923230728) (lf 12685058205) (lf 12685058205)) (node (lf 122610245066955) (lf 1126015366570065956) (lf 122610245066955) (lf 122610245066955)) (lf 3490077)) (node (node (lf 270361) (lf 7379535385880762466334) (lf 270361) (lf 270361)) (node (lf 1630279) (lf 1071941383104970764) (lf 1630279) (lf 1630279)) (node (lf 1826977) (lf 1126035160061362246) (lf 1826977) (lf 1826977)) (lf 3391829)) (node (node (lf 1417261) (lf 1157540562351046668) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 8560027918612425900046) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16846315731) (lf 963877532305375248)))) (node (node (node (node (lf 40133852274697) (lf 878304192522305566) (lf 40133852274697) (lf 40133852274697)) (node (lf 855780697969049742) (lf 111061480095758) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 122609439662223) (lf 9002956941965119864846) (lf 122609439662223) (lf 122609439662223)) (lf 9150688575524852891828)) (node (node (lf 113811198713999) (lf 7379400274593406222360) (lf 113811198713999) (lf 113811198713999)) (node (lf 16577388695) (lf 127556905664545) (lf 16577388695) (lf 16577388695)) (node (lf 135804250415303) (lf 108861986488346) (lf 135804250415303) (lf 135804250415303)) (lf 3187075)) (node (node (lf 50031738724379) (lf 7600896313666168111132) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819226783) (lf 1126007668109508616) (lf 12819226783) (lf 12819226783)) (node (lf 6241755165) (lf 115459861659686) (lf 6241755165) (lf 6241755165)) (lf 3162411)) (node (node (lf 1368103) (lf 8855419026968287068190) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485861384) (lf 7748524300655548481548) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1908841) (lf 135254024044626) (lf 1908841) (lf 1908841)) (lf 3408241))) (node (node (node (lf 1812045835) (lf 6420151563962208682000) (lf 1812045835) (lf 1812045835)) (node (lf 16174686383) (lf 738678859909857306) (lf 16174686383) (lf 16174686383)) (node (lf 14027448525) (lf 7231862349700968775702) (lf 14027448525) (lf 14027448525)) (lf 1117028513516011702)) (node (node (lf 114910844559503) (lf 7895963151853741735960) (lf 114910844559503) (lf 114910844559503)) (node (lf 12416524441) (lf 130857454280808) (lf 12416524441) (lf 12416524441)) (node (lf 9076798001593970114710) (lf 91270471270436) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3211529)) (node (node (lf 981886983952621706) (lf 6715371534432717832222) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1548465) (lf 15973023752) (lf 1548465) (lf 1548465)) (node (lf 6376054863) (lf 1098989372907094084) (lf 6376054863) (lf 6376054863)) (lf 3506497)) (node (node (lf 89462576903014139050622984) (lf 8043708259921224646714) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 128107668906121) (lf 134149814779916) (lf 128107668906121) (lf 128107668906121)) (node (lf 136904835670185) (lf 1108019664724607092) (lf 136904835670185) (lf 136904835670185)) (lf 3408249))) (node (node (node (lf 24740957921293) (lf 9371648630159615164432) (lf 24740957921293) (lf 24740957921293)) (node (lf 1387172460931514421) (lf 1044925284308811812) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 1089988771796639938) (lf 1071965573032230934) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 140204578660539)) (node (node (lf 1237015) (lf 7600770212876601507868) (lf 1237015) (lf 1237015)) (node (lf 4094124061) (lf 7748263089678137262088) (lf 4094124061) (lf 4094124061)) (node (lf 14564270233) (lf 9076689887159191650340) (lf 14564270233) (lf 14564270233)) (lf 3293463)) (node (node (lf 34636696870927) (lf 7822203200455068467230) (lf 34636696870927) (lf 34636696870927)) (node (lf 1459212463857270853) (lf 909809597496344588) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 778321) (lf 1098989373041311814) (lf 778321) (lf 778321)) (lf 3457357)) (node (node (lf 8560118009301034123428) (lf 725157614727577612) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 44535388872717) (lf 1071939184215900174) (lf 44535388872717) (lf 44535388872717)) (lf 13577380161131920359472) (lf 3408255))) (node (node (node (lf 918820095555379338) (lf 7600833256674315042832) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 31339772698647) (lf 111063829061700) (lf 31339772698647) (lf 31339772698647)) (node (lf 16443416787) (lf 16778444822) (lf 16443416787) (lf 16443416787)) (lf 14093889002893308837950)) (node (node (lf 963870386419859607) (lf 7895981168451274506268) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4228341815) (lf 82472499068936) (lf 4228341815) (lf 4228341815)) (node (lf 138003676356763) (lf 1126027461198151716) (lf 138003676356763) (lf 138003676356763)) (lf 3227941)) (node (node (lf 1319065) (lf 7896044219945569435678) (lf 1319065) (lf 1319065)) (node (lf 179226167328839) (lf 7748371178268217606156) (lf 179226167328839) (lf 179226167328839)) (node (lf 1777873) (lf 130857454616680) (lf 1777873) (lf 1777873)) (lf 3490139)) (node (node (lf 97318390243469) (lf 130852689379340) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523106831) (lf 1125990076325855246) (lf 44535523106831) (lf 44535523106831)) (lf 68727597867093) (lf 878294296514854936))))) (node (node (node (node (node (lf 1589386) (lf 963877532842246168) (lf 1589386) (lf 1589386)) (node (lf 103365905588364) (lf 725164211931660302) (lf 103365905588364) (lf 103365905588364)) (node (lf 131405666967755) (lf 1071964472983715854) (lf 131405666967755) (lf 131405666967755)) (lf 139104664576213)) (node (node (lf 25840603766799) (lf 7527055287578597376016) (lf 25840603766799) (lf 25840603766799)) (node (lf 11437512784544570728470) (lf 111063963017286) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 9003002018649834406084) (lf 7748371185964799000602) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9445881521099197104318)) (node (node (lf 10330573028833030774792) (lf 7379481341585722294300) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8523341879) (lf 7748371176069194350600) (lf 8523341879) (lf 8523341879)) (node (lf 9224371956933029675210) (lf 1099009161968910372) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3211559)) (node (node (lf 29139809902597) (lf 9371783745845017919518) (lf 29139809902597) (lf 29139809902597)) (node (lf 117661570228418) (lf 9076536751577721241612) (lf 117661570228418) (lf 117661570228418)) (node (lf 1990885) (lf 16510435446) (lf 1990885) (lf 1990885)) (lf 3473761))) (node (node (node (lf 92919001391241) (lf 981891931754414110) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288719377) (lf 130852689395726) (lf 3288719377) (lf 3288719377)) (node (lf 8781650092566125297806) (lf 15973072910) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 66528440148023)) (node (node (lf 927837190414786698) (lf 6198817661073102192664) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 3825639449) (lf 2105546) (lf 3825639449) (lf 3825639449)) (node (lf 135804116164807) (lf 1071972170370531354) (lf 135804116164807) (lf 135804116164807)) (lf 3293443)) (node (node (lf 10404369013426501148682) (lf 9150422815860589019164) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 516129) (lf 945866981549686792) (lf 516129) (lf 516129)) (node (lf 14832853149) (lf 135251071254566) (lf 14832853149) (lf 14832853149)) (lf 3457327)) (node (node (lf 161631833538599) (lf 8043618178033072422952) (lf 161631833538599) (lf 161631833538599)) (node (lf 128107132035271) (lf 1044946173620453388) (lf 128107132035271) (lf 128107132035271)) (node (lf 1621361844068098120) (lf 135255500439656) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3539313))) (node (node (node (lf 9597722763) (lf 9297843639466133225488) (lf 9597722763) (lf 9597722763)) (node (lf 16174686377) (lf 1157540563290570778) (lf 16174686377) (lf 16174686377)) (node (lf 16174948557) (lf 1071946881334280214) (lf 16174948557) (lf 16174948557)) (lf 113643749955258445145505848)) (node (node (lf 7674566190327676371080) (lf 9150404799263056248856) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1414164371881811994) (lf 17248993398) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 5973385241) (lf 8560172045895129923620) (lf 5973385241) (lf 5973385241)) (lf 3211535)) (node (node (lf 10537361549) (lf 6641602572536254922782) (lf 10537361549) (lf 10537361549)) (node (lf 2105521) (lf 1126034056388968456) (lf 2105521) (lf 2105521)) (node (lf 14967070935) (lf 9076743947946906239044) (lf 14967070935) (lf 14967070935)) (lf 3260741)) (node (node (lf 92919941079177) (lf 9371927876426256826426) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443753096) (lf 137454926528524) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 140203907735727) (lf 3539321))) (node (node (node (lf 81000834017446539126980612) (lf 6862900443329807499280) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12685058213) (lf 882796790993436705) (lf 12685058213) (lf 12685058213)) (node (lf 51132995625029) (lf 1098989369820086294) (lf 51132995625029) (lf 51132995625029)) (lf 1144052310303523002)) (node (node (lf 1252030385236410391) (lf 9150296715071022415900) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8389107757) (lf 9076428662987640897544) (lf 8389107757) (lf 8389107757)) (node (lf 12765570287955625000986) (lf 1098989370759610404) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3490073)) (node (node (lf 8191075032088930599054) (lf 7896017198347805163550) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 117111747322053) (lf 1125982379610128396) (lf 117111747322053) (lf 117111747322053)) (node (lf 729121) (lf 15973531718) (lf 729121) (lf 729121)) (lf 3490127)) (node (node (lf 3959808045) (lf 747686058225090572) (lf 3959808045) (lf 3959808045)) (node (lf 114912724082829) (lf 7748326143371455447054) (lf 114912724082829) (lf 114912724082829)) (lf 16577896691) (lf 878285499884830736)))) (node (node (node (node (lf 2483134469) (lf 927848736091652124) (lf 2483134469) (lf 2483134469)) (node (lf 3154436111) (lf 747686058359308302) (lf 3154436111) (lf 3154436111)) (node (lf 131405666967695) (lf 1071965572495360014) (lf 131405666967695) (lf 131405666967695)) (lf 136905641205973)) (node (node (lf 9961448981879765196810) (lf 9150548910053085855760) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 101717107859607) (lf 13288874054) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426781003847) (lf 91269800181786) (lf 65426781003847) (lf 65426781003847)) (lf 1056889)) (node (node (lf 14563877001) (lf 8043564128240474112028) (lf 14563877001) (lf 14563877001)) (node (lf 12819325111) (lf 1125990075923202056) (lf 12819325111) (lf 12819325111)) (node (lf 6241869909) (lf 8560172046994641551398) (lf 6241869909) (lf 6241869909)) (lf 3326247)) (node (node (lf 1315079681447600132) (lf 8043699237328807100446) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 57729259987013) (lf 909834886264160268) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443580645) (lf 16779165898) (lf 16443580645) (lf 16443580645)) (lf 3178857))) (node (node (node (lf 92369178460297) (lf 963877535123947578) (lf 92369178460297) (lf 92369178460297)) (node (lf 7583703085) (lf 882787994900373526) (lf 7583703085) (lf 7583703085)) (node (lf 5436465225) (lf 1099009160492515342) (lf 5436465225) (lf 5436465225)) (lf 140204444672215)) (node (node (lf 82209907429036952849072140) (lf 6862900447727854010392) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416639157) (lf 16778870817) (lf 12416639157) (lf 12416639157)) (node (lf 122609976533143) (lf 15973171226) (lf 122609976533143) (lf 122609976533143)) (lf 3449251)) (node (node (lf 120407060603019) (lf 8043708243428550230044) (lf 120407060603019) (lf 120407060603019)) (node (lf 96718788214909369626001440) (lf 1098989368880562184) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353229) (lf 108864805060676) (lf 16980353229) (lf 16980353229)) (lf 3359031)) (node (node (lf 12215189671) (lf 8043618181331607306286) (lf 12215189671) (lf 12215189671)) (node (lf 128106595147913) (lf 1107996568403755020) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789388489) (lf 1126034062831419496) (lf 132506789388489) (lf 132506789388489)) (lf 3342709))) (node (node (node (lf 13624270987) (lf 6862891436130552741904) (lf 13624270987) (lf 13624270987)) (node (lf 12483739828) (lf 882795691481792545) (lf 12483739828) (lf 12483739828)) (node (lf 16174948497) (lf 909834886935248918) (lf 16174948497) (lf 16174948497)) (lf 9445854497302812360888)) (node (node (lf 14295670937) (lf 6198817663272125448220) (lf 14295670937) (lf 14295670937)) (node (lf 12819325083) (lf 5239505895649074839560) (lf 12819325083) (lf 12819325083)) (node (lf 14564384969) (lf 9076680879959936892964) (lf 14564384969) (lf 14564384969)) (lf 3440913)) (node (node (lf 12684861581) (lf 7822194193255813709854) (lf 12684861581) (lf 12684861581)) (node (lf 1663171) (lf 7748272099076415275020) (lf 1663171) (lf 1663171)) (node (lf 14967038159) (lf 15973515332) (lf 14967038159) (lf 14967038159)) (lf 3211591)) (node (node (lf 101716168335497) (lf 725157614459142152) (lf 101716168335497) (lf 101716168335497)) (node (lf 120410416439435) (lf 5682272792713718054926) (lf 120410416439435) (lf 120410416439435)) (lf 139654084812974) (lf 3416479))) (node (node (node (lf 112709673787531) (lf 7895918111459421437968) (lf 112709673787531) (lf 112709673787531)) (node (lf 16443154597) (lf 11140382753) (lf 16443154597) (lf 16443154597)) (node (lf 119311307530437) (lf 1126015365630541846) (lf 119311307530437) (lf 119311307530437)) (lf 14020102025498824769596)) (node (node (lf 1252047979033116695) (lf 6862945485923151052828) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12685107357) (lf 7748272096877392019464) (lf 12685107357) (lf 12685107357)) (node (lf 121510733439131) (lf 115459727441956) (lf 121510733439131) (lf 121510733439131)) (lf 3277083)) (node (node (lf 1318945) (lf 8855256897381701435422) (lf 1318945) (lf 1318945)) (node (lf 1026932878649893058) (lf 7748326142271943819276) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1827033) (lf 1108016363505369158) (lf 1827033) (lf 1827033)) (lf 3277139)) (node (node (lf 368651) (lf 891801246301208588) (lf 368651) (lf 368651)) (node (lf 114912724033677) (lf 7305649321597894688782) (lf 114912724033677) (lf 114912724033677)) (lf 16846348531) (lf 878296495001272336)))) (node (node (node (node (lf 1122313) (lf 878294296917508126) (lf 1122313) (lf 1122313)) (node (lf 131403519221903) (lf 891790796242821134) (lf 131403519221903) (lf 131403519221903)) (node (lf 131406606491851) (lf 130855440859150) (lf 131406606491851) (lf 131406606491851)) (lf 139104664461493)) (node (node (lf 113809185431691) (lf 6420169582758764707864) (lf 113809185431691) (lf 113809185431691)) (node (lf 16577454263) (lf 1107994370789785670) (lf 16577454263) (lf 16577454263)) (node (lf 119311441748167) (lf 909835986715328538) (lf 119311441748167) (lf 119311441748167)) (lf 2105593)) (node (node (lf 50029859676187) (lf 6863008536317934354460) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819292335) (lf 8560172030501967134728) (lf 12819292335) (lf 12819292335)) (node (lf 6241820749) (lf 13557350438) (lf 6241820749) (lf 6241820749)) (lf 3457321)) (node (node (lf 125355869667493) (lf 8043744273325080887326) (lf 125355869667493) (lf 125355869667493)) (node (lf 57729259986953) (lf 9076680866765797359628) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 1071984268756713554) (lf 16443547813) (lf 16443547813)) (lf 3342697))) (node (node (node (lf 900812294652559497) (lf 5829855753602429288464) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11879702701) (lf 10805755926) (lf 11879702701) (lf 11879702701)) (node (lf 7583965257) (lf 1126035156303265806) (lf 7583965257) (lf 7583965257)) (lf 140204310192311)) (node (node (lf 97316511015053) (lf 8855148807692109463576) (lf 97316511015053) (lf 97316511015053)) (node (lf 12416622761) (lf 17248698450) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061571222) (lf 137454926643226) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3547567)) (node (node (lf 981871590655615114) (lf 9371927859933582409756) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1564833) (lf 1071972169162571784) (lf 1564833) (lf 1564833)) (node (lf 6376087631) (lf 1044946177378549828) (lf 6376087631) (lf 6376087631)) (lf 3408193)) (node (node (lf 57727112241189) (lf 9150548930943806783542) (lf 57727112241189) (lf 57727112241189)) (node (lf 119310502109321) (lf 127552744914956) (lf 119310502109321) (lf 119310502109321)) (node (lf 136905372803273) (lf 2048238) (lf 136905372803273) (lf 136905372803273)) (lf 3277175))) (node (node (node (lf 42334217674763) (lf 7895909104260166680592) (lf 42334217674763) (lf 42334217674763)) (node (lf 16241868982) (lf 111061681578020) (lf 16241868982) (lf 16241868982)) (node (lf 185823505580115) (lf 1126007669049032726) (lf 185823505580115) (lf 185823505580115)) (lf 139105067032763)) (node (node (lf 116560313417880) (lf 6862900449926877265948) (lf 116560313417880) (lf 116560313417880)) (node (lf 1126004373065261210) (lf 7231754255613330292744) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16711885013) (lf 108862657576996) (lf 16711885013) (lf 16711885013)) (lf 3211543)) (node (node (lf 17044242358287) (lf 6862972508620426952734) (lf 17044242358287) (lf 17044242358287)) (node (lf 42336097181701) (lf 1125977981563551756) (lf 42336097181701) (lf 42336097181701)) (node (lf 14966972575) (lf 1044946177512767558) (lf 14966972575) (lf 14966972575)) (lf 3424585)) (node (node (lf 128104447385737) (lf 945844441561317384) (lf 128104447385737) (lf 128104447385737)) (node (lf 981896882577490058) (lf 7748308128972945932302) (lf 981896882577490058) (lf 981896882577490058)) (lf 1974385) (lf 3539325))) (node (node (node (lf 95118293082253) (lf 6420241635954756255760) (lf 95118293082253) (lf 95118293082253)) (node (lf 16443220149) (lf 137450094862374) (lf 16443220149) (lf 16443220149)) (node (lf 14832804051) (lf 15973138454) (lf 14832804051) (lf 14832804051)) (lf 1153060609204125884)) (node (node (lf 100066162573463) (lf 6862963500321660567580) (lf 100066162573463) (lf 100066162573463)) (node (lf 16980091061) (lf 9076437670186895654920) (lf 16980091061) (lf 16980091061)) (node (lf 138003676356819) (lf 127554355527716) (lf 138003676356819) (lf 138003676356819)) (lf 3359007)) (node (node (lf 270353) (lf 7527109338470707314718) (lf 270353) (lf 270353)) (node (lf 47834058006599) (lf 7231862344203410636812) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810649) (lf 1044950575827714130) (lf 1810649) (lf 1810649)) (lf 3424597)) (node (node (lf 3020201997) (lf 1044923633632083980) (lf 3020201997) (lf 3020201997)) (node (lf 990906280989769868) (lf 90169483231246) (lf 990906280989769868) (lf 990906280989769868)) (lf 2056435) (lf 981891930814890000)))) (node (node (node (node (lf 9740061028098951421956) (lf 900827138461597726) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 1071961176731410598) (lf 945844441963970574) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 131405532684431) (lf 9076743918260092289038) (lf 131405532684431) (lf 131405532684431)) (lf 9298262528114529304756)) (node (node (lf 96217938911371) (lf 7526974227183351070744) (lf 96217938911371) (lf 96217938911371)) (node (lf 105015642742935) (lf 127556906131560) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441649815) (lf 1126008768829112346) (lf 119311441649815) (lf 119311441649815)) (lf 3195139)) (node (node (lf 50029859659787) (lf 7822257242551085383708) (lf 50029859659787) (lf 50029859659787)) (node (lf 17114325167) (lf 909835985507368968) (lf 17114325167) (lf 17114325167)) (node (lf 8389369885) (lf 127554489745446) (lf 8389369885) (lf 8389369885)) (lf 3195179)) (node (node (lf 30239724216359) (lf 9150566932148176764958) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912455614661) (lf 108861046964236) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642313) (lf 16778936402) (lf 66528037642313) (lf 66528037642313)) (lf 3441009))) (node (node (node (lf 106507) (lf 6641512492847125954576) (lf 106507) (lf 106507)) (node (lf 11879686313) (lf 882794047985975322) (lf 11879686313) (lf 11879686313)) (node (lf 14027448521) (lf 7305649325995941199894) (lf 14027448521) (lf 14027448521)) (lf 1144050111280234678)) (node (node (lf 97316510998665) (lf 7527046284777389129752) (lf 97316510998665) (lf 97316510998665)) (node (lf 16711622825) (lf 1108013062487457896) (lf 16711622825) (lf 16711622825)) (node (lf 5973401685) (lf 1125991177313894436) (lf 5973401685) (lf 5973401685)) (lf 3293449)) (node (node (lf 1286173) (lf 6862945487022662680606) (lf 1286173) (lf 1286173)) (node (lf 1548449) (lf 134149546344456) (lf 1548449) (lf 1548449)) (node (lf 8523604055) (lf 1107996572161851460) (lf 8523604055) (lf 8523604055)) (lf 3522881)) (node (node (lf 89464347826477860678582280) (lf 8043735281518988918842) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8560262142083443769540) (lf 135249326424076) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1080992018976014504) (lf 137455329984628) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3424633))) (node (node (node (lf 42333143965709) (lf 6198817656675055681552) (lf 42333143965709) (lf 42333143965709)) (node (lf 11363716799950966136868) (lf 1044925282161328164) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1089990970819895490) (lf 1126008768560676886) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 1144052860663513306)) (node (node (lf 30238650343447) (lf 7822131141761518780444) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107771) (lf 8559919828922833928200) (lf 8389107771) (lf 8389107771)) (node (lf 16711884953) (lf 1126008769500200996) (lf 16711884953) (lf 16711884953)) (lf 3326231)) (node (node (lf 52231030431771) (lf 7895990176750040891422) (lf 52231030431771) (lf 52231030431771)) (node (lf 11953868503918762827780) (lf 7748308127873434304524) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 778273) (lf 1107996572296069190) (lf 778273) (lf 778273)) (lf 3490125)) (node (node (lf 8560081976655523119240) (lf 675616912134291468) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 51132458639373) (lf 9076473702282449567758) (lf 51132458639373) (lf 51132458639373)) (lf 132507192074417) (lf 3441023))) (node (node (node (lf 918828891648401546) (lf 7822194185559232315408) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 65424767508519) (lf 945863684692525124) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564368581) (lf 1099009161029386262) (lf 14564368581) (lf 14564368581)) (lf 140204578889967)) (node (node (lf 117659959279767) (lf 8043555121041219354652) (lf 117659959279767) (lf 117659959279767)) (node (lf 4228341807) (lf 1071939183813246984) (lf 4228341807) (lf 4228341807)) (node (lf 138003407855819) (lf 15973253156) (lf 138003407855819) (lf 138003407855819)) (lf 3260709)) (node (node (lf 1319057) (lf 8043618172535514284062) (lf 1319057) (lf 1319057)) (node (lf 118211393167559) (lf 8560027917512914272268) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105561) (lf 1108013065238921320) (lf 2105561) (lf 2105561)) (lf 3318163)) (node (node (lf 103915460010125) (lf 1098955282677243916) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232104501263) (lf 91268994875406) (lf 52232104501263) (lf 52232104501263)) (lf 66528305913909) (lf 878296495538143256))))))
set_option maxRecDepth 524288 in
private def p23753 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd341c24383869a0e0a22fc35108bd11861a8846087a30d3c1e843d9869e0f621ebc34f07ad19de34a86768cab1a5c32a46898d261a22329c6970ca5194634b86508c9f1a5c327416782f2059a0b5c17902d51a1e34986868d0b1a4c34246758d2a19d2339c6950ce5390e1a58e7c8e2b1f0438a473f865e15ac721873e9db7051c09d46f98df21c123a0cdf703151cd639a832e88570cbc3a0873e884b011c05a807e870f0d3420f8386844b10ac2b884248443088419a8224812301040484ed987d6082a76bcdc90df53a2e31d82a11d151b363bf86cc9dab09b4138859a9da712541be4ed18c8618aa767c50107b13b3634a869309fe197a3dbc7990f6d3b2e045808d10dd37be6f781a68df31f2437c818a9d9310dc3a246a780061a9c3864ec7808a39da762c4911baf0df43a7c0030e9e1f2c34f488b9be6069a443c8871116023443546c98112022c4b0409182ae02440018dd70d913b0e0b982a9020d3b0600e822d00ba1aba303c6070c2a163275fc24101913af62a5868887870a5412b831301ed0f061e0857d07853aee17d86749d73111429185848bb71a442ed4eb7889a0322114c2290bb13ad634a82bb0c1a1942759c241040d3ac6174866c9cfb164473e43f78ada15c41fb4e97899e153c21f85848a3b15ac74b8160828b05dc02f851d0289146634685190c0219ba757c5eb06a211f422f4e95855a132c2b58e9502050f4e02583d29d5b1c3c0d24eab87ee0db2754ce8906c50aae15581c09d4f0fac752c04b00f93a763d286d38f161b4a4e3c235087602ba2f3c5e71c59268e0ba82ad0996040c74e86488deb1e2c37a49878bce163249bc5950b1924ae4c389371256048447549879346261c08b89c69d4717b413882549d430d9c1fc4e9f874a00ca4d1c11d022a268a3edc3a500610dc62cc83708e2f1e8c38b46e38f821b8a39cc739065d1abe0ba86ae8d9f1b8c3e086ce8e5f1f6c3974e9d8f8a1b9e3c586e69d37013c0034e9981e6384235ac6b502ea1b9c0834e978dee1e0274ac6e30f821e12368c46301a91ace35986d08def1f6c37b4e9388b2138432f8aca8f671f2c3d94e9189121cae3b784548d4b1a94001425d8e560972747c10901f52b1e5488ab7091e2b1a746c59703313a2e25a86388dab1b541b04e7d87720dba36ace7d03191ade35b86d49d1339f40c547a18d661e823acc06d000d18863d187588c3718842c3861a8e371adc38d4e878096001a742c051000d1abe05986cf0d5e1b8c0834e8386f60d8c740cdd50e99177611a843b0bb91f363e787cc8f7b11ac3ba87bc9cff1d2c381818e9bef37dc0d24e7d8e021d263bf87488e571cac3e087d08dd31adc37441918322077273dc5f705aa095a73cc04d027939de22c876f80061dbc3cc86a49be30b5409a46bb8f921aea387c70f1be20dea73ac4a91ce139ce0268006825f149c097815292070c4c098816a91ef16e432a42e785ce0b7c16d890285cf23dc17389289ce30d341c34e6f825a001a736c12f000d39ae16d81fa9c9b05ec2938e4c9cd30c5c11c81a90439399e0bd82ef061e0d22732c31703523922731c593033139862fb82529cbf08dc1034e598092001a726c5490b090f261a5843f0a9239647268585079213541b945e58d32112c2f24e5d8ae615d41a44e5b8d32179272cc5210a460dca39bc737065d395e0c882029c9b10fc72685849cab09b406d4e53800a01441c284229ca30d2c1b84e3d9c7a0cba727c52101a939361d084229c970d340034e498546391e2f982549c8b012403d4e438d6e1e323dfc6af0f7d1f663fd80068eeb1f3c3ba47898d6a1e242b546b98ad61e0435c87d90cf9390666e849119e507ee28b81fa8e4b01cc00343e38ade108a0fdc1fb07c61c943afc78b0ebd38fe0f381229c7b1cd471dc7db0fb11b5e3e586d68ddb1ed43764e398aee0f1a71bc59106e138d616882931c6717dc12b4e318b7a19524f2c9e513c60d22717c23f05e606441004e2d8b1e1632715c7c10e5538a62f7858c82cb05e40b24e278a5e19da712c17902fa229a711c6830b9d388613981c5033138660698e1901b538161a58e049bcb379436b4e1f8bbe174270ec34f000d386e13682549c3313647084e1784da034a70ac34b000d384e2fb858c822305f426e81109c2305f40884e0f82f20c4c0b247079bca1c1a706c7b50d91382e33f863e87030d341c0467d8d1619f2704c68d0a3e0cbc0a287370de71f3c3794e078d22176c19787a10f461cea702c47b08bd380e1368271170938062cb858c9bff17cc2c647618fb61d826fec70b0db71e6436d4def9bde0de23a9c77f0ea51a8e35180029bf700e400346ad8e1e116435687729bf3189c2d2837a9bef376438246a980061a9e35486a69beb1ab43874df38e1e0df46f8c6ad0ea91a86350874f06f91bae37586c78f961b1a6f7c7530efe1c326f6c48f1bd70df46f4c4591bcf1d3c6f2c7cb0ed91d0e1b2869d8e861a7434dc69b0005378e009818e8e071ab43814de19baa1daa6e6c0031b9a063a3b8c77f0ee1377e3cc876e9bbb0f340034ddb836e06926ecc7c90df11b063e486c09baf1ed43514dd58f921d0a6e9c047016a029a6e8c18d1b9f000c6e6c6f90f921a6a6e5c047000d37263e5874e8e431ed439044378f961c1a119c4370466168c2ed4dc7835207726e2c37f077d) (q (ReplayFast.packedGroup 6 0x161619c858486930d2419ccaa715960d3c19c8e129f6f0f6c1fd83d49ea3045c4944ecd80761aa2749c7710f593a2e0e381ae93770fac72146b98a8a0c3435c498f8db6039a496c92d131e04544dd49538a0604da4a4c8d112a604744a44ac7816a00c2561c1b9034524f649e89a501c222ea55bcf511dc527164e2811512692a4625484608d330a6407b433986722a9a34bc1d1043d1a5600983608d271efc39e457f88d20d8a2b9c26d1ec90ce619c8fb715850ce654886990d263f3c7668587067215cc5638587156e1a6434a8693158617341fd837d0ea2377c74945738d2e1a4c2bf85731d152ade7668ab69fa316240034fcf8b9e2b0a7e6c0510a020f5a7e5c5891d0d3f2602583eb07a93b367668aca9f8f11f422e4f678bf23d9a7e2c1c700693f0e00983649f8306dc0d14fbf838e065a744c0131d11222e1fd888a8f2f37d43cb4fbd89263b427ddc27b04b2094a1a3c3db06c10ce634c8693068e0ce410f821d083217327dcc6430c513b362fa8ecc9cff39fc1b04fb78d321a4c20985cc9f6b0104354496f8f9a1cea462c8c501c225ba033c03b00cd3b3e01d8ece9f671e6c71d867a9f631a9c0d24faf8dc6041a35ac6b5065d3eb620087650fc13eae0088f3c9f530e3c1b08fa79d020de27d2c2e90a3e1f543364fa3856a194a7d0c0c9018e091401a4f9f82a60bd406c4f9d8a5a0bbc0a94f9b8a4214327ccc5f71c353e5e17c8206844308841118239035d3e5618e816a9f27135426683809f2317d4281845e9f1f1d3c1bc4f8d8ee211627c5c48f06f910862aa84209f1319bc3e687369f0f124c22a4f858bea38123b3c28503491cc624484e788c61172163c2c709ce1d9c3984f838aae05aa7c0c1c703593dfe1a88e589efb0d447394f7b85e608dc1a44a478cce19842928f5893eb27d44f98348948b291c52283489c4708647114f798c8616aa223c4471cb50b4e2fb826705a53dde12185e29eeb1edc3854f73821200c2796c4931e593dc6247837a888311041c14f6f839206b271ece3d0cf53db613782529ed716642f282470486065a7b4c455071212241c24f6788f611727b2c27b04a53d8e2548e75070a10fc1c28f3f07563d127b0c5f508be117424b8f449ebf102c7944f5d8cca198418d8ebc9eb7199c32f82f10ced3d6617b86769eaf0ad43284f5588160e9c1c14f538bea1172744ce8906c13d4679287009e9f0e941c2448d871a12341bd4f4d8bea117a7a5c1b903493d2623b845e9e8f17d423d845d08be0db424b839f1e8b13b427b85849e87199433b83310d113d066ec8ee29e7f17d42304f3d8d3a0d8279dc75306f93ce60a681349e6f00343514f3585aa23da799c2151e6307340d64f2f846e080a716c5e91c593cb614280ee9e570e947284f29873e0e0a793c3a307053b8e0da8ee29e4b002c3544f23841e0a140d34e099c121ee2790c5f71e310a0e10781a684ff0a0c13f873e9e3f1d943c04f1d87460e1278dc4e108b13c661a585910b193c5e1c484631ca13c5612c82c304a13c4e1c7837a9e2318ac314868b060e399433d4f0f816a00ca786c10900693c2e1cb837a9e13071c0ca4f078c861812782c36f06e60e242318f0386f63c066f384549dff03ac77ec6db0d493bee084802e9df300343544ef788c61152169c2cb04a90b3616682d29deb1e04310839a85a70b4c1a44ef38d021732778c215038606b21f8c3f106e5019e05680669ddf0e441bd4eed95f2003461e4eeb84e238c2774c48f092630fa773c441048e396a772c1bb1dc7002c0c54ee18ee21c0276fc21b03593b6e10685d70ba13b3e05680090d461b0c0334ec38bee0a6412b4ec180923852758c34b0bd224da755c2ed040d3a5623484549cd7042406a4e658f121f8a729c59906e538c62fb82d504a938263b884549c031a7c6e4837a934717a470048f780923b6a3e7c62d08b219e4270866683f708bc0fd47cb845e39aa3e4c4391d811f061a58eaa8f6b05d474a47ab856239923d4c1731c111e8e0268e528f3301447674791898e3b0a114c69104511e3e34789a28f171a34758477f8d2e23da3bec6971c61192634786488c8f1a3c323467b8d1619ea322c68f0c8919ae346866a816705dc05940af82ee02ba083c175020d040e0ba8102820b05d4082466f8d1a19ba336c68d0cd9176634885d88ecf1e2c3be475b8f161d9a399c78b0eb5000e39980028dbf1ccc36f46f18efe1bc236ec77f0db91b163bf86c48d7f1dfc35f40158f4600523b2c7a30ec91d763d1875c8e4f1e8c39347778f821dda3abc7c10ead1dee3e7877a8f1b1e643d546ef8f321bba361c7b50d851e1e3e587908d7b1f2c35e47858f921ea23c1c7c90f1d15ae3c6856a8f031e1c2b5473d8f0a15aa39dc7830ad51ac63c0856a865f1cf419746ab8e760cba00ac6b10029000e35580028d3f1a7c0014edd8696372a058c177016105860b881609d7b1a4c75e4ebb8d2a3aea75fc17f1d7d3ade0bf8eb687a70d3c1e94e7d85da397a28cc2e30a31271e0bb89c68bbb1a442ee412f82f604ba481c179120538de1a58e369c4f1a5471340c782fe031a062c17f01890dbe1a5836e819305fc064415382f6054a1eac34f07a905b60bc816c82d305e40b445e38d32178a1b6c34b06d90dce1a5837288bb0d4422e445b86a2116a119c69104650dae1a5836a870b) (ReplayFast.packedGroup 6 0x24d433b85fb02f2238c180817f10b222942c1834512660ab426585e71cb624c411a843b0f8e0b6c16c88ff122a204c47a801b0b4219243e1826f0d66082c02a80b290270cfc1a28e568f8f05ec0bf8859087608d4156868f02de10ac3d385d88ed3268c0ee466ba06619d22f3c17b0af60cfc33a86770bd2204c33382878aea0cdc2f39094845b05e40bd88e3060205fc42c88a50b0619a416f828712662b24331866b0b3a1da41168227046a23fc48789310b8e3dda3b4c6690cc6132c156868d02f605fc42c817911c615d40b7833708561f1c3b487a70c8e188c3448f511c0e24c42e2892f0a860224200466b855a2b24346817b02fe21640b78583068a396c4988235087610ac70387d70cd219ac3218ac5123317bc332473582b6040a143c669050e1cbe3318ac8850f19a42c0857506860cdc14386850ca217a4332428785be1a340bc817b11c60c040bf8859114a05bc2c1834502fa188c318862f123203f406f82a5147219fc2f18931046a1cd43978286930705fc0bc8867046a2602493c17902f6260c08b89269cbb05e40bd8e5ca0d305e40bd817d1136045c4574f5182fe05ec42c85dd086224c42e2892e916b045428f89a0914b05e40bd817d116a045445246938d1e0ab426586930c8d16e62c183450b72396a355c0b10d661aaa72ecf5113091dfe307865488470a6c2f982530be60a6c33f90690c7639ec70582bb0efe427432f82d10a8e06bc21186110b1a0d3c1a88509036215ec10a83488eff19fc14d85f30c7618340d78423853617cc33f863b1c16134432a909d05a241a481085b30efe07342c685cd069239741a7834d0b06108a84ec29b0be6095a834c2cb20d20bdc128509b855e0a8a164c2c904a942660fb818aa07f423481f46eb82e605dc0b8884900522362092c6ed024901960b98177007e01920f6c17302ee05c40f681e902461bac04750978a4e054a84ace2d0d0903d607a855302d1424e15d86130ca942460208002a11f0114001508d870a10fc738508b82ae039a844c3d7087a0f6280bc00d202d421e23180daa10b11a47834799869e1e62804c255055e095a7f7c30f033640247464f3f887a17d47b185f51e7e3fbc22f5083a1062a922dfc3a30b2216fa350c6a10ed9420e1a78dfaa10319fc2e6507f807e27ba4dac26f1d1926660bf817d006123360bc817d136a266406f88cca0fb122407c506d807e41b22e0c3890366170283dc17f02f2029283cc17f02f241de20a80a49cff004c73f507582061b8c39c507385d219ba325c58f0c961702838c5ed04a541be1fd80a4a0db010c4ee506b88c6035a834c5f70596198204ec4430139419e15b82af035d41961368e62a0c70b241a45061875e0e0a82fc0ff01ee134c25985f90413094c1758256840b081419e82088d9f0d0419d82af040e065225ec035005e133c2268584800b00141228239014d041615684cb020a1b3c05844b9897a15bc25c505d86960d342bb8579077d416e26784b282c3021c1848160a0b30ac411c81a903c5415e1568644a0ab15640b650538bf2415412b8e0f062605ac2529052a0ab17e418c900702d6414e2a68460a0a306c40d7825304ae0c4411c82b704d60d22827c4d5099a0e120ffc1fd03fe0d226f0c4551bc20d8a726c04f082a0f521b8c34d06fe39341b7852906e111062f284411cb51c4e3e68712a09b10641ea504b853e06c2824c49108a9031677880c49f8b071c7df8f811de2066410c8fc50671411e0a38134a08b06bc18b82af0671410e2cc81989f8b3f1415981ae9f8b00bc75b8fc4a08319cc33b856d0a4a1a24333503f878e0e1281ec3210ab205aa81dc46301b140e629286749c73111471c83f884e709cc0ca409d847602740645037871e0d8226dc4db09ae0dc281ac6632067199c2f48676a0631734817c5d5205b08f472d4e4d9c9a153c1b884cd0b0940ae2cc8e5307ae0dbc26a85490a4210fc2c25029870639c4733c5471ccd3e562a98f9492df25bc337502787320d82812c4cd0975408e0e3901ca043086c0d8501f8a52161280ec19705e6066280dc4b101f5406631d863f09a2195280bc39106c1405615f85b303c9404e3218ff50b5540461c78362a01f13fc79f500d83a206b2733c4cf1ccd402e1f483a10b0940261589004a00f0c6407a855302d9401611f82ed0691400e0bf817d20051a660bc817d0d31400e0e3802e9c2f05ec0be8e169ffb3ff41b250018ee611527ffc04300053ff66f084569bd712446f54f41836a068c7a087049ff705ec0be80d49ff317e422e4ff7871e16a41bc8ff58ea61e527f9c0090d3d3fc636f87549fdf13347f6c54f0b093fae33f86389dcf173c2ea8ee703593fa627f83d69fcf17dc12a4627886e37241bd862703493aa60098ea89fcb013c1eb4fe389a2194a7c4c5610aca159c1818f88895712ac7f0c5f108b91df615f877c9fbf1f34336422f845e17627edc5511fb53f7605480a70aa603d418c804d02d13f6e18d86370d091e5e0dc85ab0f2e06927ecce5b1faf19d47eace2d0ced3f4e2588e709f9f154c4814f7b89be1952304c6090b193d3627f8f4c9ec7148c294845e9ec3012c1f683d486730ce47bd4f4786723d1a7a2c3391ec53ae619c8f609d2f0ce47a242cd86720b32733c3391d71393619c8e9687930ce41e44acb86723932553c3391ccd))) (q (ReplayFast.packedGroup 6 0x5ec00c8115022e202c2c183451cb6050c397401982fe05ec08a8117109e05e42c18345003224942f185410b8a2414054808714490066082817b022a045c40590690b0215d41a18179066e05f408c815b0032249c16282fd122e03f406f8a390cfe0aaa00cc17f02f6045c4278905010e10ec11a8691023e14ec834816f099605643c486b10ad61ca43d286f70d6e08442ed81610162168406f81a500321a9a0adc115022e15d419b815a8233041408a81170aea0cdc08c815b8d12188c0ad892702b2045483484cb055a05fc0bd8117109e10ec11a8691020a14ec0b7833f0af60d14349873f0f1216843e288ef0c8a17ec33b8e5d05ce0b8c72b891282b705ec08b880b20d205e40be82c505fa245c07e80df146d04660bf817b022e213c21d8691101614ec834816f0b96247404481590232249c16282fd122e248406f84c30a390466265811882b305ec405833f0af6144c2878929123e05063038676823305fc0bd884f087608d4348858102de160c3c486b10ad61e943b086b70bb6100c058859d0b3e0dd400b83c5123504160bf817b022a045c427880b023e41a40bc8325061a05740ac8309060a24ac48289170a820b1449289270876041400d80190d5223bc3868619035206843598a770cfe1b8a08ac17902f604544bf8141138204641868309125615044d7411982f60454491817912fe20c42c18345028227042f18e5b02862714174851f02fa232c08c89c309960ab4105817f111205bc0ad892b0a8a19ec3f187e50f1210ac2188227137a17244d7415b8b060d142f1817f111205e44bf816f0a8217144d789bd044e150c218873e82870cfc2bd8fd6828305f408a88cb0232270c26582ad041605ec491817f111205e44bf816f067e15ec1a282350876057c4e2867702b6050c17082e5028226c44d586af0036395c4d3415b906205f4465817f111205e44bf817b061a05740ac8309060a24ac08289af13660a1c00b801b20b2269a0a1c15b087608d439f832f02861b4c37389c702ae040a0adc23502b5057e11a84cb055a0ba4116815b82be056c83a422d85d2147c21d823509960ab439f81590f6904661058115106205f4465817b124605fc444817912fe16041a1816f067e15ec118811905520a9415389a7136626c42dc82c5138224ac21d8545045a19dc328877d138a188c4dc851f09921ae2116c17d119605ec491817912fe05bc2fd86130c1a26fc4e2851b098e25ba105c115106205e44bf817b067e160c2bd83450d221a344e589c1138a3f5472d4119822a0b6c118811902fa232c0bd892302fe22240bc897f02de0cfc2bd832f0e6e1b9c3e6822d134e006c3c889bf041619dc4e2851f0f1508b608a82db046204640bf88890b7208b421d89c085b720c40bc897f02f60c34182892b058a26ca118c17b022a248c0bc897f067e15ec17082e913621ce44e2422d82fa232c0bd892302fe22240bc897f0b0205bc19787370dce1f3411689b90efa082c4df851b098e1cd439f422d8dce13242da420b8bf6182c4e2851f0cdd04660bf8889046208d44d385b9138104560bf817902de05ec452822d022a0b7441388710232156c2b28561098e130c26484cb132a265c4c4899f04160bf449582db060210ac1188235128a179c4ce43018b0205e415482a7128a25a4309877c85b716041a181790fca1f5c33e86230ca217ec30582da85fb16042ba8343066e18bc155c653212a1942105c179104e05ec17e830312da0b14495411982f208b408a817f10e2209c16e88a502de05ec08c8945003608c4154832312560d7c4ce869108760c0417e896d058a267c2d086af055208c400d817902f60cfc1a2805500ba2524083820b0dca060438b82aa86030aa4180435f82fe05e4438816f0b060d142f185c50a82264c054896108621b2417f89c90d550c8e45282a902fe05e408a887105ba05bc3458303060104660bc822d022a05fc4388827114a05bc0bd833f0af60d7c08c8323054a0ab4153896d133e25a42dc899d08760b1449586f50c4618cc4cb853f0cfa1f8c3c488b50e73183433b46f582f204540bf887105ba16041a18eb50ca63d5c45a89a10b3a17ec33787d30f421772162c5810aea0d0c19b86310ca642547ab4119858a0462371c575066e1a1435ac5f70cc91ace1a28337043d18660d48343067e15ec1a286750cee0a1c3b445418b060d142e385e2823308b408a835f02fe05e4438816f02f60cfc2c1857b068a0464113823512c226742f185e70b92171c4c48993125640d421c85410cea19ec45a8e6485b719bc4d04119845a04540bc82db12d222940bf887102de0d7c16e87390dc60cbc2da86f508561de43eb8119067e15ec35986770bf618644ca851b02890b6e0b7822d022a0d7c16e87390dc6229416d8106828b041c0a2846d00323cf2359c22d022a05e445a878b1341179e2c183450b76396a2dac01d020d0d7e0bc86910d1e26742dc899e85b705e41168115104e0cfc2c1857b068a0b6c348868d133a3f644d042db845a05e408a88a502fe21c408c801900061d2c00e8989002e096441382dd0b0205bc0bd85830af60cbc37a8145125a0b6c4ca835f06ce2a041e385b50b1a38b42fa848685b705ec0be906a845b05ec19f857b02fa08b449a867705b6183430580d68603006c11886b485b715ec19f817b045a) (q (ReplayFast.packedGroup 6 0x121472841e18bf211820efc1e10682077a162c04f20ed0ab62f78e0a855717bc7f542a98bf2386a07ac31901e90a1e027907884630c8482a422d85823dea113c34b09b5082e2fc825682c316641b7415f8bf209520aec5331d75056e7b8848f1e010566270848908c10516006839906c5050e22180c882830d342c64121871e1a52059c51707c102be21d80af1d3a02ca08fc215036104760848e8f1f9e03da08dc49506f5046615081b0822f17cc14e8252822b1dd4370401d803a10e408b410580960f5a07ec5f1094e1182059c2350bb102c61a8858c803305e40bd81390032292200dc5830af60d3c1a583f2803316041a1817f02f205bc0bd833f0af605f408a8019024204744488849003623943488235087602c4059892b02320c0c33a867b11d21f743f08e3b0a260b7c3e687a10d6219bc2ed84cb0bf6167432a88e6816702c40bd8115003204840bf8179023a212400d88e508761a44404816f067e15ec07e80b30bba1e9408f87888167045400c8121023a02cc058817b02f2006c47281050cfe2b22082c59d01fa05ec0bc880902fa22442c0857506860cfc2bd83370d0a194c47382ad0b3e2364082811b023f144c28788e90282237a08dc0fd02f605fc0bc884908761a440be889102de045e7d7873c820b05ec0bf8179109210ec348858102de0cfc2c1857b002e0f1c758867711d2144c16f8fdf0e7502ce19f857b016619dc397857b067e19dc2ba83370d12246434340fd82f605e4404817d1122130c26588e105fa239a059c0b102f6045400c812102fe05e408e88490036239421d82350d2220240be889102de17ec05988e90a260b7c33787d50f12131c26184cb11be2384473861305fa235449582a71f1102ce0bd8115003204840bc811d10120cfc2bd86750bd202cc30b858c8167045400c8121023a05ec0bc880902fa181c06b40b1822a0064090817b02f20474404817d0aea0cfc2bd83370a6a14e4470892b01621a2434386350b1a199433b86150c2e035a058c17b022a006408e812102f2202419f857b01620b7c16c88e911aa19dc30b86088163006408a8121023a05e40bd8539125614dc46e85cb11a60bfc0be8891101214d447082fd11ce0ab42ad817f1092006c472843b046a1a442c0816f0b06381c197859d0b3e1b9c46c837f078a005c083401b822a006408e812102f205ec2c183450bc6006c29c85371256171446e401b822a0064090811d016602c40bc817b1012160c1a285e31cb6050c47482df0a261a340bf884902fa22442c0834302de1e242b587d50dd219bc2fd801b11b2007407e88e70b72194401b89d90cfe198a07ec17902fa05ec44882ad020d006e059817902f605fc424817d112203f42f388e7119e0ab400d8106816705e40be817b1122132426588d901fa239a058c01902f20454090811d02f620242c183450bc6396c0a188e905be1a340bf884902fa22440b7855d086210e446e88d90166172407e892b11a6239c1818227055a38f200cc11502fe05e40b7817b067e160c2bd834520d2006440e88d710ce046c0588927055a04142ae843b086226044bc85e3016617247ec892b12ae3974185822705d238f2082c17900320454834817b11ae02c449384cb023614540b78105125614e43c4833f0af619ac7d28e5c820b046c08a90690162249c265817902f6006446b851502de04142b586e90d6e1e243e282ad02fe219c40e8583068a05144bc811f1cb615042ce814312ae192472e8227011617f42da80af12f6045c4ba411f82f2006408d811520d202c449384cb02f6235c28a816f020a1e243d2811e828b046c08a90690162249c265817902f6006446b851502de04143c487a50166047e4c089830bb1041608a80b1124e05e40bd801911ae145440e90690a6a139429b897d12f202cc4c08105023e0564564867f028905660bc837f082625d42cf8a9e828b16042ba833f0af612cc2fa86650282117a08fc4cb02f220742ba833f0af60cdc34486870c4618d4332858d0cee17ec30a90570f7a25ea082c01902f2045429b89790166167400c8179130204540bd88d70a2a05fc433881d0286177472e879d0f9a1e2a059c583068a17142f140b1823605e400c881d022a05ec08280b3016214d429c897d05fa24aa08dc179003220740bd833f0b0615ec1a286910d161a344c0892b130a396c1438676816705e400c817b11ae207408a90690b020d0c26384c3099225ec4be897505fa24ac07e8983022e02cc3298655212618cc305896312d6397417182a7060e1ea2059c0fd130605e44c0810502fe219c2ce85bd127e006c05986d30f4a176a08bc17902fe219c0bd88d70b0615ec02a805f1d4225da07ec583068a03f2082c17902fe219c2c18345087610e44c0897501fb16dc72d40b1822a05e40bd801911ae14540b787890e7615ac3ea86f30eea1ba408a817902f6006446b811b0a2a41a419f857b016217ec33b878b1cb902c60bc817f10ce05ec46b833f0af641cc4c286770c1618344bd8963054e0b842da8144803305fc0bd8115022e213c0588925087608d40bc801912561a2c082853b20d216041a1816f067e15ec33d87e10fc61e842ed859d023219d472e85130f12132c49380fd0ca9046619f857b206903f62fd87dd0f9a1f8c0b7817b0a2619bc3c482e3098e244c309891e8163) (ReplayFast.packedGroup 6 0xa3413182528d7f1afc3a48025134e0d8a296c0d301b214b40a94d9b8bda09526a8c4d31d31152e290854b0b09030e06181d9077600da4a2c04112893406774849119b906ae14981aa8b9317e422f45378a6e172267bc26d022d0986130828d153d2f862f984b116f70a7431f4b798be60a6c31f4ac58416426c0af47cb826a0c6412b40a781461f2c0534a9f8bf2094a540c53302a529de29881529473042407c424984920322174c2e904a928962f5845e93b30c5c11e83489397106c77949c9855638a415682b50b2219522e4c4cd0b91271e1cb8f8e938b148426689c38a8e16124e0ce5106e6399c22f49bf9ca20dbc266901e92af163c4ab41d783ae4192182c469060926f601c867485e7012c1794613899a184a48fc34f123d26e61a78e2893670d3c70949b18be2150246fc05111bd1cde02887368613137418449af8d3e10dc14149ab84b203624d3c101207523d61a68dca8cc323d433049a192463b7c4cfc247088126767a58ec90289265e0db8740921f243c069492b8b2624aa452c469000622924cacdcf1dc5264e2c9858c860b1dcc3a58304931300445c14985869e3a6a186c04f0619260e247897c93030e3c0ad497f88d23c0a4bec0131bc10d1e1c788270dce1d342708dd5068d25e6266863c92df06640cd81c503fd25b60b8817501cd25ae247845492d30fec769479d80221e724b1c01116f116b600185ac92c3379422a49578bda16324a4c1c9032d25160ab8126882b11a420a461d9f46187249fc6890cbd24d66fa81a492671c342708f8c926301040ab89310d49235e020815711ae1a9239ec0110e7924c636d80ee8d270034349492fa006408c7c081c71f7e06bc0cc8237062e419c1a4492d883e4182495cf6f0392066482281969253419c19c4927862a1a22491c41f0436174248fc5f50b1924662588386922f31c42c98c44922b161c258863c92272fdc2cb8c28921f04fc091490580222df2048c20f01211076610858f1851103620e840d0b0923fe256841d1ce123d6292850891df083c7e048e9895a238e20d8e7091bf14141eb46178c2e198230cc2f309f613c430c48d980823cf246bc6ef024d23562498e091da10bce1ec82f307ad232e24e83ad070922d618b821c860b0c141b2430d850e0c32452c7730e9610567b48362860b0c1422b430d9c9a10541c1830d1ce11e0615a865486270c4c0b4459f8b0e167a37bcd390b32338a2f2d0810d5617842f246d38da6164c37b46b18d621d84200475d8eba1e0238bc7170b2a16446d2459f8b3e383c11886669113338c2cb8d84904f0e3c322481d904e2072418cd1f0b1e3492413c5930b2e369240ecd010b1e33da409cd7b0b26338a3a7c74f0c89202e6bd858f1b091f8e009801116f51f5e5c0859917251f5666485951a011ce60ab87388fa7003c01f81f71b991f366a185951b351f2e2ab81688f930e2401a47c79952163c65847c58cfe199a3dec3e91eb51ed60db82de8f5300ec5f046f9836e1be47e047a188d241223cec03d00051e463228de720911e2e1c78789892211a478086448efb00bc75b80348ef3165c5c046f78dee1b4a3bac59517251da601f86a88e7f11a4808473d807a1aa239cc49501dd1b1e363808e8e6f14141ec4735836a1cbe6fb818c8dcb0e4437247179aa2163c6a546f78b32352a37ac29b1d1509ce0ea8272868f0f5c1c783468de70834374c67f0b9d15ae13d810101d5041e2b580e901de1ba4152810688571d543b9842a8dcf12446f486448dcb3e9c80b46e3836600ba370c1ad03620ac40f246d39992164467b46cf873206ec74446c9854206ba192c67f064919261c884690c911ae61c883788d6f0e3c7d381208d6708ec1a446ab8cfe40bc84046a189220df234ac4910d424122349c69d028919a6334865e8ceb0f641ea84e107b63ff2335d0411eb919261b18e810c8b12441bd4635851206c2317c5491f35186602583230b0a10141ea4615853a03ea179c4110645080e17982028c27134c26780d500d600c2306c2bb0ca9182e15c84d31c2101ee0bd817f00f51826175820a8bfb0a6c0d545e79dae0de20a8c29d1cf502060a880808bbb0e4479e43e7861e0d22191c3e7064517660e881ae8b7b0c3c2de45cb8b0e125c827845c8b930f648448fec8b7b0c440d845b98cfe197a2dac1cf035d16b63a583628b3f15340b3456580fa0be403f456188ee054406d455d82fa05ec06943ab892e0eac1c2455b8096130a2a2c14d0691150e2d286048a830a6c129453f8532094a29dc497070914e61d5849f070914de290852907ad147e0db851d850a06947ba8ed08a37040436e80ea8a27104c738450f875616bc2c2854b0b99136e24d847108b9130e20983d920520f5221cc0d908630404012442b86fa0fec78d83d887db3e9c1b1437189fe3fa479f83d886bf14842c2432f875e0e12192c5870b9a16b431d432387da1612190ce930c090c3673383d886173844088830989a60e02182c4e106090c1e248908f20010c161ed83d686070e2479e430188d211543b6876b1b9237541b28fb706f907b602281ec85ff0c3c83141fb886a07ea17ec4350f95031606290031f890ba62cb8fee85cf16641b842e5873e402a171d02b07a90b8626487c8815f08d405742df801e426216ec2b10d9d019e004806685b700ec7f942d98b2a)))) (q (q (ReplayFast.packedGroup 6 0x22a4120812d0f9222c47398eb6825b05d40b880ab025a0b740bb8837027a22a4120816f05f22a9c1ac88ab0ff6005471781c71cda38c473c8a75041e28aa09ec17102ea02ac3fd8015029639bc457813d12c9052e0fa812d05ba05dc0b88175015620dc3fd801502de065417a83591156079c73788ae825b00540a4812c827b052c734412d802a02ac0b881750ff639bc00a80ab02e205d4096813d115205dc41b87fb02de22bc0f388ab06b20ac43e488b11d6e052e7368e78827b0be4100412d82ee05c40ba80ab106e090411d88a91156079c457801502e205d405587fb1cdd02ae00a816f0566051c0a581490212032c06681eb004e0d6412f825b031202ac19a8357025a0972055c01503d6051c0a4825f04b606240b782b306b200a406680cb021e052c0b88aa7089e06f41f3813d08922b2c05580c884bf009c0658eb3032907ae065817102ee21940f58875019a19bc43641eb82ee05c412f81eb10c2032c00a81490296051c10284351d1a19da0f5c17702e2097c3f580151cde07d40bb80cd02e221b406588650fd6042400a817504f6219c0f381eb10c61eac42f8195030628b445c8e6d009a21c4504808f0d961b6c076848908a6116c52c425f819a032c00a81490296051c159816f02e2009c0148eb3032a06241ac825d025a06f4227425d87ce001c1a7834b04b906f60b8812d00a2097c236825d03790d6618b86b284bf0db422487c0831300a401380cd0296051c2b4856702e2005c0c48051009a092449c894b129e25542d1825f073a1ccc3d2823284bf0d4c1aa894d04bb11241fa425b848208020dec25f06aa0d6209cc1bd0e2619b200ac139002a06260b8825b11720be403b8eb2802b04e40ba8171002a032c3ec4015827200540c480b51171062609c801504ba033445c80bb00520f9c70e818887cf07d40b88027005206541b6846d07ce14641aa8821000d1466411800687cf207c003425d827205c40ba87d8827300540ba816f02ee05c4023813904ba20dc05c80951156079c45782ef07ce2502227c97503ce256212ec1710272005412e8095056602e45538047009e02ec014818904be009c0fa8109019603340ca836d06ae0cc418d812f02a614cc331835908da0d54227446d93d207dc527435992f6079c4ae43579c8e0bf60d682a284bf256c0f3897684bb04e400a804702ee05c412e82ef05f60bd443a817102ee219c0f3886310ca0cac1948109019a1eac436885f0c0214640c187d11c56097a12ec5670ac60cac194817702e2054c06580cd0a6214cc432886d10d621d430085190fa238ac3bb825f08da060c1aa885f005a21a209cc015008e05d40bb8171027220dc43082f904b904e600a804f008e05bc05c813905f20804097815305ba14cc55383490636198c5574139802a02ec027804702ea05c44548027005204e40c4c53107ea03343e0413982e205d44548015009e00e413d894d02720424519413982e2252c49c813906ae062452a8a7b045f16640cb418982e205d445481870196251a00ac17104f608bc4538015004e00a408480cb019a06541ac803900d606244a5894f05fa0db44a6835513d228bc527835b801e04e217ec4490f2e0cf4064418982e20bf40fb89df031224ec0c281388313062409c42fd82e605dc0b88a3b141228b417e896c86b3229c1178015004e032c0ca80cd021200a40b8827b04b6001c1a58823102e207c40d8183147628b4527804506b204e212dc819000d005600a817702e2229c430822f056609ec08480cb019a0d6c734886303ce219c1778aa702a6096c298886a86b705c40bb886510c205d40b9885f032a060c51d8a09145a011484582fd8db238343768e3f011d00560bb81710fd60054392886a83f7060c52c401582e205dc17e886705de093411782b3154e229c1ed807f0072015413d80170212033443681fb10c6005412dc17702e221b41ed802d039621a41b683551422083c533401582e205dc432886106560ca442f8195030628b412d81390e5a0d6c00a41fb82e205dc4328861065205bc13d8e6913b2217c0ca8873030607ec5118a2c85fb229c1ed807f007201540bb817110c208bc159816f04f6079c4318e6910be042406580cd029e21940ca886d13b2060c4398a2d05fa288e1ad8138914f08bc17c88a704ba01c445cc17702e21fac00348ad94de083c511425d8ac60cac194817702e2054c06580cd0a66219443688750c020972337c6010ac60cac194825d84ba19ba117c17502ee05c441b822f114f0be403b8a770af2054a117c17702e205d441b8569065a0cac193855f02de005c4548d51115e079c4558e69062e08ec111821d114e0674144834905ea22b40c181bd0e2a1f7c3cf867b045e22e42e388b69aa305c40ba8177106e1fec126894100d6001a53bc0771d7d25960f388aa92833e7406c479780f229da3afc02f056204ea35bce6f1f39113e4b2894b05d22502124c44f04910ba60c18cea84df17b413782e882770be41a4823f027510d611f8f9687c3090412281948277090401741399dfa25b2068c24d03c21724068813902760134803432388ea2892114c64307321e5a040c2b31aa1015e0db8013071e1adc7fb837907da1d5428b8df503463e3c02b843507c21d7c3d2822880f7012c03d8585064602021f3c2af07cd36962f69050934f) (q (ReplayFast.packedGroup 6 0x401c2ab8e710ae208c4035801502e601dc12480c91d7e08ec2e980ab0252203c48588fb000e079c098891c82530ddc54940ab902223f4486800703ce04c44904077871201e401580f1063205b480385571ce200540b9817710ae214c1bb8a8b0066285c00a817302ee39a40e88077109901e601580f1063205b480385571ce2059400a817302ee02ac013802d0fd2215c429885100f2001a055c02b01e20c640b2816d022615342b8823100d600542b183270abe05cc0bb80ab019a217442c867b0fba03b63bd84e881cf213c1598357019e0b1c2298854819b00a40648ebf101a08ec47c8007120e079c098891a8157401c01580f1063205b42ab8e710ae201ac00a817302ee033442588f311e203241bb823b142e02ac47640cd871200ac078831902ca05b42b8806b002a05cc0bb85a30196092401940cb90b620540648ebf000e08ec48081311222079c492406b805601ac065831901e2155c0b640cb805600540b9817702e221243758027018202fc46780cb0b3a168c72d88e4819705cc00a8171005605dc4248027017e1bac03580170196067445a88ad11a5032e0b98171119e20242b48567065a0cac0df87110e321c5471d87330f3e0e6c1ba80cb1d0e0892065c17302e2233c193855f046623942e280ec80d700ac00a817300d60334375806b02e605c400a802b02ee032c06688e109a603cc01388cf017e0304159832d06560c9c2af80170256039c0ce81ad037e0c5c0948222825716742d288e70c663f8a094c7110e2a38ec3cf823311ca171c076c67b11d5039e0b88173101239644708177019605d413d88b511a6039c5028a03008a03b436c86ed0246079c3ac88d081cf05bc1078a6b00963d844e183d8819b0c64078900702ca204472c40cb9092401c42b406b891239c4015801502e605dc0b8806b10921bac46e8027017e0ddc50b80ab11a622d40158177002a05c40b98849004e02ac021827b011e1b2c36d829902ea05c40738a308157083410781ad14d101ae2448e7100560acc00a817302de05dc18c80f102da05942a688f71cb21fa44078029017e2034166806a80ef083c534402b802a01dc0b9817502e2224480388a3063205dc41a87f9000e00ac44a824100da03240a18eb70ae222841c0889d02d601e61bb8051150500ae0ba8173002a1fe40b8889100ee001c0bb883500f200ac226889301560924064823b112e079c44d89030ab2155c12685d311320f840c18a62815705cc0ba80150ff201dc0038e590096286c0f68a4280f305d40b980150ff205c44488077200e228c0038177106a227401a82451cd2225c0f3889b120615c42ab80c911420e0402580aa80ef05cc0ba801502ee20d40b8889101261fe4003406b86ee2a6200ac015063201ac03c82f502de0abc1a480cb017204ac09483590482093403b80cc825705ac2b68152819701dc00a82f502ea05dc126831902de0abc1a481490276032a03cc0770ac60cb4195832902ea05dc00b8079025606740a582fb029a04e409e814b05de04b20a6c13d02960bbc095807900ee00540ba81770352032c04981ea827b052c177833d00f201dc0358015063205d40bb813d1cd205320c4c12902d504f603b806b0ef904e641f883b1072211c0c18138825701dc0358015063204f40c481bd025614b40b18e48837b062403c8077002a05d40bb82ef025a1f9c065809f000d04b603c8077025a00520c4c07900ee01ac00a831902ea05dc0a5833d05de22d40a6c0cb019215c40b5812903d5052e00a813d00f201dc035831902ea05bc095852d069204a40a581bd0476052611c802e827b01e403b806b002a0d04158877d027a04ae0958940827b00bc096c099012603360ba81ea819720f441d81e7108101e603b806b002a0c640b782f902760d0416e820080ef005418c816f056603c4066812b0196392403b82f90692072c11b835680ef0054066812902de01dc0bb80790fde001a03cc06b002a032c18c82b301e203340958e491e1201e2066c16f002a01ac03b8319056603c40bb816502d215b42a6855902a6032c17c82ef05f6198c72480cd130a3c2404f87ab000e1fb43f882e90fdd033600a8319056603c403581690ada032c0a982ef1c920bec17c80cd02de01dc1ab81c700f205dc43c887f0cde221203cca6103ee27e203bc0f105660c64013807702ca02e404c8349154e0bd41ab4077804e03c41598319025605241ac80cb06ad01ae00a831902de01ac15980f100ee02d405f854502c901de00a806b01e20c6403b814702d101de00a806b01e20acc18c816f02ee15342ab8553028e032c066814f02ca116c1a48dcb1ba616243f980050fea1fdc3f882370336114c3f681fb0fdd01ae0ba817700d602d402387e7000d01ae00a831902de04b405f807900d60d240a6816b0a9a155c1e98aa280d7005409680bf027a01ac03b9007063205d415782b1032a096c0a580071efe0d3440387ff0ffa200c0c48183043a294452c8291051e12447748c4884b702fc18c817502ca0a3c45a81eb829606f600381898ffe079c400414b900a001a09ec31902562a9c1458164825b005418c817502de05dc3f3875f005e20ec1588e69107a079c420812b154e40f40b58007048e155c02585d3155102ae1bb8a82802b02ac0a38014815705dc0b88175015620dc3fd8015027a) (ReplayFast.packedGroup 6 0xa1c2368a8900061d541bc838907220e3c4eb8ab3006e1a5c0514541954a0f542a082870826289a2a0caa5079a15042488a1908da2a522a0caa507ae1384283803d1ced14660d982de8a0f27ec1e98aa4889f141c227416f82f605f444f817f02fa22fc02e8842824b055c091816f0249141e0bf817902f6141c46d805d10d5141e0bf817902f6018c030884887cf004c1f344e984b2373226cc4911ced134619f833708ff0b5c09a446d809e413222dc04f20f5114e2498e76889f05fc0bc817b129a234402f8860880705ec0be889500be22fa1faca89073629021f3ce1713c504960ab81250d4504d600c857502f205ec2bd850b026a141a1f0c2331bad0f4e0bf817b1d490f360438a36873b0d94848874a873705e40bd839a846f140411b439b8a020dde028813686b73a9c5524359918e03844db43578bde18f2196c0230d761a6a195c9ef001e294a194c70f034d0c9e35381a2846f05e40bd8236810f05e40be80f7010e090400c417787722662052c0a502ee29b2120c24d0ab907163a887b71da102960da81b914b9021e0bf8179068a0cdc34c8aa5014a021c55284ff1591021e0bc817d20fa05e40be8241038a2a941a78e87068a0cfc04382f59c2e0802046c4e11ced021e1a283370d320874552834f011a283c4f38087079e001a163c8571102018c4464087869e3774043408d85ea0d1419b8699043a2a941a784e1000e0f341e7808d143e11643b687b30c5a19e42ea8a26811b021c16389f2810f05fc0bc817b011a221c04389a900ba2422043c0870116262a17ac699157229cc514893305050ba670b8a5a858f1ab4141425b939e0dec777838904b638dc50941a1802606320b9c20f0341029602780a502e6028a148c59312910a3e0bd817d08f6035212fc00b036a374212ec6d108ad096e4e783971441090613d80f6826b014409a421183660e2475641c582f205f4108408d82fe05e40e2824104b6018c430808d10ed096e0bf817902f621340468848848305e40bd80610112017c46841c58482017c0e2424182fe05ec43e806310a508de02681368467124424a8ab88463231c46186251191084614e80f683f703846eb41eb81c6039445541e382f205ec09b41c582f205ec485808711b907061a68e12837f1c840f941bd841e1be20d4c33f068a3b620c1c5ef0b7105de0dd81b91499006e00d8345067e081a0b9c419043d01d610781a2803701d400d800682df1384161801882db11fc241858482cf17cc129414d847e078a0a5c31505ad05262f68f6c828707140d7413d8a9e12da09dc3970b563fd41bd413981ce06c418e83488263161c129412d871e3a0a095c29b0c1226c2094c1e10b9213342a784ba81eb0a6c07340f18ce619dc276852b0b9103b63298fe309ae1172073c1af047206c2066c1cb042606b2065c215035a091c2e840bb8d123af42a881e08157134c26c845c813f1344306409b8be6150204cc1c91cc501de2678dc480d713342958584805b0c6407d816680570b2c7f34029869e3a12013c0ed0e750056035831900560acc078802d00ee05dc00a817304f6009c3f482a30c4602142b483270abe001c050804d10a605a42ac885d1f5a19f2013c17302de009c01480b50172026c0498349000e16241a68351101a203c80e809906ee20442a984d30969026651889ed14a200fc1ad407782ee05cc00a802b005a01ac03b819d01e2001c18c80850ad20cb4193855f02e605dc04f80a1009a024c42680f502d2215c429854d0ab2078442e82110e521c9c3ad87e1080619f42478495146901de3f48027013206b2035c02d002a05cc0bb8171109220240358095000d01ae0b9801502e200ac0bb8849004e233c01680bb01721bac40485690abe01ac47280cb0ec603340558623025206b403b80e682532024042840301cd02ae0b88173002a00b40bb8849101202ac073c0e711b902ae06587630fbe00540b98171005605dc4248027119e00b437580850ad2159c19583270abe005c0d680ab0f86191c473867d080623ac3188076815718841cd80ab06ee19f4470863711d5032e0b88173002a005c015802d0dd605dc4248027119e15a42b3832b0f7e1d5c09488dd035a032c05588eb0c4618c447385a50c8d04a60b98171101205dc42480e7812e001a066c59d1cb5032e3ab87bf002a05cc0b8802b02ee212401388cf005a1bac04282b30ad2159c19583270abe005c0d680ab0c4619f43f0876508060ddc470812b0c66191c47340ab80ee0e6c2ce85a511ce137c7d1407785660dd41bb88e101e6134c25d84b90546151c18785c9019e057a035c17302e220240bb8849010a15a4196855f0b46176c3cd8761000e025c20088dc805b00ac00a817302ee05c400b806b005a212437580270492233c47285a300ee23740a1809d0482234c46880ab0e2a1e7c11940ab865a0cac0df81c1041e07dc4ed40778b4605c40b985690ace0cb4195807711d608cc18d82b30f4a1e9c399871b073606fc1bb819d11c201e60798637054501de2d180aa805b01ac01580150ac60cb41958329064e157c0b98177002e0c64078900702da08c40b285710a9a044c03c8077019a21443f4885710ba21640168007109604c407380ab019608f445a819d0cf606fc38d87e4815715a419683270abe3ecc2ed4077805603c418c816502da))) (q (q (ReplayFast.packedGroup 6 0x2ad402f8061879a1244031405f80be00640bc817b00c1018e8418177011a029200fc1b3003d0186270813680bb006404180e500c201741cd8a1c80bb286484183cd143e124450e80df09c20172030c061046a27cc4f880e513de0f34248908302ee023406f406181ca006404385810aea0cfc1a28aa50736037c25a84e1040e017c8418177079a113c031808903f60182031c3cd089e018c070817f02f60b1a072c37500be138406f8aa480c705fc0be816f00c6121a06fc3770031020e00c804d02f205ec09b80df21060f34270805f046a2a6c248808280c305bc030840281bf006402688df014a138423683370aea1a1c1e6805f0032013483d83fb010e15d411b858102fe05e416284b5210605dc1a283370146087c5bc83e0814b078c00c405fa10605dc001805f014a1dcc00d817b02fa0a3c12e8a88814b2a9424485131581017e00c8113154a017c1fa801b02f605fc753907f0105017e00c8aa500a20e6c00d817b02fe3a9c0be87db050e41b402e80e500be02940568019079a05fc0bc817b067e0d140be8df1026a020c17480d31c2e07dc126820110f6037c430405f82ee017a072c0190736006c0bd817f1d4e05dc1a1833f068a0cdc73b89f4814b00641cd8287003605fc0bd8ea720da0174056801b02f605fc753828720da05f400c8177108a141473b801907362aea041c1771ced017e73b89d680bb05dc73b8a1e8033006c02e8575067e15ec19b82d7054a006202eca49065616040438575010612ec552805d201e013c1e6801b02f605fc75380a502ee05e402f823320de375a02fc083151d01761958581010e15d404184bb154a006c0bd817f1d4e0294072805d00be0f340bb90910ee60a3c5448493033d017e1e68157003605ec0bf8ea702ee12540928e0112620a040bc817f10de05f4459833f068a0b84103895080bb0f340728157003605ec0bf8aa51d4e02941958581010e15d404184bb02ee05e454b8a01024a0a3c119886f00be01744c689511c2e06a20cfcef71ff503961e6801b02f605fc5528ea7014a0cac2c080870aea020c25d8177143228a424a869f0d4a38046e48ddf0712403c50f845508c60f3424a817f02fa00c412d40a5808a116a041ce170aea021c2c0832b046a12dc0be801b02fe1f6c0bb83cd0686160c1a2833709a217dc12082a303b607ac1c38f19043a396c2e883fb0106039405289d1139e02444ea40e5879a05e40be893c81070d141a181db079a020c0cf823101ca038c712419f833e02944ea4231879a05e40be88bd01be250a0f5c343066e021c151801b03d616fc1ab83d30b020d0c3298231136e26942d08abc846316041a18653066e15d43448179046225cc4b88625159908c62c083430ca60f340be80e106b208c445d85a1157d0d5e1e6817902fa0d5c46288cc83d7160c1a285e281070f340bc817d03d6020a1e9c3cd14e20a145664357879a05e40be88cd01ca038c45b41eb879a05e40be81ea848315d40438581065608d425b817d003605fc3ed857b068a0cdc78e86e10482006428482870a26088a120c32b0aea021c2c08235096e05f400d817f0fb60d1478e834303ca09040d7432b80360a3c1e985f300360d5c21d8f191496006c1a580870b0215d42c1832a86af0f4c2f9801b0696021c2c085750b0610ec78c804506ae0cae33f8eb1065640c21abc3d308760d5c00d85f31e3226cc00d817b02fe3a9c00d859902ee1aa43808a7113fa2af43da8a6486af006c2f98f19010e16042ba8343068a0cdc14d8eb10caa0d5c25a8287044606c221dc3d30aea15ec2848aab00360d2c19f857b1c52060c2ca867687a70cfc19b823508fd0cae4e4841309690a96147850a846b0a3c00d4177803605ec0bf835b046a006c70b82a5001e00240bb89d2854b385c00d89e3001605dc4e642359c2e006c1e680870b0215d41a1817f02f20cfc1a2833702fa0f4c007800b13ee273414787db133227d425a832b07121244322874d0ea21e0c36d854510de03bc45982a50dc616a42d5843b046a132c357454587a6003c2a2898513e115161e689dd02ae278401489f087a7006c1e680870b0215d41a1817f067e0d1419b817d13ca00244e9828f0fb6296c25a832b09220f4c2a2898514ad15161e68a0b02ae28f40148a5687a705fc0bc817b10de01644704303841e0c9a03dc303070500de12c87d280370f4c01b801b0b0215d42c1857b00f60fe22a0c70105bd141e1c78f3c88b700fc4f043e787b61d0a1e9c0370af6160c1f9437782f205ec1bb42f583ee3b3a041c95f01be230201bc03707ce020c1e989ea8107020c19f834500aa0bd2041c03715920f9c46f8a3f079a020c0ab8a13009e0a1c22d8fe51fd229e41fd84e11bd629fa031c0631075121e0bf817b02fa05bc44a80611069020e01b817f02f6020c22789ea824b0f3435286ef02490f9e53e8037954a00dc008817f02f63a941f34037879a0cfc1a2850700aa00dc243815705ea113a243cac9154a237c52440378a0e2b2455288df079a0d0c19f8345066e00dc503804f050e3f9401f8fe91482138426c8a44806f141c02a8ac9154a237c0bd817d006e013c2a080d50b020cfc2bd817d090e09c4296454189fe403c1e8848907f600f451384131bae286201bc507007a2b24552817f02f20d1419b817d1fd20f541fd8541143e) (ReplayFast.packedGroup 6 0x37540348365027e421a08ac2d906da14bc7ac84291c4d040e153846b022a040a2eac2190ba9198e20b90308ca72c0c66381b919710b0626f82c10ca5195e0da81b71675192632b90388c8f17e414c861904a518de81b8e811e2518c61f280888c5f3e6413681771cc118960db872e8c430f441198e708ad317c42b4461f953e18662d6820a88f311e45124617880a3ca2304c38f1c0116f604080d28b5b0bac2de80e70b5918062c8825c8bcf09a401545e3828e034a2edc04f03d5171e230845f0b8b12842dfc473011116e62cc826d02ee094a2d6d067010d16962f5859504b902ee05d865e8b47161c22e84a108be172c1e584eb073e02222d0c5870c7a184412945858b0e14161c785051e25102620483d4827b0e1409e8382874716441d145818bf209722bdc10901ed106e2c3845c86af3a3c084857506ae0cac82d8e50826f012c09b432788360c9a29fc49312c23cb2120cf4f04820e0a0b8c17502e2124434f831f8dae03a2177c27120e108f684085d5047a22d213cc26d1c8d09d625885128463055c08cced101de1b7c3dd4099801a0264118804b1655026e04d811884b7161c0d78199035a096c0cb4231801a00445704119828609b413c825504a6386418782ef154e070c0ca81ad03fa397a04cc00d0026026470e8b04813300347258b21043e08c408c809908d241243b68dc9104e003459c409b84da026a08cc119000e00341a78afa823308c472580990bf615ec0068fd1043e001c1a7858b02322ca41a78469001a2c7c4c08b308233388408c82a12032039c18f8e2104e909e6136853e846308c41a880068463003459a40998b0209e404c857b0b2e08c40068007069e2cb42c1c2191dce0c6c0d84581801a001c1a78b2e84eb08c413a80868af700440068007069e2b6a1f1c38f1ee10ee614282e2816317d405841c38546070c04341438512050a05bc57d07c502960e883b88147011c0b180a3010e029479c40a3808e085c05b80a287970db41e583828aeb17cc1acc9a701360a6c07a825706b206c22b4c4a70acf11842a4c45d1ce242342a48521209e02220ffc04b03fd158e2a4843d0111157e13681310331112602581ea82ef0c3c0cd8199056205da1f0c4d712f10ee60d6834b0772390c0198449000e025403783e0843b0cc419e821c8abb07d4139455b869e3a1a1d1cf1d1e4e0e8c12045598be2117c22e84eb093202222aac5ed0b2a187c1a58d9b089e036a011c0230345111e33f908120621784223454d872e179c772454b86de394421e816c82f30e0c1c2843d02f1151629880d4863b325c0258b6c853f412c14f831d01ed14e608484611472024c2a6802c8a6f0424299c035005e11341df450f87a61732099c58708c2162400381331471141624484e706c5140e1cc81bb0da914063a9874906f23edc1b044d18a0a237c33f87bc8117161c280808b08c1132e3988ed0898712a403144bd88f63e42259cf9f01a908de30580d48117161c2808051046e117a011c08b0045018e2c3806308c10d5e084858706ae14fa243c587049a185a23fc2990361116e01e898f0d49113e17885331cde054a21dc2470562021a214c2fb01b510862aa84211fca10a2206c2d10cce0c6c12b440386620cf411143f5874a0e0a1f0c23b01910f4e18f8684879311cc1e48372879b0cd434243c98b0e3d221dac36b0757161c22f439b88263ca4239846f011212842894149861e05da00cc01902910dde2f58fc686e30ed471b416b8a9a05aa1afc44501110d6e66b81f7173d0d661758311010d0a0614c8280845f06b40d79043045e096e18b825a86af419c14c8269027203da1a4cf550756022425088e2868b11bc044413787d604da1a1c03d0f510cfe006801115a90ce621f8088866f154c259432b8aa603dc25c43278816022217fc0130b590be60da800b064d00b6016816a85e707dc682425d88f60972068c5031cf6034471842e98a9239c2173c06d005d01c608480d300e20be429642c5809e012c5a940e59cea2a4425480e50a721524162908d09de0222172c54d0aa60782171c1a71bfa03ba0e7c1cb039e021a170c55109750b362f787c4858f10f41d8836e8483153c1b7843d04810b1622e862f08c10a9626684b2851f0e3c1ae425d84ba1172143cdf3034509be12b82530b7a0bac0434019803209ba140c0191b49097600c89c084b700644944241803226fa0b6c01902d901ae00c806a846f006429b42358032152a119c019138904e600c8138846300644b7421f803224aa100c019081907fe00c861883f7006417941eb80320dc20f1c0190a1d076e00c855a83530064261419f803240a20bfc01903fd05f600c82fe82f7006425e417980320b9a0bbc019200905be00c82e4826f0064171413580320ce2092c0191e8d039600c8f4481c3006475c40df80323a5a052c0190599023600c83c8811300642c2408780320d22041c0190a4216142a585490c7e18e41c082b50b621dfa031c0191ce21524846845d0b960d7a030c2a1035e18f42d982bf0c1e135c32a405f88c63f8202ec00d0c91006e008812c8033006c0bd817f06b605dc00c805f2106014400d828f00061dcc0be817b01aa01741b38463079a15d42c18a9b2092115454284890f460e0202fc05f00c2018c00c817902f6020c4a98a9a81072ac4031c0190736)) (q (ReplayFast.packedGroup 6 0x1532071c06116a6035e1868ba880c317ec38b8025171609dc57087790376004c18140258ef2004c2fd827715c21c5c0128399173e018407181bb0582113a012c06101ae17ec13b8ae101c61c5c1cc87790376004c2c3815d176611742448f0b1d061d3435d8dd5004a409c28b810282bb17ec13b8ae10e2e035c5b083990ef2004c2cb815d1e1638043a687511baa377c331902682bb161c244848f177e0a8436480e7202a18f2030c5fb04ee2b843bc80d716c21c5c1cc858f06a6118c240847d176625f4244903f00c22e7c4c08bbe81af17ec38b827715c20e643bc858f06a6035c23181450e8a3724240847d1766209c5cf903f091225f206bc5fb04ee2b8407182590e2e0e643bc81bb002610e45cf87470e9a1aec6ea8783004a409c2d5810107b6190406b861b05f6057454088df17511d1e2fd827715c21c5c2c38f0b104e12243d446638f56116221cc439089f2eec0d48ba8887317ec13b8ae101c61c5c1cc87790376004c160c03904b21a6c35d843884ef17ec38b82c117161de40db8277173e004c2c38e4b04e200e4129827b1f610b0613b8b9f0b0e1cb415a827104aa0b04231904f08fa198c1d4813c8583163c2c480db01b2113c160861a8cc72d845d98bbf092609dc5cf87790cc625f406c8389021e04f2331cb61177e09dc5cf87790026413c3de838906c61d1c6ef8f871766198c03147bda09e0e1409e8663894211d4044427784ee2ecc331848906ed198e2fd8717071e1de400985038b1237ec70042f18b0e117c2c7825505e203b213bc5fb0e2e0e3c3bc80130a062d8413b8b8b036e198c096837b08c61d346ec810913560632331c5fb0e2e1de4009850316c212242478615977e0a7e084861484ef17ec38b87790026140c5b082770912123c5df82a11d1d09de2fd87170ef2004c2818b61071e16244be8463000e042406c829f04ee1d6c0e780948a070e3c3a784910dce1eac31b435984ca1c9a071c779002617ec38b85030732038c2fd87790e2e1b443318bb30e021dc46ec84590f561a6a071c5fb0e2e1de4009839909121b4437d86bd0376009408087790bf61c5c0718b6101f609ec31282b51715038e38b87750ef2004c1cc866317661b4438087710df61af428181bb0b0e3be401287ab08b2124c0718bbf0c4a0d645c547ab80720f6c27083d71751198e3bc86d10df61af40dd80250202198a3bac775177908ee5b084c3173d025601a802f012a08ec75b47a988ba2eca17bc331067a0b2c38d40f181e20bdc01547a7859a060c16580f0890b09c424247a5872225fa164c26905911e8e02881ea8f3f123c215479b9d2a1c5a3cbc157092203ba29bc4db0a6d1dfe08486b78b12161c13680d904aa1adc069477d8b1239ca10ec21d1cbd1dee25380628ecb2edc2c98b808d1b1a3434786028e2f202c319c5890e2e00fc02286331cb21f1a38bc76510623f2c3198717130a107238bc81d0e2e004c2c38ecd0fa61c343bbc2591eca0a0a3b2c7650ab618ca3b2c81d03ee1c5c00985870d361a8c3e98dd90e42096416f81b3035a08340f982c304a91d8e0fb89948e0737d4381858703421d867dd81a48c672ef42c78bb6856b0a6413740ed8bf2117454f861b056a18cc076475f8b12161c08b829d0e511b7e36f8252866b010479240a7866a029a3adc1cf03591d662c382b30572094a3abc049208d0c0e02183028e7713844a247359886321c46b8bf28e67161c7ad47318b2a1644355857d098d1cb614d826f81ce161c137906704a51ca633f82ad1c52184431d472780563984392c289010d1c6e2fb82570cca095417b82af010d1c662f3808704c60a2c730453f82ae14fa29dc3a10a7508c624982308e2b011401f8b6c8e270fac2364711882e0222053c245014d1c3e1f588de8bcb192420f85e48df3003c5a646618b0e1982377c7b31bbe1f3a330c8e90cfe198416646eb980e083c6894237846e036a371c4eb01111b8632085c282cf09ec0b3455789623f4c51c81090aae00b236fc5ad04ad1b6e00587348a4702847c143f78a460fdc28646d9969e07dc5f946d584aa05dc0b341498b2609b413c906502ce05240cd46d18376002c0c646118c22027a268c5ef09a1020e2c38082898f0d2c4e440c98ae20322081c4c70205070e15881c28bbb00342ee46cb81ba34020c8c23f032109061d282408aab17cc5bd440d8bee1032242c4850aa901862c380608d830b3c3e5433f80260cfa163c591058d1ace1a78dfe887f004c1b14077887e01da0a4c2b10291192620f838285e30bc432445638a46158a0f1c3a703c51abe12980cf01ed1ab62fb840d127d00c64c2834f000e00c40258fa08d4f011465044b597ee07dc5a940c7818e00c224ec54f0aa217320bdc49d011103262be8109075212d2063c08909a60324063824502f51a661c88e008d2f083c6904689888600ca343c551124d19f629185470111140e00685028cf7194c58b81b7162119de253838089f3171c27c80888a0f0044283461993620a6c30c46738bf218fa337c67f029519b62a384bb0aee1432135c34d1bfd08de11b845c84cb099413580868cc709c423e80d88a9713fc1e8446b809e06a20bfc08702fe074c0ca44298ae2198a1b2c047016a029a16cc1471c890a9e208840502da152c0b78372827f3fa427f83db07b20fec7d440698d82) (ReplayFast.packedGroup 6 0x6a45dd411d804a2ea41868b53008601745b0802517520c345a9818900261c5c08e8b8b0e5a09bc5df827b01c62ecc045806316e61224498411d804a062400983530e2e17ec0c0859b17520474570805d16c20c345a98587028a06d45d9808b16e60cd479b8dd10e1a1bb412c876704aa2efc161873b01f90476098906081c711a4249872a80bb062406e82b501c62e2a012c181006a02540128bb30312004c5cf8717031211a41a982b50bf6166c5b087a100ba1db43b98ae11b92000c2ec803905362ea45df89690ce9009601a802504de0a6c5df40eb8da23b5c7854025973e025401a80250eea2ecc321848f056a04cc5b08ae104de09ec76887b90ea61b743b88f7101d641241c4810108c62e4c5d4836d07ca00c2012c095006a0094009838f023a068415a815d16bd0686234898282bb190c1c7849502361d443db81930c5504761c78bb5056a123c5b286370e9e1b9c1ed803909c20f5c5d64095823a2efc09d8013006a2e7c15a8b61092a02545708eef0eaa000c01c815c812b0ad45b0849506a600940c0859b0026176413d81d1201a0ad45b08589000e00e404a81011dfd04ee08e80350eea0ad45b08b9f17262efc2c88495176e190c0998ae104de09ec76887b90dba09bc149827b0b12001c07582bf0202073c23d826901b104ce0dd813a823b186401ac035171502ce2c387950f261d243db84cb087d00d65cf811d006a376c38687530e9202cc09980130b0904ce059811d006a376c38587b70e1a1d4c0c087750bf616742c3859b1c0a11ec22e848906f63b441c48bbf06da126433e83e5175102ce08e80351bb61c2c3db870d0ee21d4c2ce818101661dd42fd8bb30266002c2cd8ae103421224248848f0c2a2d820d0c59d06fa11541bd8ed107f6118c1c48bbf06da2eec2238bc08267047401a8ddb086e265c0f7869e8167376c38287831bb21c343a48df5036e00941c781a1087e16a42d586910bfe27fc059411d806a2e2c5db8591172605145d9811d1752161c1168460823b2edc2c88b93028a2ecc0718bc109122edc2c88b9300262ea404585db16e624c45a94103842e02a2067c58701e2197a01ac27b023a2e2c5cf8bb70b222e4c0718145050a2ecc5df8103091200d45708eef036a04ca01acbb70b222e4c0a28bb30b0e00d411d845e806b040c24c84a30b0e094c12b82eb019e00d431d831504c6021c23b80c3011100d606785b30b6200d2081c5911726161c129825705d63fe4230863d0ce6118c06783e10c9a0c540818235010e030c570411d9716047413d858704a6004c0db825903421bec38082b7174639ec38a86a8856f10dc0d1820d0f0e37242c3838f1e260de42d585a909120fec32086270bae18f42e88bc4823b1dd413d811d050a2efc15b8e7b17810ade2c3825304ae0bac2fd859d04c640643378bba823b3f440db858700722d8412b825304b237440058ae1023a26145d440b38e961d541c7837906f6048421f853d085a02cc28b84bf0eb906265db85911725024e0848f73006a091404981dd06660adc0c480d2857f06b40d7856b012909de3ba8025177908ee5d4822d89fe2f020c9c27b04dd05165d48193173e05140308765002600945de830d060a3ffc5a94193828a038c0128bbd08d201843b280130d2a0fec33a8ba8828b038c0308765002600945de803900061dcc3a587a1082a2e7a071cfd1004a2ef40718bb308d201843b28013028a2e7c0c980611fa200e40128bbd01c62ecc234876500260e2434e843e832700e47488384828b3f4401c8025177a038c5d9846916c201843b2801302062b840a283891e1a06cc35485870e021c343b0818c828b00945de80e3176611a47e8803900c20bfc3b240e396c208ec0a280e315c105765d481eb1781051603087650b0e06d4081846308ba122477781338e061d52081c39100c21d940da843f0e061d2a071c061176e038c0ec81090b0e0f0c38c8bc081c704242c4800700c21d940098587006a00bc1c48503091204cc29c4061975205145df81031766038c5cf838f004a0d4c2ce859b00c22b844c2808b16a62dcc0ae877f16c1057608d82851fe21ce20a2c02506a616742cd8ba9130a2d4c0718b9f071e05141bd87551bea0a0c107827b034606cc2af414582062ecc071859d00c22b84244802506a6166c2c3846108ba11c40a28639055219745e04145845a195415f85328207038c5cf838f004a0d4c2ce859b177a25fc3c4848f16c233dc5df40e382062efc0ae8bb301c605120aec06115c205741d483ad02062efc0128375177a161c11d806309420a1424480891da21ee436e80eb020211dc7a4852701a905760818bbf00c22b841ba8025177a0e142448145176608ec142851d1da206cc3dc851b006905160128bbd0c86161c2348e950eda1dac3d987850c563eec7834103804a0d4c2ce859b02061624003858717520b142b982828263104c5dd4103804a2ef43bd8bb30e1a1dc474a80e389122ea42898bba80c300945de8587037200341cc80610e1a1c143a987490f0605142bf85ab08c62ecc321845d0b0a2efc2538b9e80c300941a9859d0b363d2c13d80610326157a030cf4b04f604c202bd01b045a2452012c0e3175201845a987790bf61c5c13b8ae1004a2e2c5cf805707f60e64009804f07aa14041ed870d0d9e07a4561405780ae))))) (q (q (q (ReplayFast.packedGroup 6 0x3dcc2088f0c88133dcc78684090823091415881dc8813392c747857b095e024a203c10905450fc632083f0880b123c3d241a1872206821fcc391087d0fd6149872487e3372421b837b0b820692170c0b101860b8406740c38936017438c810901850f861dd808887af09ec17743d585a6021a0afc26d02bd0f4e07c8382879b17e40bbc4a90a922a420afca9f02ee057a1e5c58f028102862588fd30aae028451c432389da0c8a1d4c089064e0ea41c143b7874a0f2c7254275876e09d21cfc67f0556135c1cf43c98b5a094a039c53100e6054a0e6c087039a0a8a0dec1f7001e06f207cc497040100b601680f880d31a6c6e6825900d10efe2d98610876b0ea4044439f8c721e0431f42fb85f62a02110c1e5066608821bfc5f10ab213d422f4317862e174a1b9c3d1080e1c421b3c3f51e9e10441b340d588f60ed41b683a501a90d9e202837f02da0db206ac36708f61284254836d06e60e7c1bf85870b8e035404443b588f6106c1b943ad8bf2159a1d5c4d5099e3fe21d0c473062602240778460873713ac1e4436b8742413c1b6436788de0e842e5836a86c311141df435f899a16fa1aec35d0942125c0b7840506fe171418983b486bb128424b816f0c2e0c4c1e84339847e3aaa0fdc56d0ae215bc2a3854f03f60c2206ac52701a90c7e1d2819f1e560db43e085871ec50bfe23983ab08e60fc2179ce5b205a091c0d6419f873e067c1b642e59eb61a1c7a1417b895a05ea13ac3b30111076e0b784730a960ce41b740f3861603ca0d4c2850581067e21e8f2882df0fa431841678bea13b47a440f3894e1a1a077c5470a9e0f4203dc04f081101762fa808901be1294230402188d6104c02e830b00f603741c182751ce212bc0ed838905fe1224124844b068a03bc2ce90610b5e16dc0cb82e51aa60cfc1028bc105e630b46828b4312fa02b416d846911061af43c7802081df11041e69030819319ec329819f0376343a03dc1db00ba01ec0648d530826144c1c1816f07a10326270807b06160174209846b0192144c24480ef020203cc1fa8c9508b2302c62b876d02ae0c7a079c05d01920c2c22885130a8e142c290852708260352077c0c90616114402e85470a16149c72740d581b603cc06a407b80f6032602881a880f7017465a841300ba0c2c289838307121224235807b001a00440098b8916ce2d5c574815720c22ee400c826d17963a543b686d7019203bc0b38bcc80f70c2c209807b0a260f4427084891d8d01ee022841307b601ea1a2c5bb133d065e0cb901d05e10c862f9825704a619bc306863a862b004c482430b80ba0c2c18a8d9e823b2b0c76d811c85ff017420985d10b9a0bfc1e943158642104c7388383092e0c54189432188261e641ec83d10072012c1ed838307120c847d58b72864311ac02e841307a20f6c1c183890642004446c8c2c86430f640258bc0862b15c402e8413089617442e68e71094e0f4a189c4f50dc50c2e18583130736104c1c181a90a26168c0b78372862701746a9416f85ca05bc2a88428861701746cf430981120fe42a383d081931ecc3c386431f72169c33c85d70b990176209834f019201741e884fb09e20e0c28984cf0112112c1cf83a70b9a196476a858c85d70bac007800916050bae5bb800b15ad01762ad805c837f010c0228be2833f06d4329411d837216a2079c2b90615017602e83210192104c39b85130612182c2a284b280bb0c841ed80c9082611ac1a78383035239c4257849f062a076c0cf844500720c240b785310a5e0f1c716805d0bee197a02ec0d505720e0c73880f3093e0f1c02e86b480cf11a4395405d8d061674738848907060e2473a825905860bac2d6865b010e05041368e1f041a01746a183131765017602e834500ce0474007818f037e1bf2033c1f30e461b143a4835f06ba2c0c0338bec86bb0cfc1b04345868a0d721afcb8508d22dda1aec71708d233221a2c1f70239017602e84550ed637541ae8d1116320c6c6644321882641840ed83830a26133c22283a506123d3419080890a62111c06a8109096d0c862b683f8819300ac0644315870639c4257835e86130e0c1b3831481930c2420983830192185c1b3862081930c242098f9303fe144c1c187370a5a0c542a5862101920204730431b80161d8a18ac383088a14a41fc430988261cdc06c80db061207fc0a990970a620f42189ccef03ee39fa17fc49d0a250bc672f820704861742172c4131e4d0b8e1a58dcb090905d6641846918dd0076264817500390b1611c8dc68583055c10782e2857f17dc168820b02be0c6c2438a46856f19c42cd427785ca0c4a0acc5871262056446b423b88fa0bc211ac1c3032908b623483211d2907462c38f8104da3c2473e825480c3035c3b287d704ee2e040308b8b056a2d84396826f177e09ec11681d1176611a446a422d81ae1f5c3b2806117162e042c3809a83a33e0413682a91cfa3c220e2c58704ae094c32e809f813e18ea0c4c285092a071478940b38c8602cc2d5415d87521a241c1414584b209ec54f413189ea13ac1a28ff881af04c45b9811d0b3a060413b85fb0b36009406b8b5317522f045dd8617082639c481886ab091219e45df8fb90f721eec36e8df5028a2d8415a88ef171505160ab8f2301de064c5c54057853a015a06bc0d7004904c65d4802500a2) (q (ReplayFast.packedGroup 6 0x17dc1ba834f0d521c34391820f050609ec07f8025804a384a07fc1f70fa63c540f940338bfe3c42018c03101fe011400984070d5206dc0da870d15be00cc57840ff808a00c40fd80ff0bee004c08b80030d521a7c3aa870d0d7a060c36c8ab715dd060e0c18add0eee1f4a0c1c013036a1ae41c8802281ff011401881fb080e06d4579828d0bee269c1a78e29008a004c00187730d521c3420381b50226133c18284691d2a1e8422b8743091213841ed840d07a2148c07f867f055a0b340c18555049a0bec70c40ff850609ec07f8afe851b011400980030ee6101c0da834f1c5a0a3457a82bb15ed0a361a78013008a101c0da86a90e1a000c3b98e13099e11a414642bb88d225aa146c96b1681092624a849e825b1224231812c806300c4022801303f6045c60d801303f60114354870d022e00c4141827b176600dc730411789fe172423181e10912375c3a183fb07b6152a05dc0f1081a02ea018c1fb008a004c0018773080e06dc0188249051a2d443e98259022e1acc5ec87a108390a3612481fb008a004c1ba89b3066e0092124c03106a6067408989b3013b0acc2cd4033895e1f4a018c1fb008a101c0d985f700261aa4386800306ea00c401984b51b9a0964730802b04f60a5c1468087034e309c2ef86f2806726e43a58773008a004c354870d057619fc26784690afe0e7422b838900660f6c270824907a202742e742bb8e961dcc02280130d521eb415d84690afe0e7422b838907b61384019836f07a219042218603084219a215dc70d099d00c60228407036e06cc00980030e960d3c15d84b51b9a09647308e131c5a18cc2bf803107123d5c1b742bb808a101c0d985f70026000c3a586a90e1a0d3c7098e2d00620aec1b783890afe133a1b7c36f006500c61de857d006200cc26f836f8492170a0fdc55b03f50a9e1f5836a83f70dbc010830d03f6004c007800b054e0edc1b38ae2876f01140ce84b6854f00842548591054e3c9a0fdc49d06de0c340228021097e07ec1b78021076e13267908d4e876f423c3b984c9076d12761b7836706de0c3402286a90e1a00840ce84cb093a1bac7e08d4c893b07ec1b7830d008a1aa4386908f0e961dcc0108415093a30bc26789b2893b0dbc186834f0bd21634267849d036e1c5a267c20f1f8218ca265c1fb06de423c3a587730042353c20a83b78b3a0da631989b286cf09041db836906cd13263a58414897f1aa438084bf036e1ed41818b54897f195c1818c228953004c25444b78dd635347e0870d0d5212a60078b94893b004c02286a90e0212d40c5440780261272159c5e704e23a8c177852d05a20acc203436f8ab60dbc0078b9e86df0d3c74d84a9181a0dbc181433783ee3b341078dcd0e460cdc0f9436f836e3592046c3eb1f9204142c8808d06dd12a60fd834f1c5a12a4790804b008a35a400183051a5d12a60fd835b069e38b42ce89b31e4235a469784a9156e067401a84690f3a1dcc3a587af1d2a115c7e1857f0d1a139427183dd09822a3477a44b187123de2257c259090e0a0a256c76f08ad12a60898714894706dc24ec6a91ba212663868259034a121e13d8e60877306dc18143619e92024c1b083728187030c357824d0b7903ce7a6900f0bea13fc07e84a101e50c9e80784a109fe03f47a6834f09321ab20fdc1fb1ac60b960108d9883f70d3c1938e2d09fe17d478c900f1e9a0ee401081fb01fa03ce172852b0cca03cc32f43b98bb63034224835b173e07ac01c84ff001e051610785f501e2199416181f30e3e1c7421b8dd9050605140c743278772121c0108d99061a00840db84ff064e403c22480fd091212746188bdd16aa0a1400781f70e81127e1428930893b06f45e281a916c5121e1dc8d630bb611242438c0f037a2e82243c91f03d63d3480784cd0892176c27f8483090e247c22485db033a00d424d81bd1821126e27f8f4d069e060c24cc60701e1121e231819d006a06f40db819d18021ed40fb86fb1d5210dc1c483990ece2bac0498bd489070da42398372877335940ce8021061a365c61184ff064e31cc807815701fa12246d58697077103ae0db839701d63eec756419f833e0382213c383027a153c2be8426857719447ab82bb04a50f262478e76868b190c0dd85aa864f17d40bb421384263cc2134c64912460d1476f423b8bee0a641e48ec2829f09a40a7856107523862065c327019503e6138823a817b128424b808901f2084c05e8fdc874f09ec07d42ab853217620bdc089074e0e120aec45d0c1e0aaa08ac34b0b2a261a04bc34b000e12b446583a51d3e057404b817b084e120c1b681150ac6060a21ec27b08790cde161833684d712c414e85a104d510462708182813f045c14e809f0aa90cde12c8e46863f001c2bd8e8f0126133c19b40938822024a17fc0d508f609047a7819f063e172c250867d05fe0222049c57b1d1e154c0494485890217e423d8e051ff219b424d84a50a1a15e47b1852706da39ac1e244818bf2035423d8e051ec63fe4250850c88d70a144cb444f836e2dc21e9c2590c490e161e9838488830e24787443d84b21b6a07dc26f1c2503de07b8f9501f505e60bc8160886303ec0d98430885b0d2c21643599c6a0d6221cc34d085b1cb46ff42798be616e413c405780ae09aa20dd0131ee110261d28408882702fc0ec802e8823) (ReplayFast.packedGroup 6 0xd2c7148115098e02dc39841558bee0004089822b14723a3c0848d7f02aa40f418c816b1f82199c38682c3049a1bc4487427f804a016404b832f0016123c0d48b2b041e123c31180250bee3c6463181a386960dd40ce827e813f0bbc04f4097804a016418e832906c201640058013022600940d18d5916560d2c714811511960e947a7866107060b441658097064239a421d86e8834719fc08980251a6e34b458a81b703822f84465820f0346313c33088e90e1a0b0c1d486f1056e10444a2436180260cde2fb8f191a710ca60128d82863b01640128013001e002c194832f004a06746ac8ba9063a2caa197c0131a710c761d28e4b08120c747a743298bee3c646968b8f162a0a34725832f075e0c76309813c8617024c0034059804a01646bc4305836e1c0438683050319016602c80f0858f0114251428f89ca138c21784c50d6107b61dc8d7c80b3009402c8fb50e1a07b42fb90910ee63ed438682831b0609ec78c8d3905de36142348e9512d612241568d8680b3009402c8d78851b17dc08483c308261c6202cc0f100b2009402086a90e1a07b64778d7a80b300946ac83a3004a167402086a51bbe1a6c6ea85f71a72105402c41178122318a078c0251829033e0d98efa8187035c0e0405990160502012c2c708920b1c2ed8059004a0b1c0f5805119110166163803100b20dd416385f509fe00941a7819d019e0a9c7a4846108be07ac2448463099a030c07882eb19960d8461e81a903da0b02078c01116fe3c4c5c1874d06e637541ed828e81870b1c27f85f5004a033c230845f099a3d24757805906ea030c175840d051a332a061c2c7004a033c02c8375022600440618b82819f009418180591992045c16340c3869e17d471680b109fe118422f84cd20a603c43d380cf0d6a15447ce84bb09fe10342fa845f08c23d240614059858e00c4012830b00b2258c660430b804a016418e8cc080b30b1c2fa84ff15220164185802508c203f42448065188e06a4684431d804a0c0c16385f509fe0c740f085c908c613347a483e706e50c760128cd881e70d3c1858e2d01e50b1e012805919dd060e0088608828b0024056839703720cb2012c9850ab6009203ac70d00e900960148059004a051419b818300622f8a0c1c5f509fe083c1948b6b08c2117c0f5818309120d74266831d0a960e841fd82c7089e0a1a0a2c029004a01640a28013066e0e4c5a4803f022d0e4e0098043022d0cde5b7832917cd051619b814517ca0c2c5f54145828a2db41858b74828b06f40fb814519360c2c655433799320c2c653414583d600e427f8013069e38b40a240598ab600a419b805919110dbe718843d1cf50cde4c28029066e01645b94337805201645f48329801e00fc35487230e1a07dc107828303e609ec1618e3280b3114402c42a797da00445a541ff854e07fa181c03d00822d2a02cc98500b107e6006833683db09ec0f6406597de00845fc40598ab60ef40128bf7004a2e041ce81f9076e00941818d0300ca01142fb802506520dbc37886cd041e12440ab82c1011e09ec02c82570586048a1b7c34f19fe08ac62243298bee0d3c386828304f639843948cfe863f1244160430380ca00240ce8375004a123c0d483030ea61dc47b88f8b08b20e241fd84e116160f640498c448607188c004819d069e1c34141827b188a0c7c585427f800e024c18f838904f60ca2032c02517020114354870d04fe0a0c13d85f7004a0d3c0328e6119fe1ca468141ed8bee332c1af8cce80cb1aa438682830d461b0c00187550f720c0c24783c91bf23dc427284e3072a0e4c78881ed00c909fe354870d050609ec00185f7004a0d3c6638e610da633e439482bb19f507e61db839d004a07e45be831519e200945f98ced071e01042fb8375033a0d3c089873d1f1e3cf470083030e1a0fec1ed848903720a0c1e88b0704f6138412b82ad05860c7c39a41f9876e0e74012834f008a07e45fa8a09141a2d2c283838f00220f7c1ee8f8f1c0214f4200848b1e3d07e60fc8b7f170609fc3a983e3104e2e1c1158b5884ff2dfc2fb870d0f5a0a0c13d8e6104b2380c3949085170d08ae3af8e2883f3011410785f700221e7439e83030eaa1c34391828304f6095c73082c303e607b411581f906de1ca41e98a5f19f60f247b8848d09ca138c1c5827e87a70f8c68143b7876e1674012834f0da6384a1dbc025069e0edc1dec02519dd0ede5fb859d076e00443b28e12876f01142f385f70b3a000c354874b0f5e1c3403a8283036609ec12b8e6105a20964131808719fe384c2ef871708d215fc30283890dc10e761ce8025004233fa1cec02519ad0dbe02289890d521c341b78bf90d36375435487ad0e1a0a0c13d8e6104b20c0c67c8d0708d2150c2bf436f85de09ec1418bf8866f0e442ee8fb71f1d043e1de810f158d04161f58fc9066e04121afc72904a500962ad8024852f17dc14b82d104ad0c961fd8324866f13841fd8dec83f711b420c8446804b2614012403189fe3e12012c031004a01145a9800f0d521c043da8c20804b011401281fa860b09642438dda85f709ec1e942bb8ee61d544b58f171ee1060e2fa83e50a52060a05dc5f709fe11e405d428d8f4e0b820c1c4ff08f2403c1af80ff8aa23d6a018c03103f6011401285f71e323012012c375069e03fc007802481ff))) (q (q (ReplayFast.packedGroup 6 0x1fc5c78dcb014634fc0a880cf858e328a051c19d091e3dc41be838907f62b1c787810b000a077203fc3050e921d4c1c78f1307c604841bc848907b60fec3548039053e00040128baf016a01fc2b28f2f1ba5027e01b8001004a34dc6308ba7013e02d40518d7f02a21a9c06784068147004c04f8037004a00042478d7d01461a9c203819f1c01040e05c80c3801e00fc25140b9806e00946bd40a18026003c04ec1231a59015e04e80a1006e009405c805718c502e61a58c590456356a050c09d004a028463180b900023b7406140b9817206dc01b8001004a1ed405f86fb0f0e040c5988b2d1d6219242588b2e8207067420440b980023b7401b8025033a2e9c01f81f708122adc59440a1869600dc0008025033a357c6ab8c591b963ac40db8e7317361c546ae81f70f6a2adc37d8b1f0f0e12c4185409f806e009459481b506de1a9c203409d806e0004012819d013a34dc6278d2d036e23d45c782df0df610dc3c38d3b0382107c3248919071234fc7bc811d1a7a2c543be82b2813b02740da802506de328c0228406813b00dc0008025013a027c02681511c96316204fc5ef0bce269c14b8087013e0d340508b2d04562bea050c8ff0172392c0508c6502d2107c081409f8bde31646ad829d0cfe027a02bc26b00ad027601b8001004a0274651804d024e0b540a388f50eae058c62c41479c962e6a093c04d03ee38c412c82711bc61bfc3c68e4b1abe355c8428d5c813b0004012809d024e2c7c47a8ada824f17dc01b8001004a045c09388f51b9602d462c810907862b1c017871920ba08fc0028425081e0fca093c0c31735045e6ad88f517550276089811700aa00dc012819d013a2caa08bc025022e070462c411780aa00dc012819d0bce02543da86ff0f1a07046af8b1f02120acc2968d5d04b2421204ac1c11aad00de04a80011efa00da08ac4a102f500de0008095006e043e0268e1481d31c1c4b54037804a0cbc0128037165601f603e816a817f00fc18d407d83e207bc7a04037812a39ec13d8e3104b200040268025017e045c01b80e9174a3cd40a3810f016a1cbc27984fd00fa06cc04484451e1d03a67188259002e03a45c78049189e3cd40fa849109c2063c770845881d31df471882711cf609ec12c872f036603a479a810f1e1e13cc27e83e081d32d740748bac806f025401b8e3081d312443d0822d07e21db205fce7b002a38c412c804d0226392c1388d2d1aaa2a1c6ae84690fa602fc5cd8701016a063c0fa82d8814739ec71882af052a028a04ac09501d2009400080590bea180400080950026003c01280e900b20d446e58b8e80b3003c02c834b1b962e9204ac02519460114012809116560454354817706a20dd401280011b9608146c180b1057e0d446e5870d0e0202543e982df04b206cc2f38e610a5a09ec08681a7010e083405c8126833f06cc2204177804a03a46bc41158002009465181151ab205dc47a8ba882ef01140fb8ab7165505ce76e8bae82d72adc0f482f882ab24b46c14115804a00046c1892d1ab103a608a8f2101d104962f385f7024904ce247849118a9049e2ef824a824b269c14b8365042e021a091c8f5171d04560128337004a328c0008045033a048c0018091080e1dcc0d98b2b022e318c3a787a1071236147878114824717dc02280030ee61d2c6ac84150796361208bc5f702120f0c38c81d9017200ba08ac64b056503c6009800f172103a600980251a7102fe3a487711f8610fc22a84570a6a14442608433004d01267188e7b055e17dc58a8b8f0092179c0a382d90d8202fc0434001804a000465180e9001e004c5d48ec11a7103a60128c15004a00046518e7b04f6010c4d740c18c8604ca04bc3910016000c700874b0912139c1fc4091801606d4354849904bd007624a851e800303c40128001003a002c595408f83c619da02ec47b024a0fbc070401d800200940208b2b036a1a7c21b825f04b2398413d81728003023c02e8013003a059c08990530bea009404b80911a72169423d85811c0a3fe42448c6303520b04000827b0389025e2fa86011a7102461a8819d1472024418584a504e9017600e81670bea0d44012819d00ba381430084f704ea0c2c04b405d8226007482985f506a2009402e8091012f010434f84a3086e31840f68283049209ec1af8d7e81230dd41a8819d1472001c2bd85370912024c13d821080bb044c02e8d830162010434f8437050609ec631824901220c946c3408f811e025c012801d0182039623d819e8183059c05b80131a75025e0128d58811f023c04b8025003a01042fa84a3038205dc3bd806318c235fc244849e816f07042e5806309420ea204bc025011e01042518d56811f0094047801c80bb059c2fa8351000e136c029805d077603047b9408f8bea3564072906107f6045a00ec0f1003a00946bc4059802634d200ec02500b2025c197834b06ea002c194827f0bee007478c8b310cfe04544d3822b016e406457d848904f60b0200ec02500b2025c197832904fe067410781550bee3c640b580010cfe04544d3901904f6222c11e4001841e00045568c691afe055c160827d036e3f0413d82870e1a095c1ff87530d9a1b7437882c306f6023c0748123024e145400e416b8bee3c641a5822b034505561a58375001e122424880b7175e31a41468154816f) (ReplayFast.packedGroup 6 0x268405e814101462cb46be8d8b04f60e640dd80b2817b17e400286df075a0c8c05e83588207023c6c740fd80022ec40fb80fc81db0004661407780ee03b407c40fd9b0211ac63540f981ae3622076c09501d70004671407780ee023c0aa800480ef00141a6801d1d36345a00ec5f9000a0d341d6861f019a01dc1498579003a040c132847501d9017602e812481370114651408f861a001203bc5670942125c00283b50709001603b8021000a0c9c2b4855b012501de60a8d89000a01dc2c980b080ef026c04780768137023c0028d83021e361a047c08f033a001431180fd079a318c6c180d1194602c40478285033a188c1e68005057e2b14161815903021bdc00680b71655023e04d8569011e364a04dc09b011e00140878d1b0b06020a04dc08f0ad23632047c0050c46360c1e6808f021600142fc861f01d60a4c04d408f9b0600140e082bf1a2e020e0a180f8805f12247b34005805e0014031c61706ba04c40f04005805e018c017853b0bf2001424040778ad2364a031c0631b0500be041802f011e0084619402f80ee020c01780250042342a017c08300ee00bc04a8cbe805f020c03b8095027617e41d686df0c8e0514244827b005e323209dc0210ab60c9c065ccd100222e2203bc083019601dc06bc0211b6d032e0418021011e36b4065808f010600840de855b178d032e065808f0106008469540cb811e020c06580130c8e035c0108c8081af035c2fc8145004232da065c6470042314c2fc81450042032c06b8c928197003c2ad8b94811f0254041c14d011e2fc46758cc3079a3104065808319760f3462080d1194617e467481a90912159a065c0d1194607041e685f9075a1b7c71a80d70b961284144813b0132053c079408f829a3624065815c8107020c047415d8002345a065c5f90dbe38d414480cb06923ccc27682f7010d032e06581518b360702065c1c10b96032a0a6c3cd029a03446c7414d99ca328c0a68d8f000234620a6cc17075a12242fc86df04f634ec009893118c9051e0108c14828b022c0a0413b8fc62e3c0078cc281cf039c11081ae824f17e412b8ac51fb60c5a049c5f902be024c07e411585a617e40af826d057e094c08a82dd0386397c17e41258bea059c25e847b1c0a3d4c11b84b3092e425c091c33b1c21048615380130df1047608e8b1d00222ba208ec009001a2e6208bcb8900122c3a08ac26d046a094a087c5f5069a264c047410d833205340cd40fd8bf2057c13682a9098603f2085c15f0bf209b415480fd84a60c3c151833b0eb20b5c2f182dc816b066421a819a811f02c42fa84a702ba02d2041c0b1094e03f40478ff9081611c404141038b361632047c0fd0be2129c22e8521011d026e2fc809b04da0aa478482ed05ad024e0e8809a800b024c00240cb86b20c8c06540f99de20f52079c087042a1d6a075c28905263bc40be808704ce0952072c47d06ee125c2fc80f905de09c430e40e185ba0a8a049c0d51c0a158c794406381623d7c031809301c102d62f880b508b902de0b380b681af0eb430f848904f624c2067c46f03b5030e33f823c817f00ec0a240b988de120a05ac5ef073d029e15881cc81470d3407d40a1881a1c6a04fc239014d02762f986d4810708cc041401d8ada007204ac021064d024e23785c4812338d4393407f8a8e0ba203bc45101e501ae1f4839a80b30cfc17540578be6269a000c1810001012600686be806f0a641ab4035892e0452017cbfd1262312a00ec52500d61722002c4f909de171a000c01d06ea0004002835100ae004c007802f1b9617dc024402f800a0d440008dcb004a2e3a002c001000a009402c8037000a00bc03b401d80fe00740178025006a000200ec01d00ff00dc000802500fe059c6ab80951afa23d405b80d7017e2ca203fc005006e01de0128d76809304ec12e403586a2004c007809d1b9603945cd401d800a00040128d55005e003c47a8ba4800b015c0078049000a0004012807700fe0d2c7588dcb06ea06745d6801d175e00d4714407f800200941a58dcb0016003c5cd8adb074a192408b4077801e0d2c01b8001004a372c5d34049800a02e40db85f7006e0004012819d00ee1244075807f0026003c58a8b8f012238c473d82d52012012413d819108823ab2048c0250026003c5c785f7092203ac58a81b701ba00040ce80911a7a3a8c17782d104f634ec756812507120a8c0868ac68123004c0078b8f01ba007469f81251a7501fe05c85f7092203ac01b8001004a128c1828753104e19143508b1507120fec01f8045171e328c7878dd31cf60b5480482c480ef000401280a100af02e4017c025094601140174005800a015c000802500ee01fc061834b000200940488dcb16b902460128001018601140488eb1036e0d2c01b819d1dba001c56d8bad01260e2420d8bab045605ca03bc34b006e0004042802518c23b745d3800f007e01dc03fc10f194501de5508a9d211e1d543b98d7d045635fc24783c91ee225ac147837c805f328c71882fb1cf5001602b80250206027c63181b70bee00dc000802500fe004c0058b8f162a372c05a8109158e0f0c01783890e3200141fd807706f23a3c3aa827b126901fe1ba8037004a01fc1e080a3162a0dbc06740a3806e06740ef81b7000200941c788291b9601f456d407f860a1d4c01b8001004a)) (q (ReplayFast.packedGroup 6 0x361c5958eb11e4236140768d7a807700ec39686b2807700ec03b8f21185901de03b8c2115e630ac0768c288077039c2c8808d1e422f0401d8127826236ea073c07701ce36ec6d48db901da2d0a073c0770696384c11d80e718e22bf463d80ed18f1039e014804309223ffc76284d908560fec270804b07a203ec03083db04f60bd44988b0081931244001874f0ee610ac1c4904900a2118c65a8e51032624c204fc2811b7d01be247806d874e24c2002c06f000a01b4073855b1a5901b62ba800f00da2e742ad8d5480db002c093806d1ac202bc58f406d824e363c0938c170192049c04f8225069600dc0038e590bce38d425c8ca302ca073c62c815700da124c6b7406d928626440c2818712a2259c0368263026a3b2c4af4127801e03962ad8091174503260078ba0813f002c591400580de001404f8021021e3504057c5f71c6a1b7c14480ae813f001403780c91a760d34743809e8193003c69d809181fe26ca002c06f0016003c216800501222b3c2ad8aec812310b4002806f0016024401080c91665001612082b500090326010842d0016053c595409180de0e8c216800b012203940938b36812301bc1d1842d0016003c0728127019209ec0488d8f0ab62ba2048c00f00160e8c6c180290ab63ac456f8ad115ce2b4c1188ae480df02446068091028e04e2002c005074a09047a78fd1027a0dac269806f0fb5053e1d18f5f0bee0bcc4e586df051238d411d8021000a0e940798ec1027a0cf416585770a12028209cc091184d049e00283a51e9e156c2134091824e02446b64127824e02440108d88824f02446db40e581ca11fc14c85b5080604e42bd40918122053c6ac8e3501460a240a88f33024d054669c80a304f6108c7588d790476318c7ff87bb1b0e35ec7de8d84829f360c048c5f7069e00a404880211c2608ec2cf8d2f1e32008411d8423097200a47588d631aca32746b58d6918b6190c24981570462266c13d864f04c63982048c4c91b46010c6b38d4f03fe0d9c5dd80911679032e2ad80ca829b1d2c3aa8504828b02e467141438ab63382090c55b024105060098d408277156c04f40ff8ab60182067c47309fe403c07f80ce8263000c15d408b8116045204ac0951f99018e2f58062825b1e541cb8344817b3d3405e900e824b1a742bf40598ab6016208ac34f0b19042e26e83c4812307dc04840fd807603f205cc0b109fe02e47a640fd815a0cb2073c013001e2e32066c1bb1e4a1502064c0e70361029e009800f16b5027e009800f1731011e0238269061a360a048cdcf1dc90136007800b15b9011e02389851af1011e07e804d0aea045411d84b90216029c6b5821b0aea08ec4c28c59204218d476f80850926024470980470c9e166c76e820506b626b46b286431ab9011e042821b20423b7c048823b130a06cc7588359019a0324775809b013e011c1ad818b0e023c9458f40a7822a3b7c05380fc822b013409240af8bce03ca026c0fd021604540268575130a04b46c34091905a024411f8245048e20ac3fa883303ee02ba048c0910406093441581e7105d04b676f81b3204209ec11d89850436123c0968ee70cf218b43dc87b10ee2376416f8ba91b0a318c76e87a11a7104b676f80a7a04208ec2ba8e350bce029a026cedf0366408413d823b130a086c2ba8e3506b2084c0e582471dce174433c83fb025a013409d8131092231ea09dc18d04b238c463d809b1d8904c637d8dc91b4e3c2c5a0412d891e18b479d87b8824f179c043404d8aea004c007800b05c62c6c5cb804d06c904964c28d5a822b26146c1410f8026002c58a410b930a338a081c0030f3d03f64c28d88809b0134003858b019a1b7c16483f481db0e5c0dd841a81cb0a64073847e81ab0c0c1a18b68807b00f404940c99b960162063c5c9204a078205ec48908c63a0a05bc27b0c3d02ce15084310d9102a639b88df012b0fec1ed86e4806f0a642ba8109006e3a3c19582a48127002400e407f80fe338a047c35306961bdc7098cea80ff00d465e40778bda018e1a7893680bb172409681e0806b00946824023872e06e4004802306f100761cb8e00800b0e940008f4f0706153c09e857d09a615dc0634001879a15a400280011dba018c2fc8e1505fe0354702804d00ba0fda000c001000a17e42b3803501660004002808f00ee24b46c6400180fe007400288f5000202cc7268e390709000603b80930002364a049c08f00ee001404989a11b190076002834d1d360072000c00119d1007603b801d0126364c03b8001016e3422049c005017a346a03fc005069a372c08a809280ef00141a680771b96024c002834d00ee372c08a4077820602540ce8077000a01fc20f8649070e0eac1e3844d08961284064812701520b3c34285cc815309dc28780a8819303940a8407f80ee02cc03b800501ca02541a680c903c23fe403f8471040202241c084451c9a39cc28680fd01d903260028489092e128404480c91c9a11141c240c980ee001447a80e5012a03246c780fd8002339c5868c41050a08a467c40c980b2067406480fd198e30f428e8ccc812b0254081c077000a17e42b38035016717e423b8f490a4e08da04ac0b3012a32fc04a80051342040a04ac0b3012a32ec04a80b3000a268467240b3800a02cc05ec0210bb636da059cd8900ee34e40ae85f9000a) (ReplayFast.packedGroup 6 0x546168005005e00540268c14805f309c00ac0050c3200142fc8015011603446c44015800a00ec00a864718c6191c0268c7c802b001401d8033005e018c651801500ce12546c940678282019a00ac015092a361a00ac01500cf02dc4984063809a018c24a8dba80c701340218cb51aa6004c034402f800a018c651802f0bf201b2017c02f0bf2055c7588f191b0e36140338d7a80c70014019803b0bf202e403181150b2232d46dc8dbb1b52055c24a8067816e046201dc0050c8e001403380d100763202033c0050c32019c002803b0c8e3192033c00520a600ec03386471901019e02185f900023d34224900f0176118c26680670976029c07783db0e86314a01dc0050c3200ec6c140698bf224c413d8a9f0416082412c82d71ba20c440d981aa807700146db80dd000213fc7a68449201e02ec01d4033800a00cc000806900ee108c6b0829b0416108c09589b10bf2022c08a82d70cde08645bc863b077e17f203bc0011abe01346ba406d8c021212034c005006601a40008d6c80d3188c02680011ab10136323800109fe3d34224900f017200ee0638129099a15b42b88308806700ec019800501a2414c02680011ab617e40008f4d18ba019e14c86ae809b00046ad861901ba004c00084ff03d63d3480780c70072118c1f380ee807700ec0024033800a00cc01dc0011ae100ce0198575000234cc05d8d5e806700043118d5b000202ec6984005807635e4002803b182900162ba803b006601340028d9300ce08ec634406780263ffc3aa87731b1a209c3d08d7f1b223ccc1ac404d806600ec02685751b25013602684231b0d01366c384391ab500ce01d8d890086019c019848f000a00ec009823b004e01a463381a1009901a611d80051c6a00ec0098359067a0d04079869915f5009e021848f02e23ffc01387bb0d161a3c3144027891e1364762869f0e9e009c27284e307fa1b5c1c6839102ae041a033c03b1b0500ce01d8d89006600ec11d8c62809b02bc57d40338bee001400980331cf60b5413d804300cd00ce019823b0c46001401d80690972124c71a8ca302ca055c412804c80d3124c00980a304f624c465182d51c620964021801308a6374427081b3014208540d6406789261a7c37786a4806700cc01d8d8e806700ec002803304763192019c0430026038c22984e100660b547188ea31e6a09643e98bc2807700ec60d803b00ce01a403685751b4101b62118d9c80d3001401d80691b3e08ec636834f01f61254014801304f624c4652406980ce00ec0108d6280cf366401dc06d185a00ec036800500ce15d46dd40678086004c2478067002601a42478043000610ac0288cb480d3123c0348043002642443958e010eaa1dcc1c78391013e04542f68175168e0aac6d7406980263ffc3b987a100d201dc2f985ed1b8501de03b811480d3004c7ff87730f421d54248804300de3e1c7b8842b022a0d5402585ed179607dc034403b80da00ec0108d6c80db00ec002834f0052108c709823b00da03040648bdf179e004c84787550ee6027a064c013185601be248806f0e2e038c01c830081830d3c709807700263ffc3aa8773013e08ec2118c7a813f123c1f1879a80ef004c7ff80738eaa1dcc41387a10e2d009e248872b08a638046eb846708ca0e2c1ff802680db0084606823b0042316c0108029069e01b4026c04d193901b601084231ad50136009849300d900ee0268005007630cc2ba801300e637047ff8773091e3a5404f8c8080e7004c7ff87730eaa0d3c24888270f4201cc03b8dab12ae36f203bc0430206014465b407392620f5c6df404d8aea00ec002804d184d01be1c7834700721d3a026c0131ffe36d43b98755091e0f8c74a8368807715d4613803b01f235c201dc005007608ec63b403b8052004c6da8033892600cc13d8931195d00ce71985ad1cc10056057810e800b001400a8d38800b005400280331806013401d8d4908463512026c55b01e100ee6a38d49069e00a4648823b18a212540364033802a00140198121007630246058423180d00ee6058a11142a00a45f181bf04762f4c2298ec50e9e0a3c18340338aea0054019800f012204ea019c015000a00cc6a980430bce08ec0998e35069e384c01480031cee375c21584e107f60f4407d80af00e60a2470c808704e23ccc2cd40339a9e00560028015007600cc6c180af1b1100ee00a800f0ab602445e04033801600cc59380330ab60132019c57500162cac005800f168204145704015802a00cc6cc80af1b3d00ce00280150076367c1a58e1308463ac411d8f2100de2bbc60f8bd7183a00cc60c406f80de00a46bc406f966a36546ce87cd194a0cd4096403b802a3662019c49501810056002803b002a15d40198c1500663624019834b1c2603ec11d8fd11c6a09ec14480f3067a0b2c01580a104b201bc76087d300c101be270803919460f2434f86d70f2e31a2019c0a50ab6160c01984b5185a0d2c70980fb1fa20a2401c80f309d200aa019c0290ab6010c0578cb5178203247da8c7d0e020a6428c81ae802b00ec0028d83184e00542f9829b01ea06c40d7822303660c4412882590086374200acdb70ab6010c014834b1b6a32bc5dd848f1cee42446eb8e0109ca138c098872b0f760ff40fb82b50b2a09bc262806f1b9a31fc00a8032807715d4002803b1b12)))) (q (q (ReplayFast.packedGroup 6 0x179c16880531a7200046ac8a9f04f606044448813005e2cac0bf82610516361c0c48c62805f00340178f4a80a7008c15482d104da2a7c0af80d10bce059c2fa80010302018c296815305ba02ac72a808708c635646c18d3900c20044409838f00ba0fb406f865d07f617842e6403b802200ea011c023011e008c6b18f990c5e17dc13682531c620b442c9805300460b0c6cc898500ae179c6ca838f194a011413d819d1836083c1418def0e1a1c241fd808b0e42030c59a81f300ca15740bf405780c6350a029cd790047008c02b819d0bee09b42f38f990c5e094c71882d10b2609ec02988f5130a1adc6c185e5070e0194040405380a600846138caf05061c3439e808880a700640c088131b0a014c234899c80d3055c22d405384da2cac725805302fe09cc3ac81d505cd008e02b826d1c62008c64e85f704da094c13d8d59130a3034141870d0e7a0392011c62f0b2609b471880570032008c6548cb1071e1e244bf8c3b091e33dc65940238c5e01a44c285f70c5e09b47188f9904a609ec2c982d10032179c0c0802300e60e3c03d84910f120b04489407b84f606745ed8c7718f2083c2348def02b60fec0618c7a80e7245c18f8c20804701a400c826d19ee156c2c9827b00e601140c0819d00c20194008807f0e7a060c34f80030eaa1c3424786bd0046244a039c7171b4e308423480e9050501a60c08889102611a41c7879102b6318c67b8d8680af015c0318d4f004234e202bc06900ae018c0ce862f0b0e34e4014826d0bce3e6412982d100e6156c032407380c634bc69c855b0302018c03d406580ca14b202bc06300ae02442c98d4f03f634e202bc063033a02746a7826d0bce015c14b808703a606540fe8072813b018c04e8d3900963f444dc409d8302018c6978d3900f626e2048c26d0139023e1728d78811706e41cc8048800711a41c7873f07da1d2c1fd89bd000502262ad8bba80ff00fc008800280f701843698c05017e2c6203bc0110ed101ce10e82430dd101a64c28d3900c701a4037806280d301a4031406f804a03aa035c1b300b101a62fb806880c73624031847b1ff217242a385f900d600a42ad84b300e602ac037831280e7018c0149053000201ac23d8ff90b92151c2fc84b300f602ac70a831302de0f3c039836d00ee0204088844b20be082c0a585cd1b6d01ee19d84b302a60ae406d4077805201ac23d85f109560dfc70282370afa38542ad84b3024604ba039c3b307ca0db2037c16f00f501b66128db1195a14fc63a406380c601b46c48d05130a30b46d481bd0ab62f02036cd8901f234146cf859100da26144dd8c2d178235b43598043001e049a036c07d1685019e1618259049d00ce01981611ca60ec40b640639b1226140ce8d8900ce018c13690430b32066c0468339049e09ec5a18c2d17820a0c21b82da80d309b403440678b3209e41368067208501a62dc825480472d146b980231791019e2ad81d304da066c05a8339040e034c127833100cb042407040638b3209b40cd9043021a08fc15882bd06660cec103824f0bc60b5a02cc00901f901360628004808f011c002404182ce0b8201dc79d029900de001874b0e7d00ce1f283e902da0dc4044402f9bea0532013c0030299005603f8005802a00142ba802e800b001467f8015000a05146824015800a009c2ba801517e633fc5fe804d17e100560028027006e00540198cd50042338201bc0330aea00140008cd90002334c0268cde806715d401380050066331467f8cc3009a3342019c0050aea009c0198037188608ec67a403799fe191c620804d189500ce0028575006633fc01b803b0022026402080af19d501062fc80ff022900ee67f803b009a338a01dc0430bf233fc64690910d3e1d5436b8d0d1da61ce41fd827b04ae08240a585d505ad00de2fc80d1011633aa019c0050aea009c6798495008600cc643803702860c5201bce0112620e441c7827b160e17646764033800a009c0148ce0804f15d4002802717f62fb401b8bd1007617dc0198bf1024201bc08a4033800a00ca01dc005004e2ff201bc00504762ff2019c06517e1009e2288015000a009c667803306ea00dc645803b189212e472081571a1a38d40b288251c2633a4020909100e501060088090807708ec6864037800a009c0148ce8806733740108ce8804f1144013800519c5009e0178005006600dc013803b000a010c2478cd10ab6312c5c482990306176467e403b80b2010c2478cd10d322c3a013c037006600bc00280cb004e334201bc033002a00840028cde80670054010802f000a00a411d8ee9006600dc61c8041015e30f4776869915f100de0028015005e02bc019834f1c26332404c806e8067008411d8ee9005233046428c3f008602bc04c80e312620f5c66d402f805e00145fb402f800a33bc01780051a0500be002802f0052023a017c34b005e1644709800519d60d2c01785911c2602940198005011a035466f8117026100be0198005005e00ec03180371895018e0028015005e00ec6258299023e06bc0d881e5057a03da01dc23b188900be01780051a0900be01980dd09720d2c00a8e131d6202bc002808f000a03742cf85f70d960d4c00286df0ab609ec144864f1912055c498899b005e190c3ea4033802a0014010808e805f2c240048b7e802b33fc002c0050c32) (q (ReplayFast.packedGroup 5 0x2614616820f00861aa43868723050609ec00f8bc103ee1f4c03381f2800f003c00d8985000a001c497855b03a1001e5a1801b001e0104002800700420044590804b166a02c42fa87a3089216642c98b0115c22c6401d8b388097006c003802100222c840078041000a012c0198021069e00142cc8e2908a201b40248137009a268c59f8af315c22d0459c8043091e190c782813107ca05bc710816d044e394444783891ed6042c02d841b1c4603644d681b3026a06b2025c01b000e00840088b21069e003c0208005134600140258b3f16321d2c04c873f043e2ce2025caf3163202647ff4011801e01040028011000f003c020801b167a00140e3834f0dea26d4003804b1c6a0b4c02981d1033209347454041930a006a015ce350105006e0078d831b1202bc59540119f020864041400f9a2e003c1a78e85191d003e691801b001e01140108b131a5234540158259008231342fb825304f612444c28bff12623874008804b171501060108d150226156c5c580110f3a1dcc08480d301b2118c7ce84ad12d613841668d26805734a41a7802b197a268c692805d189a1e241c781d71a3d00ae3e9855b1715003e6888d291366166465e8041162626145ff85f702260964129802b04f6387402580610a5a003c080810900d23132020c7d301fd006e691801b1a3a344405c8d288037348c0388d1d1a4634a4058844900c23d3480784cd0912118c27f80211626126c00d87171a3e17ec206804080e3008468a406d8d0210a2019c599026e0724148901d05e2105c019403d9626349c68f8b8b091e00f2011c5990045019607c8d6c80af01140218be880a717dc3358e328093416c1528e50804716942fa80cf1e99000e0118003003f156c6c4400380c6008c6a98003055209b454f830f04f6008c00f82d705da06540d981a50e1a01dc5e04037812a1e6200fc02900ad0066080801e8007014c03880570046035c02b898500ae008c00181d700ba35b400c8023006e31f43c58da8806f320c61a8daf0922010c2ad81831795000e02b834f004601cc014855b000e00e4001806518be304c5928c9f17461a7c1078157015a1b1a001c0190046018c08e80031b720124234803700d9000e00c8023029236e40018da880e7008c6b68cf70032008c6dc8b43080a36ea024c023003236e483281b3168609b40118391080a012403a8c3680bb09b402e855b02121adc0cd40718046367a032c011001a2b6202ec34f000e0144038405780463622029c0630046354a017c4630d25008e0ce8023005e13fc224900f1d5e059c0af826d081a1adc3998a9f0eb201e2017c0230bea018c0af826d0552) (ReplayFast.packedGroup 4 0x4e00880070012006c000400f800200446db800f1a4600640128da3003a004c6a7401d8046176c0024019802236dc0078d23000e00041a78d99008e00646a781370b322eec7148009007e04c46da4019802236dc0078d23000e00040068391015232bc0228e010d361d3c244848f0d7631dc0598db4800300441a7800700ca003c00c8d671a460004047830d008e309c4d1801d008636cc00f8d4e8033004401080271ac601940078d15069e261400289a31ad2001c60680291a5e04dc2cc8b9f022a38a40268009015a0b6c0198d6b0d7a3594036864300923884327888f0926006462d4029802200840138d6300ca003c68a834f130a00144d18d69181a010c003800d024a0e6410f8d64804f00440108065001e34544c28c0d008600140038025004613fc2fa8d651a5e00bc22f40258bb6087c002401d984e00040088007008e08bc0bc855b03660e2402c8bba803300a412d80190059006e1c880bc802717d4003800d027e00e40134011802236246c1801b182a09a46ac80130846361c0038ce3001608ec02380d10bea026c6318495012e007469c8f211af5004e00980118022345a00fc00d1149004e0098d828037360c0428005002700ac6c440119b12000c075400f80060092003c007000601bc00380031a0a36240318d530026))) (q (q (ReplayFast.packedGroup 3 0x1c6948b8b0e1e1c4c7e4808d00ae0fec4e38d1e801700140088003002500260028011000e002c00680090006004c68840038022000c01a4013997a04dc5c540058022003c4c28005005600440078985000a004c6cf80191aa6156c5e08001000e0e440068c2d008604947c780591b720fec0d98597032d00660088985185a00140008007026e166410f8bc1022a36a412d839700d5004e0088985000a004c2cc85f90229004e0088985000e00040098d53185a00341c88037008632d43238c7d211e1d543a58e0102360d8c244805f1b75004e00889850002001c01280b10f46112402b8061201e122400980931a95) (ReplayFast.packedGroup 2 0x13c244848f07f6349c06182ac8017004400280631a52002c01f80550012001c0008017006234740068c8f1c2a013c0098d27007a16440984013807e17bc4dc8f190b32347c0668014801b00140318d29001e3ac468e8011001600fc004800100a213440818d268017001c005807d0012001400780010022)) (q (ReplayFast.packedGroup 1 0x1f40014001801600240028007000200446948d110722003405e8d1c801b001400080071a5200440058d110152323c02283910012003c0fc8e011f1e) (ReplayFast.packedGroup 0 0x70002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23753 : (runProg 6 (evenMask 217) (s23753,get4 s23753 0) p23753).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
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
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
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
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [15] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 10] [15] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 60] [15] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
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
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h53 h57 h66 h67 h73 h74 h85 h89 h115 h118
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
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u25 := (R u89 Z1254 89)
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
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s23753 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4068,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1142 u85 85),Z6094,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R (R Z2001 u37 37) u55 55),Z7128,(R (R Z2001 u37 37) u55 55),(R (R Z2001 u37 37) u55 55)⟩,Z2965⟩,⟨⟨(R Z298 u66 66),Z4807,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1370,(R Z6566 u61 61),Z1370,Z1370⟩,⟨(R u74 Z2178 74),(R (R Z7394 u55 55) u61 61),(R u74 Z2178 74),(R u74 Z2178 74)⟩,Z3251⟩,⟨⟨Z565,Z5098,Z565,Z565⟩,⟨(R u32 Z1575 32),(R (R Z6788 u54 54) u118 118),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2339,(R (R Z7558 u54 54) u118 118),Z2339,Z2339⟩,Z3495⟩,⟨⟨Z883,Z5264,Z883,Z883⟩,⟨(R Z1812 u115 115),(R (R Z6954 u54 54) u118 118),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2483 112),(R (R Z7807 u37 37) u61 61),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3758⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4220,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨(R Z1197 u85 85),Z6146,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2024,(R (R Z7158 u54 54) u118 118),Z2024,Z2024⟩,Z2998⟩,⟨⟨Z341,Z4913,Z341,Z341⟩,⟨Z1406,(R Z6607 u37 37),Z1406,Z1406⟩,⟨Z2226,(R Z7462 u37 37),Z2226,Z2226⟩,Z3320⟩,⟨⟨Z634,Z5142,Z634,Z634⟩,⟨(R u96 Z1608 96),(R (R Z6851 u54 54) u118 118),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2375 112),(R Z7619 u55 55),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3521⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5305,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1846,(R Z7005 u55 55),Z1846,Z1846⟩,⟨Z2646,(R Z7832 u61 61),Z2646,Z2646⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4740,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1241 96),Z6314,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2064 112),(R Z7312 u37 37),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3052⟩,⟨⟨Z392,Z4973,Z392,Z392⟩,⟨(R u96 Z1458 96),(R (R (R Z6674 u54 54) u55 55) u118 118),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2247 48),Z7522,(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3372⟩,⟨⟨Z679,Z5198,Z679,Z679⟩,⟨(R u96 Z1652 96),(R (R Z6876 u54 54) u118 118),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2409 48),(R (R Z7747 u37 37) u61 61),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3620⟩,⟨⟨Z1015,Z5743,Z1015,Z1015⟩,⟨Z1867,(R (R (R Z7030 u54 54) u61 61) u118 118),Z1867,Z1867⟩,⟨(R Z2678 u115 115),(R (R Z7851 u55 55) u61 61),(R Z2678 u115 115),(R Z2678 u115 115)⟩,Z3861⟩⟩,⟨⟨⟨Z263,Z4769,Z263,Z263⟩,⟨(R u89 Z1335 89),(R (R Z6381 u54 54) u118 118),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R Z2135 u73 73),(R Z7371 u37 37),(R Z2135 u73 73),(R Z2135 u73 73)⟩,(R Z3153 u117 117)⟩,⟨⟨Z519,Z5067,Z519,Z519⟩,⟨(R u32 Z1531 32),(R (R Z6726 u54 54) u118 118),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2295,(R Z7539 u37 37),Z2295,Z2295⟩,Z3433⟩,⟨⟨Z749,Z5230,Z749,Z749⟩,⟨(R (R Z1735 u33 33) u50 50),(R (R Z6927 u54 54) u118 118),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2461 48),(R (R Z7775 u37 37) u61 61),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3680⟩,⟨⟨Z1039,Z6042,Z1039,Z1039⟩,⟨(R (R Z1948 u37 37) u54 54),Z7068,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,Z2876,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4124,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1146 u85 85) u118 118),Z6113,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z2007,Z7135,Z2007,Z2007⟩,Z2979⟩,⟨⟨Z309,Z4854,Z309,Z309⟩,⟨(R u89 Z1388 89),Z6574,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2189,(R (R Z7406 u54 54) u118 118),Z2189,Z2189⟩,Z3262⟩,⟨⟨(R u74 Z593 74),Z5106,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u32 Z1580 32),Z6800,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2343,(R Z7562 u55 55),Z2343,Z2343⟩,Z3501⟩,⟨⟨Z900,Z5272,Z900,Z900⟩,⟨Z1818,(R Z6958 u61 61),Z1818,Z1818⟩,⟨(R u113 Z2509 113),(R (R (R (R Z7811 u37 37) u54 54) u61 61) u118 118),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3762⟩⟩,⟨⟨⟨Z185,Z4276,Z185,Z185⟩,⟨(R u32 Z1210 32),Z6162,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2028,(R (R Z7164 u54 54) u118 118),Z2028,Z2028⟩,(R (R Z3020 u51 51) u57 57)⟩,⟨⟨(R Z351 u67 67),Z4922,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1430 32),(R (R Z6613 u37 37) u55 55),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2230,(R (R Z7474 u54 54) u118 118),Z2230,Z2230⟩,Z3326⟩,⟨⟨Z646,Z5146,Z646,Z646⟩,⟨(R u32 Z1634 32),(R Z6857 u37 37),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2385 112),(R (R (R Z7626 u54 54) u61 61) u118 118),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3542⟩,⟨⟨Z967,Z5422,Z967,Z967⟩,⟨Z1851,(R (R (R Z7011 u37 37) u54 54) u118 118),Z1851,Z1851⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R (R Z7836 u54 54) u61 61) u118 118),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4751,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1247 96),(R (R Z6330 u54 54) u118 118),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2071 112),Z7318,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3078⟩,⟨⟨Z403,Z5001,Z403,Z403⟩,⟨(R u89 Z1498 89),(R (R (R Z6686 u54 54) u61 61) u118 118),(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u48 Z2260 48),(R (R Z7526 u54 54) u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3385⟩,⟨⟨(R u74 Z703 74),Z5211,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u96 Z1658 96),Z6886,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2429 112),(R Z7753 u61 61),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3639⟩,⟨⟨Z1019,Z5883,Z1019,Z1019⟩,⟨Z1899,Z7034,Z1899,Z1899⟩,Z2823,Z3866⟩⟩,⟨⟨⟨Z272,Z4774,Z272,Z272⟩,⟨(R u89 (R u74 Z1339 74) 89),Z6413,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨Z2144,(R Z7375 u37 37),Z2144,Z2144⟩,Z3158⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5071,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1535 32),(R Z6730 u61 61),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R (R Z2319 u37 37) u61 61),(R Z7544 u37 37),(R (R Z2319 u37 37) u61 61),(R (R Z2319 u37 37) u61 61)⟩,Z3439⟩,⟨⟨Z773,Z5242,Z773,Z773⟩,⟨Z1755,Z6932,Z1755,Z1755⟩,⟨(R u48 Z2469 48),(R (R Z7788 u54 54) u118 118),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3688⟩,⟨⟨(R u53 (R u21 Z1046 21) 53),Z6061,(R u53 (R u21 Z1046 21) 53),(R u53 (R u21 Z1046 21) 53)⟩,⟨Z1955,(R (R Z7077 u54 54) u118 118),Z1955,Z1955⟩,(R u113 Z2924 113),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4168,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1173 u55 55),Z6129,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2014,Z7143,Z2014,Z2014⟩,Z2987⟩,⟨⟨(R Z326 u3 3),Z4904,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1395,(R (R Z6584 u54 54) u118 118),Z1395,Z1395⟩,⟨Z2204,Z7446,Z2204,Z2204⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z616,Z5111,Z616,Z616⟩,⟨(R u96 Z1600 96),Z6808,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2350 48),(R (R Z7592 u54 54) u118 118),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3508⟩,⟨⟨Z920,Z5286,Z920,Z920⟩,⟨Z1822,Z6994,Z1822,Z1822⟩,⟨(R u113 Z2551 113),(R Z7815 u37 37),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3794⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4536,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1218 32),Z6257,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2039 48),(R Z7168 u55 55),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3032⟩,⟨⟨Z378,Z4927,Z378,Z378⟩,⟨(R u96 Z1444 96),(R (R Z6626 u37 37) u61 61),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2235,(R (R Z7480 u54 54) u118 118),Z2235,Z2235⟩,Z3334⟩,⟨⟨Z658,Z5183,Z658,Z658⟩,⟨(R u96 Z1643 96),(R Z6861 u37 37),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2389 112),(R Z7737 u55 55),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3595⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5603,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1856,(R (R Z7015 u37 37) u61 61),Z1856,Z1856⟩,⟨Z2668,(R Z7842 u61 61),Z2668,Z2668⟩,Z3850⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4758,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u89 (R Z1302 u81 81) 89),Z6365,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2083,Z7355,Z2083,Z2083⟩,Z3101⟩,⟨⟨(R u74 Z504 74),Z5058,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u89 Z1505 89),Z6715,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u112 Z2274 112),(R Z7530 u61 61),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3395⟩,⟨⟨(R u74 Z715 74),Z5216,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6895,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2433 112),(R (R Z7760 u54 54) u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3647⟩,⟨⟨Z1025,Z5970,Z1025,Z1025⟩,⟨(R Z1918 u117 117),Z7054,(R Z1918 u117 117),(R Z1918 u117 117)⟩,(R (R Z2836 u115 115) u117 117),Z3876⟩⟩,⟨⟨⟨Z281,Z4779,Z281,Z281⟩,⟨(R u89 (R u74 Z1343 74) 89),(R Z6434 u55 55),(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R u74 Z2166 74),(R (R Z7383 u54 54) u118 118),(R u74 Z2166 74),(R u74 Z2166 74)⟩,Z3190⟩,⟨⟨Z544,Z5080,Z544,Z544⟩,⟨(R u96 Z1549 96),Z6742,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2329,(R Z7548 u55 55),Z2329,Z2329⟩,Z3447⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5255,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1762 u66 66),Z6940,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u112 Z2474 112),(R (R Z7793 u55 55) u61 61),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3704⟩,⟨⟨(R u53 (R u21 Z1058 21) 53),(R Z6070 u37 37),(R u53 (R u21 Z1058 21) 53),(R u53 (R u21 Z1058 21) 53)⟩,⟨Z1968,(R Z7087 u37 37),Z1968,Z1968⟩,(R u113 Z2933 113),Z4000⟩⟩⟩,⟨⟨⟨⟨Z152,Z4196,Z152,Z152⟩,⟨Z1192,Z6134,Z1192,Z1192⟩,⟨Z2019,Z7152,Z2019,Z2019⟩,Z2991⟩,⟨⟨Z334,Z4908,Z334,Z334⟩,⟨(R u89 Z1400 89),(R Z6597 u61 61),(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2218,Z7454,Z2218,Z2218⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z626,Z5133,Z626,Z626⟩,⟨(R u96 Z1604 96),(R (R Z6843 u54 54) u118 118),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2360 48),(R (R Z7608 u37 37) u55 55),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3514⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5299,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1834,(R Z7000 u61 61),Z1834,Z1834⟩,⟨(R u113 Z2558 113),(R (R (R Z7823 u54 54) u55 55) u118 118),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3823⟩⟩,⟨⟨⟨Z194,Z4735,Z194,Z194⟩,⟨(R u96 Z1232 96),(R Z6290 u61 61),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2048 48),Z7293,(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z3046 u115 115)⟩,⟨⟨Z385,Z4936,Z385,Z385⟩,⟨(R u96 Z1451 96),Z6646,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2239,Z7491,Z2239,Z2239⟩,Z3341⟩,⟨⟨(R Z667 u73 73),Z5193,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1647 96),(R (R Z6869 u54 54) u118 118),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2404 48),(R (R (R Z7743 u37 37) u54 54) u118 118),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3616⟩,⟨⟨Z999,Z5712,Z999,Z999⟩,⟨Z1860,(R Z7026 u61 61),Z1860,Z1860⟩,⟨Z2672,(R (R (R Z7847 u54 54) u61 61) u118 118),Z2672,Z2672⟩,Z3856⟩⟩,⟨⟨⟨Z258,Z4763,Z258,Z258⟩,⟨Z1307,Z6373,Z1307,Z1307⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7362 u37 37),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,Z3143⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z5063,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1520 32),Z6722,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2281 112),(R Z7535 u55 55),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3425⟩,⟨⟨Z736,Z5225,Z736,Z736⟩,⟨Z1727,Z6918,Z1727,Z1727⟩,⟨(R u112 Z2437 112),(R (R (R Z7771 u37 37) u54 54) u118 118),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3656⟩,⟨⟨Z1034,(R Z6026 u61 61),Z1034,Z1034⟩,⟨(R Z1923 u117 117),Z7062,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R (R Z2864 u54 54) u55 55),Z3880⟩⟩,⟨⟨⟨Z288,Z4800,Z288,Z288⟩,⟨(R u74 Z1353 74),Z6534,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2170,(R (R Z7389 u54 54) u118 118),Z2170,Z2170⟩,Z3211⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z5092,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u96 Z1559 96),Z6765,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2334,(R Z7553 u55 55),Z2334,Z2334⟩,Z3488⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5260,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6950,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2478 112),(R (R (R Z7798 u37 37) u54 54) u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3715⟩,⟨⟨(R u21 Z1103 21),(R (R Z6081 u54 54) u118 118),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R Z1976 u118 118),(R Z7091 u55 55),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u113 (R u89 Z2939 89) 113),Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),Z4072,(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33)⟩,⟨(R (R Z1143 u85 85) u118 118),Z6105,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R Z2002 u55 55),Z7130,(R Z2002 u55 55),(R Z2002 u55 55)⟩,(R (R Z2967 u50 50) u57 57)⟩,⟨⟨(R Z299 u66 66),Z4810,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1378,(R Z6569 u37 37),Z1378,Z1378⟩,⟨(R u74 Z2180 74),(R Z7396 u61 61),(R u74 Z2180 74),(R u74 Z2180 74)⟩,Z3252⟩,⟨⟨(R Z588 u10 10),Z5100,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1576 32),Z6796,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2340,(R (R Z7559 u54 54) u118 118),Z2340,Z2340⟩,Z3496⟩,⟨⟨Z894,Z5265,Z894,Z894⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6955 u55 55),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2485 112),(R (R (R (R Z7808 u37 37) u54 54) u55 55) u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3759⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4228,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R Z1198 u85 85),(R (R Z6149 u54 54) u118 118),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2025,(R Z7159 u55 55),Z2025,Z2025⟩,Z2999⟩,⟨⟨(R Z347 u67 67),Z4915,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1411,(R (R (R Z6609 u37 37) u54 54) u118 118),Z1411,Z1411⟩,⟨Z2227,(R (R (R Z7463 u37 37) u54 54) u118 118),Z2227,Z2227⟩,Z3321⟩,⟨⟨(R Z639 u9 9),Z5143,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1628 32),(R Z6852 u55 55),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2376 112),(R (R (R Z7623 u54 54) u55 55) u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3524⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5306,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1847,(R Z7008 u61 61),Z1847,Z1847⟩,⟨Z2647,(R (R (R Z7833 u54 54) u55 55) u118 118),Z2647,Z2647⟩,Z3830⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4742,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u96 Z1242 96),(R Z6317 u37 37),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2065 112),Z7313,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3054⟩,⟨⟨Z398,Z4996,Z398,Z398⟩,⟨Z1466,(R (R (R Z6676 u54 54) u55 55) u118 118),Z1466,Z1466⟩,⟨(R u48 Z2249 48),(R Z7523 u37 37),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3375⟩,⟨⟨Z680,Z5202,Z680,Z680⟩,⟨(R u96 Z1653 96),(R (R (R Z6877 u54 54) u61 61) u118 118),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2410 48),(R (R Z7749 u54 54) u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3632⟩,⟨⟨Z1016,Z5744,Z1016,Z1016⟩,⟨Z1868,(R Z7031 u55 55),Z1868,Z1868⟩,⟨(R Z2679 u115 115),(R Z7852 u61 61),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3862⟩⟩,⟨⟨⟨Z267,Z4770,Z267,Z267⟩,⟨(R u89 (R u74 Z1336 74) 89),(R Z6385 u55 55),(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨Z2136,(R (R (R Z7372 u37 37) u54 54) u118 118),Z2136,Z2136⟩,(R Z3155 u117 117)⟩,⟨⟨Z522,Z5068,Z522,Z522⟩,⟨(R u32 Z1532 32),(R Z6727 u55 55),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2302,(R (R (R Z7541 u37 37) u54 54) u118 118),Z2302,Z2302⟩,Z3434⟩,⟨⟨Z761,Z5236,Z761,Z761⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z6928 u55 55),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2464 48),(R (R Z7777 u54 54) u118 118),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3683⟩,⟨⟨Z1040,Z6046,Z1040,Z1040⟩,⟨(R Z1950 u54 54),Z7072,(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R Z2890 u118 118),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4148,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1147 u118 118),Z6114,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2009,(R Z7136 u61 61),Z2009,Z2009⟩,Z2984⟩,⟨⟨Z310,Z4868,Z310,Z310⟩,⟨(R u89 Z1389 89),Z6577,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2191,Z7409,Z2191,Z2191⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z599,Z5107,Z599,Z599⟩,⟨(R u32 Z1581 32),(R (R Z6801 u54 54) u118 118),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2344,(R (R Z7563 u55 55) u61 61),Z2344,Z2344⟩,Z3503⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5277,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1819,(R (R Z6966 u54 54) u118 118),Z1819,Z1819⟩,⟨(R u113 Z2518 113),(R (R Z7812 u37 37) u55 55),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3763⟩⟩,⟨⟨⟨Z186,Z4348,Z186,Z186⟩,⟨(R u32 Z1212 32),(R Z6165 u61 61),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2029,(R (R Z7165 u54 54) u118 118),Z2029,Z2029⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨(R Z352 u67 67),Z4923,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1431 32),(R (R Z6614 u37 37) u55 55),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2231,(R Z7475 u55 55),Z2231,Z2231⟩,Z3327⟩,⟨⟨Z647,Z5147,Z647,Z647⟩,⟨(R u32 Z1637 32),(R (R (R Z6858 u37 37) u54 54) u118 118),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2386 112),(R (R Z7629 u55 55) u61 61),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3566⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5459,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1852,(R (R Z7012 u37 37) u55 55),Z1852,Z1852⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7838 u55 55),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4752,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1250,(R Z6334 u55 55),Z1250,Z1250⟩,⟨(R u112 Z2073 112),(R Z7319 u61 61),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3080⟩,⟨⟨(R u74 Z497 74),Z5007,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u89 Z1499 89),(R (R (R Z6688 u54 54) u61 61) u118 118),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u48 Z2261 48),(R Z7527 u55 55),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3386⟩,⟨⟨(R u74 Z704 74),Z5212,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6887,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2430 112),(R (R Z7754 u54 54) u118 118),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3641⟩,⟨⟨Z1021,(R Z5951 u61 61),Z1021,Z1021⟩,⟨Z1901,(R Z7035 u61 61),Z1901,Z1901⟩,Z2833,Z3868⟩⟩,⟨⟨⟨Z275,Z4775,Z275,Z275⟩,⟨(R u89 Z1340 89),(R Z6417 u37 37),(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R Z2159 u10 10),(R (R Z7376 u37 37) u61 61),(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R (R Z3180 u54 54) u61 61)⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5072,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1546 96),Z6739,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2326,(R (R Z7545 u37 37) u61 61),Z2326,Z2326⟩,Z3443⟩,⟨⟨Z774,Z5247,Z774,Z774⟩,⟨Z1759,Z6936,Z1759,Z1759⟩,⟨(R u48 Z2471 48),(R (R Z7789 u54 54) u118 118),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3697⟩,⟨⟨(R u21 Z1050 21),Z6062,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z1957,(R Z7078 u55 55),Z1957,Z1957⟩,(R u113 Z2927 113),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4172,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1180,Z6130,Z1180,Z1180⟩,⟨Z2015,(R Z7144 u61 61),Z2015,Z2015⟩,Z2988⟩,⟨⟨Z328,Z4905,Z328,Z328⟩,⟨(R u89 Z1397 89),(R Z6585 u55 55),(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2205,(R Z7449 u55 55),Z2205,Z2205⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z618,Z5116,Z618,Z618⟩,⟨(R u96 Z1601 96),(R (R Z6813 u54 54) u118 118),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2351 48),(R Z7593 u55 55),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3509⟩,⟨⟨Z924,Z5287,Z924,Z924⟩,⟨Z1824,(R (R Z6996 u54 54) u118 118),Z1824,Z1824⟩,⟨(R u113 Z2552 113),(R (R Z7817 u37 37) u61 61),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3797⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4680,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1219 32),(R Z6261 u37 37),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2041 48),(R (R Z7169 u55 55) u61 61),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3035⟩,⟨⟨Z379,Z4931,Z379,Z379⟩,⟨(R u96 Z1445 96),Z6630,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2236,(R (R Z7481 u54 54) u118 118),Z2236,Z2236⟩,Z3335⟩,⟨⟨Z659,Z5184,Z659,Z659⟩,⟨(R u96 Z1644 96),(R (R Z6862 u37 37) u61 61),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2390 112),Z7739,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3613⟩,⟨⟨Z989,Z5658,Z989,Z989⟩,⟨Z1857,(R (R Z7017 u54 54) u118 118),Z1857,Z1857⟩,⟨Z2669,(R (R (R Z7843 u54 54) u55 55) u118 118),Z2669,Z2669⟩,Z3852⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4760,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z6366,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨Z2084,(R Z7358 u55 55),Z2084,Z2084⟩,Z3103⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z5059,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1508,Z6716,Z1508,Z1508⟩,⟨(R u112 Z2275 112),(R Z7531 u37 37),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3397⟩,⟨⟨Z721,Z5217,Z721,Z721⟩,⟨Z1712,(R (R Z6896 u54 54) u118 118),Z1712,Z1712⟩,⟨(R u112 Z2434 112),(R (R (R Z7762 u54 54) u61 61) u118 118),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3649⟩,⟨⟨Z1027,Z5974,Z1027,Z1027⟩,⟨Z1919,Z7058,Z1919,Z1919⟩,(R Z2837 u117 117),Z3877⟩⟩,⟨⟨⟨Z282,Z4780,Z282,Z282⟩,⟨(R u74 Z1347 74),Z6442,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2167,(R Z7384 u55 55),Z2167,Z2167⟩,(R Z3206 u118 118)⟩,⟨⟨Z548,Z5082,Z548,Z548⟩,⟨(R u96 Z1556 96),(R (R Z6743 u54 54) u118 118),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2331,Z7550,Z2331,Z2331⟩,Z3452⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5257,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1763 u66 66),(R (R Z6941 u54 54) u118 118),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u112 Z2475 112),Z7794,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3706⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z6074,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R Z1971 u118 118),Z7088,(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u113 (R u89 Z2934 89) 113),Z4024⟩⟩⟩,⟨⟨⟨⟨Z158,Z4204,Z158,Z158⟩,⟨Z1193,(R Z6137 u37 37),Z1193,Z1193⟩,⟨Z2020,(R (R Z7153 u54 54) u118 118),Z2020,Z2020⟩,Z2995⟩,⟨⟨Z335,Z4910,Z335,Z335⟩,⟨(R u89 Z1401 89),(R Z6602 u37 37),(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2219,Z7455,Z2219,Z2219⟩,Z3317⟩,⟨⟨Z627,Z5138,Z627,Z627⟩,⟨(R u96 Z1605 96),Z6846,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2361 48),(R Z7610 u37 37),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3515⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5300,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1843,(R Z7001 u37 37),Z1843,Z1843⟩,⟨(R Z2574 u118 118),(R (R Z7824 u54 54) u118 118),(R Z2574 u118 118),(R Z2574 u118 118)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4736,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1235 96),Z6293,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2050 48),(R (R Z7302 u54 54) u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z3047 u115 115)⟩,⟨⟨Z386,Z4940,Z386,Z386⟩,⟨(R u96 Z1452 96),(R Z6650 u61 61),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2240,(R Z7493 u37 37),Z2240,Z2240⟩,Z3351⟩,⟨⟨(R Z669 u73 73),Z5195,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1648 96),(R Z6870 u55 55),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2405 48),(R (R Z7744 u37 37) u55 55),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3617⟩,⟨⟨Z1005,Z5720,Z1005,Z1005⟩,⟨Z1863,(R (R (R Z7027 u54 54) u55 55) u118 118),Z1863,Z1863⟩,⟨Z2673,(R (R (R Z7848 u54 54) u61 61) u118 118),Z2673,Z2673⟩,Z3857⟩⟩,⟨⟨⟨Z259,Z4764,Z259,Z259⟩,⟨(R (R Z1328 u10 10) u25 25),Z6374,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨(R Z2131 u73 73),(R (R Z7365 u54 54) u118 118),(R Z2131 u73 73),(R Z2131 u73 73)⟩,Z3144⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z5064,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1521 32),(R Z6723 u37 37),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2285 112),Z7536,(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3427⟩,⟨⟨Z737,Z5226,Z737,Z737⟩,⟨Z1730,Z6922,Z1730,Z1730⟩,⟨(R u48 Z2457 48),(R (R Z7772 u37 37) u55 55),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3658⟩,⟨⟨Z1036,Z6029,Z1036,Z1036⟩,⟨Z1924,(R (R Z7063 u54 54) u118 118),Z1924,Z1924⟩,(R Z2865 u55 55),Z3881⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4801,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1360,(R Z6537 u37 37),Z1360,Z1360⟩,⟨(R u74 Z2171 74),(R (R Z7390 u54 54) u118 118),(R u74 Z2171 74),(R u74 Z2171 74)⟩,(R (R Z3235 u55 55) u61 61)⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z5094,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u96 Z1561 96),(R Z6771 u37 37),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2335,Z7555,Z2335,Z2335⟩,Z3489⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5261,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6951 u37 37),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2480 112),(R (R (R Z7803 u37 37) u54 54) u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3735⟩,⟨⟨(R Z1121 u54 54),(R (R Z6082 u54 54) u118 118),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1977,Z7093,Z1977,Z1977⟩,Z2946,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4080,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1144 u85 85) u118 118),Z6109,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z2004,(R (R Z7132 u54 54) u118 118),Z2004,Z2004⟩,(R (R Z2970 u50 50) u57 57)⟩,⟨⟨Z300,Z4811,Z300,Z300⟩,⟨Z1380,(R Z6570 u37 37),Z1380,Z1380⟩,⟨(R u74 Z2182 74),Z7402,(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3260⟩,⟨⟨Z590,Z5104,Z590,Z590⟩,⟨(R u32 Z1578 32),(R Z6798 u37 37),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2341,(R (R (R Z7560 u54 54) u61 61) u118 118),Z2341,Z2341⟩,Z3498⟩,⟨⟨Z895,Z5266,Z895,Z895⟩,⟨(R (R Z1815 u67 67) u115 115),Z6956,(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2487 112),(R (R (R Z7809 u37 37) u54 54) u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3760⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4232,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R Z1200 u85 85),(R (R Z6150 u54 54) u118 118),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2026,(R Z7162 u61 61),Z2026,Z2026⟩,Z3005⟩,⟨⟨(R Z348 u67 67),Z4916,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1419 32),(R (R (R Z6610 u37 37) u54 54) u118 118),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2228,(R (R Z7469 u54 54) u118 118),Z2228,Z2228⟩,Z3323⟩,⟨⟨(R Z640 u9 9),Z5144,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1629 32),(R Z6855 u61 61),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2377 112),(R (R Z7624 u54 54) u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3533⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5357,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1848,(R Z7009 u37 37),Z1848,Z1848⟩,⟨Z2648,(R (R Z7834 u54 54) u118 118),Z2648,Z2648⟩,Z3831⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z4746,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u96 Z1244 96),Z6322,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2067 112),(R (R Z7315 u54 54) u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3075⟩,⟨⟨Z400,Z4998,Z400,Z400⟩,⟨(R u21 Z1480 21),(R (R Z6682 u54 54) u118 118),(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u48 Z2253 48),Z7524,(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3378⟩,⟨⟨(R Z697 u10 10),Z5203,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1655 96),Z6881,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2411 48),(R Z7750 u55 55),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3633⟩,⟨⟨Z1017,Z5745,Z1017,Z1017⟩,⟨Z1869,(R Z7032 u55 55),Z1869,Z1869⟩,Z2821,Z3863⟩⟩,⟨⟨⟨Z268,Z4771,Z268,Z268⟩,⟨(R u89 Z1337 89),(R Z6386 u55 55),(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2138,(R (R Z7373 u37 37) u55 55),Z2138,Z2138⟩,(R Z3156 u117 117)⟩,⟨⟨Z531,Z5069,Z531,Z531⟩,⟨(R u32 Z1533 32),Z6728,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2308,(R (R Z7542 u37 37) u55 55),Z2308,Z2308⟩,Z3436⟩,⟨⟨Z771,Z5237,Z771,Z771⟩,⟨(R (R Z1737 u33 33) u50 50),Z6929,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2466 48),(R (R Z7782 u54 54) u118 118),(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3684⟩,⟨⟨Z1041,Z6048,Z1041,Z1041⟩,⟨Z1951,Z7073,Z1951,Z1951⟩,(R Z2892 u118 118),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4152,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1148,Z6115,Z1148,Z1148⟩,⟨Z2010,(R (R Z7140 u54 54) u118 118),Z2010,Z2010⟩,Z2985⟩,⟨⟨Z320,Z4870,Z320,Z320⟩,⟨(R u89 Z1390 89),(R (R Z6581 u54 54) u118 118),(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2197,(R Z7410 u61 61),Z2197,Z2197⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R u74 Z605 74),Z5109,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u32 Z1582 32),(R Z6802 u55 55),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2345,(R Z7566 u61 61),Z2345,Z2345⟩,Z3505⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5279,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1820,Z6992,Z1820,Z1820⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R (R Z7813 u37 37) u55 55),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117)⟩,Z3764⟩⟩,⟨⟨⟨Z187,Z4400,Z187,Z187⟩,⟨(R u32 Z1215 32),Z6237,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2032 48),(R (R (R Z7166 u54 54) u61 61) u118 118),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨Z354,Z4924,Z354,Z354⟩,⟨(R u32 Z1432 32),(R Z6623 u37 37),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2232,(R Z7478 u61 61),Z2232,Z2232⟩,Z3328⟩,⟨⟨Z652,Z5160,Z652,Z652⟩,⟨(R u32 Z1639 32),(R (R Z6859 u37 37) u55 55),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2387 112),(R Z7733 u37 37),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3568⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5496,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1853,(R Z7013 u37 37),Z1853,Z1853⟩,⟨Z2665,(R (R Z7839 u55 55) u61 61),Z2665,Z2665⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4754,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u89 Z1281 89),Z6350,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2074 112),(R (R Z7327 u54 54) u118 118),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3087⟩,⟨⟨(R u74 Z498 74),Z5043,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1502,(R Z6694 u55 55),Z1502,Z1502⟩,⟨(R u112 Z2269 112),Z7528,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3388⟩,⟨⟨Z705,Z5213,Z705,Z705⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6891,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2431 112),(R Z7755 u55 55),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3642⟩,⟨⟨Z1022,Z5954,Z1022,Z1022⟩,⟨Z1906,(R Z7036 u61 61),Z1906,Z1906⟩,(R (R Z2834 u115 115) u117 117),Z3874⟩⟩,⟨⟨⟨Z276,Z4777,Z276,Z276⟩,⟨(R u89 (R u74 Z1341 74) 89),Z6426,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R Z2162 u10 10),(R (R Z7378 u54 54) u118 118),(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R (R Z3182 u54 54) u61 61)⟩,⟨⟨(R Z537 u3 3),Z5074,(R Z537 u3 3),(R Z537 u3 3)⟩,⟨(R u96 Z1547 96),(R Z6740 u37 37),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2327,Z7546,Z2327,Z2327⟩,Z3445⟩,⟨⟨Z775,Z5253,Z775,Z775⟩,⟨(R Z1760 u66 66),Z6937,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 Z2472 112),(R (R (R Z7790 u54 54) u61 61) u118 118),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3699⟩,⟨⟨(R u53 (R u21 Z1051 21) 53),Z6065,(R u53 (R u21 Z1051 21) 53),(R u53 (R u21 Z1051 21) 53)⟩,⟨Z1959,Z7085,Z1959,Z1959⟩,(R u113 (R u89 Z2928 89) 113),Z3988⟩⟩⟩,⟨⟨⟨⟨(R Z61 u10 10),Z4176,(R Z61 u10 10),(R Z61 u10 10)⟩,⟨Z1181,Z6131,Z1181,Z1181⟩,⟨Z2016,(R (R (R Z7147 u37 37) u54 54) u118 118),Z2016,Z2016⟩,Z2989⟩,⟨⟨Z329,Z4906,Z329,Z329⟩,⟨(R u89 Z1398 89),(R Z6586 u55 55),(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2209,(R Z7452 u61 61),Z2209,Z2209⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z621,Z5122,Z621,Z621⟩,⟨(R u96 Z1602 96),(R Z6840 u37 37),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2352 48),(R (R Z7600 u54 54) u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3510⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5293,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1826,(R Z6997 u55 55),Z1826,Z1826⟩,⟨(R u113 Z2556 113),(R (R Z7818 u54 54) u118 118),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3799⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4733,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1221 32),Z6265,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2044 48),(R Z7171 u61 61),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3037⟩,⟨⟨Z380,Z4932,Z380,Z380⟩,⟨(R u96 Z1446 96),(R (R Z6634 u54 54) u118 118),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2237,(R (R (R Z7482 u54 54) u61 61) u118 118),Z2237,Z2237⟩,Z3337⟩,⟨⟨(R Z665 u73 73),Z5185,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1645 96),(R (R Z6864 u54 54) u118 118),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2402 48),(R Z7741 u37 37),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3614⟩,⟨⟨Z992,Z5694,Z992,Z992⟩,⟨Z1858,Z7019,Z1858,Z1858⟩,⟨Z2670,(R (R (R Z7844 u54 54) u55 55) u118 118),Z2670,Z2670⟩,Z3854⟩⟩,⟨⟨⟨Z247,Z4761,Z247,Z247⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),(R Z6369 u37 37),(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z7360,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,Z3104⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z5060,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u89 Z1511 89),Z6717,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u112 Z2279 112),Z7532,(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3399⟩,⟨⟨Z724,Z5218,Z724,Z724⟩,⟨Z1723,(R Z6897 u55 55),Z1723,Z1723⟩,⟨(R u112 Z2435 112),(R Z7769 u37 37),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3651⟩,⟨⟨Z1029,Z5978,Z1029,Z1029⟩,⟨(R Z1920 u117 117),Z7059,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R (R Z2839 u115 115) u117 117),Z3878⟩⟩,⟨⟨⟨Z283,Z4782,Z283,Z283⟩,⟨(R u74 Z1350 74),(R Z6445 u61 61),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2168,(R Z7387 u61 61),Z2168,Z2168⟩,(R Z3208 u118 118)⟩,⟨⟨Z557,Z5083,Z557,Z557⟩,⟨(R u96 Z1557 96),Z6745,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2332,(R Z7551 u61 61),Z2332,Z2332⟩,Z3456⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5258,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1765,(R Z6942 u55 55),Z1765,Z1765⟩,⟨(R u112 Z2476 112),(R Z7796 u61 61),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3708⟩,⟨⟨Z1095,Z6076,Z1095,Z1095⟩,⟨Z1972,Z7089,Z1972,Z1972⟩,(R u113 Z2936 113),Z4028⟩⟩⟩,⟨⟨⟨⟨Z159,Z4212,Z159,Z159⟩,⟨(R Z1195 u85 85),(R Z6138 u37 37),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2021,Z7155,Z2021,Z2021⟩,Z2996⟩,⟨⟨Z336,Z4911,Z336,Z336⟩,⟨(R u89 Z1402 89),(R Z6605 u37 37),(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2223,(R (R Z7456 u54 54) u118 118),Z2223,Z2223⟩,Z3318⟩,⟨⟨Z628,Z5140,Z628,Z628⟩,⟨(R u96 Z1606 96),(R Z6847 u61 61),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2363 48),(R (R Z7613 u54 54) u118 118),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3517⟩,⟨⟨Z936,Z5303,Z936,Z936⟩,⟨Z1844,Z7002,Z1844,Z1844⟩,⟨Z2628,(R (R Z7825 u54 54) u118 118),Z2628,Z2628⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4737,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1236 96),Z6294,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2058 112),Z7310,(R u112 Z2058 112),(R u112 Z2058 112)⟩,(R Z3049 u115 115)⟩,⟨⟨Z389,Z4946,Z389,Z389⟩,⟨(R u96 Z1456 96),(R Z6658 u55 55),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2241,(R (R Z7496 u54 54) u118 118),Z2241,Z2241⟩,Z3352⟩,⟨⟨(R Z670 u73 73),Z5196,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u96 Z1649 96),(R (R (R Z6874 u54 54) u55 55) u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2406 48),(R Z7745 u37 37),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3618⟩,⟨⟨Z1010,Z5727,Z1010,Z1010⟩,⟨Z1864,(R (R Z7028 u54 54) u118 118),Z1864,Z1864⟩,⟨Z2674,(R Z7849 u55 55),Z2674,Z2674⟩,Z3859⟩⟩,⟨⟨⟨Z261,Z4767,Z261,Z261⟩,⟨(R (R Z1330 u10 10) u25 25),Z6378,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R Z2133 u73 73),(R Z7366 u55 55),(R Z2133 u73 73),(R Z2133 u73 73)⟩,Z3147⟩,⟨⟨Z512,Z5065,Z512,Z512⟩,⟨(R u32 Z1522 32),Z6724,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2286 112),Z7537,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3428⟩,⟨⟨Z738,Z5228,Z738,Z738⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6924 u37 37),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2458 48),(R Z7773 u37 37),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3675⟩,⟨⟨Z1037,Z6030,Z1037,Z1037⟩,⟨Z1937,(R Z7064 u55 55),Z1937,Z1937⟩,(R Z2866 u54 54),Z3882⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4805,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1368,(R Z6538 u37 37),Z1368,Z1368⟩,⟨(R u74 Z2172 74),(R (R (R Z7391 u54 54) u61 61) u118 118),(R u74 Z2172 74),(R u74 Z2172 74)⟩,(R Z3236 u55 55)⟩,⟨⟨(R Z563 u67 67),Z5096,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1573 32),(R (R Z6774 u54 54) u118 118),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2337,(R Z7556 u61 61),Z2337,Z2337⟩,Z3491⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5262,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6952,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2481 112),(R (R Z7804 u37 37) u55 55),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3739⟩,⟨⟨Z1133,(R Z6086 u55 55),Z1133,Z1133⟩,⟨Z1984,(R Z7094 u61 61),Z1984,Z1984⟩,Z2958,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),Z4100,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u81 81)⟩,⟨(R (R Z1145 u85 85) u118 118),Z6110,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2006,(R Z7133 u55 55),Z2006,Z2006⟩,Z2978⟩,⟨⟨Z308,Z4817,Z308,Z308⟩,⟨(R Z1383 u25 25),(R Z6571 u37 37),(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2183,Z7404,Z2183,Z2183⟩,Z3261⟩,⟨⟨(R Z591 u10 10),Z5105,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1579 32),Z6799,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2342,(R Z7561 u55 55),Z2342,Z2342⟩,Z3500⟩,⟨⟨Z897,Z5267,Z897,Z897⟩,⟨(R (R Z1817 u67 67) u115 115),Z6957,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u113 Z2508 113),(R (R (R Z7810 u37 37) u54 54) u118 118),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3761⟩⟩,⟨⟨⟨Z184,Z4236,Z184,Z184⟩,⟨(R u32 Z1209 32),(R Z6154 u55 55),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2027,(R (R (R Z7163 u54 54) u55 55) u118 118),Z2027,Z2027⟩,Z3009⟩,⟨⟨(R Z349 u67 67),Z4921,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1425 32),(R (R (R Z6612 u37 37) u54 54) u118 118),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2229,(R Z7470 u55 55),Z2229,Z2229⟩,Z3325⟩,⟨⟨(R Z644 u9 9),Z5145,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1630 32),(R Z6856 u37 37),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2378 112),(R (R Z7625 u54 54) u118 118),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3540⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5368,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1850,(R Z7010 u37 37),Z1850,Z1850⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7835 u54 54) u118 118),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4749,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1245 96),Z6324,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2070 112),(R Z7316 u55 55),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3077⟩,⟨⟨Z401,Z4999,Z401,Z401⟩,⟨(R (R Z1489 u25 25) u61 61),(R (R Z6684 u54 54) u118 118),(R (R Z1489 u25 25) u61 61),(R (R Z1489 u25 25) u61 61)⟩,⟨(R u48 Z2255 48),Z7525,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3384⟩,⟨⟨(R u74 Z702 74),Z5209,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1656 96),(R Z6882 u61 61),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2428 112),Z7752,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3637⟩,⟨⟨Z1018,Z5746,Z1018,Z1018⟩,⟨Z1870,(R (R Z7033 u55 55) u61 61),Z1870,Z1870⟩,Z2822,Z3864⟩⟩,⟨⟨⟨Z270,Z4773,Z270,Z270⟩,⟨(R u89 Z1338 89),Z6409,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2141,(R Z7374 u37 37),Z2141,Z2141⟩,(R Z3157 u117 117)⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5070,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1534 32),Z6729,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2318 u61 61),(R Z7543 u37 37),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3437⟩,⟨⟨Z772,Z5241,Z772,Z772⟩,⟨Z1749,(R Z6931 u61 61),Z1749,Z1749⟩,⟨(R u48 Z2467 48),(R (R (R Z7787 u54 54) u55 55) u118 118),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3686⟩,⟨⟨(R u21 Z1044 21),Z6050,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1954,Z7075,Z1954,Z1954⟩,(R u113 Z2921 113),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4160,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u21 Z1160 21),Z6118,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z2013,(R Z7141 u55 55),Z2013,Z2013⟩,Z2986⟩,⟨⟨(R Z321 u3 3),Z4891,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1394,(R (R Z6582 u54 54) u118 118),Z1394,Z1394⟩,⟨Z2203,(R (R Z7418 u54 54) u118 118),Z2203,Z2203⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u74 Z606 74),Z5110,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1599 96),(R Z6805 u61 61),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2349 48),Z7591,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3506⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5280,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1821,(R Z6993 u37 37),Z1821,Z1821⟩,⟨(R u113 Z2550 113),(R (R (R Z7814 u37 37) u55 55) u61 61),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3793⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4532,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u32 Z1216 32),Z6253,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2035 48),(R Z7167 u55 55),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3031⟩,⟨⟨Z377,Z4926,Z377,Z377⟩,⟨(R u96 Z1440 96),(R (R Z6625 u37 37) u61 61),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2233,(R (R (R Z7479 u54 54) u55 55) u118 118),Z2233,Z2233⟩,Z3333⟩,⟨⟨Z653,Z5167,Z653,Z653⟩,⟨(R u32 Z1642 32),(R Z6860 u37 37),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2388 112),(R (R Z7736 u54 54) u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3572⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5537,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1854,(R Z7014 u37 37),Z1854,Z1854⟩,⟨Z2666,(R Z7841 u61 61),Z2666,Z2666⟩,Z3849⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4757,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z6361,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u112 Z2076 112),(R Z7354 u37 37),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3100⟩,⟨⟨(R u74 Z501 74),Z5057,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u89 Z1504 89),Z6713,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2273 112),Z7529,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3394⟩,⟨⟨(R u74 Z714 74),Z5215,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6894,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2432 112),(R (R (R Z7759 u54 54) u55 55) u118 118),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3644⟩,⟨⟨Z1023,Z5958,Z1023,Z1023⟩,⟨Z1912,Z7053,Z1912,Z1912⟩,(R (R Z2835 u115 115) u117 117),Z3875⟩⟩,⟨⟨⟨Z277,Z4778,Z277,Z277⟩,⟨(R u89 Z1342 89),(R (R Z6429 u54 54) u118 118),(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2164,(R Z7382 u61 61),Z2164,Z2164⟩,(R Z3184 u54 54)⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5077,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1548 96),Z6741,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2328,(R (R Z7547 u54 54) u118 118),Z2328,Z2328⟩,Z3446⟩,⟨⟨Z777,Z5254,Z777,Z777⟩,⟨(R Z1761 u66 66),Z6939,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u112 Z2473 112),(R Z7792 u55 55),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3703⟩,⟨⟨(R u53 (R u21 Z1052 21) 53),Z6066,(R u53 (R u21 Z1052 21) 53),(R u53 (R u21 Z1052 21) 53)⟩,⟨Z1963,Z7086,Z1963,Z1963⟩,(R u113 Z2930 113),Z3992⟩⟩⟩,⟨⟨⟨⟨Z141,Z4192,Z141,Z141⟩,⟨Z1184,Z6133,Z1184,Z1184⟩,⟨Z2017,(R (R Z7148 u37 37) u55 55),Z2017,Z2017⟩,Z2990⟩,⟨⟨Z330,Z4907,Z330,Z330⟩,⟨(R u89 Z1399 89),Z6594,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2217,(R Z7453 u37 37),Z2217,Z2217⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z622,Z5127,Z622,Z622⟩,⟨(R u96 Z1603 96),Z6842,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2359 48),(R (R (R Z7607 u37 37) u54 54) u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3512⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5298,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1828,Z6999,Z1828,Z1828⟩,⟨(R u113 Z2557 113),(R Z7819 u55 55),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3800⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4734,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1229 96),(R (R Z6274 u54 54) u118 118),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2047 48),(R Z7172 u61 61),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3044⟩,⟨⟨Z382,Z4933,Z382,Z382⟩,⟨(R u96 Z1450 96),(R (R Z6636 u54 54) u118 118),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2238,(R (R Z7485 u55 55) u61 61),Z2238,Z2238⟩,Z3339⟩,⟨⟨(R Z666 u73 73),Z5186,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1646 96),(R Z6865 u55 55),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2403 48),(R Z7742 u37 37),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3615⟩,⟨⟨Z993,Z5695,Z993,Z993⟩,⟨Z1859,(R (R Z7022 u54 54) u118 118),Z1859,Z1859⟩,⟨Z2671,(R (R (R (R Z7845 u54 54) u55 55) u61 61) u118 118),Z2671,Z2671⟩,Z3855⟩⟩,⟨⟨⟨Z257,Z4762,Z257,Z257⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),(R Z6370 u37 37),(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7361 u61 61),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,Z3141⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z5062,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R Z1516 u85 85),Z6721,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2280 112),(R (R Z7534 u54 54) u118 118),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3424⟩,⟨⟨Z735,Z5224,Z735,Z735⟩,⟨Z1725,(R Z6900 u61 61),Z1725,Z1725⟩,⟨(R u112 Z2436 112),(R Z7770 u37 37),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3654⟩,⟨⟨Z1031,Z6002,Z1031,Z1031⟩,⟨(R Z1922 u117 117),Z7061,(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z2840,Z3879⟩⟩,⟨⟨⟨Z287,Z4799,Z287,Z287⟩,⟨(R u74 Z1352 74),(R Z6446 u61 61),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u74 Z2169 74),(R (R (R Z7388 u54 54) u55 55) u118 118),(R u74 Z2169 74),(R u74 Z2169 74)⟩,(R Z3210 u118 118)⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z5091,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1558 96),Z6746,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2333,(R (R Z7552 u54 54) u118 118),Z2333,Z2333⟩,Z3460⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5259,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1770,Z6949,Z1770,Z1770⟩,⟨(R u112 Z2477 112),(R Z7797 u37 37),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3710⟩,⟨⟨(R u21 Z1101 21),Z6078,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R Z1974 u118 118),(R (R Z7090 u54 54) u118 118),(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u113 (R u89 Z2937 89) 113),Z4032⟩⟩⟩,⟨⟨⟨⟨(R Z162 u3 3),Z4216,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R Z1196 u85 85),Z6142,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2022,Z7156,Z2022,Z2022⟩,Z2997⟩,⟨⟨Z340,Z4912,Z340,Z340⟩,⟨Z1403,(R Z6606 u37 37),Z1403,Z1403⟩,⟨Z2224,(R Z7460 u61 61),Z2224,Z2224⟩,Z3319⟩,⟨⟨Z633,Z5141,Z633,Z633⟩,⟨(R u96 Z1607 96),(R Z6848 u37 37),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2364 48),(R (R Z7618 u54 54) u118 118),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3519⟩,⟨⟨Z941,Z5304,Z941,Z941⟩,⟨Z1845,(R (R Z7004 u54 54) u118 118),Z1845,Z1845⟩,⟨Z2645,(R (R (R Z7826 u54 54) u61 61) u118 118),Z2645,Z2645⟩,Z3828⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4738,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u96 Z1238 96),Z6310,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2061 112),Z7311,(R u112 Z2061 112),(R u112 Z2061 112)⟩,(R Z3051 u115 115)⟩,⟨⟨Z391,Z4957,Z391,Z391⟩,⟨(R u96 Z1457 96),Z6666,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2243 48),(R Z7500 u61 61),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3357⟩,⟨⟨Z671,Z5197,Z671,Z671⟩,⟨(R u96 Z1650 96),(R (R Z6875 u54 54) u118 118),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2407 48),(R Z7746 u37 37),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3619⟩,⟨⟨Z1014,Z5733,Z1014,Z1014⟩,⟨Z1865,(R (R Z7029 u54 54) u118 118),Z1865,Z1865⟩,⟨(R Z2677 u115 115),(R (R Z7850 u55 55) u61 61),(R Z2677 u115 115),(R Z2677 u115 115)⟩,Z3860⟩⟩,⟨⟨⟨Z262,Z4768,Z262,Z262⟩,⟨(R Z1333 u10 10),Z6379,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R Z2134 u73 73),(R Z7369 u61 61),(R Z2134 u73 73),(R Z2134 u73 73)⟩,(R Z3152 u117 117)⟩,⟨⟨Z518,Z5066,Z518,Z518⟩,⟨(R u32 Z1523 32),Z6725,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2287 112),(R Z7538 u61 61),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3430⟩,⟨⟨Z740,Z5229,Z740,Z740⟩,⟨(R Z1734 u33 33),Z6925,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u48 Z2460 48),(R Z7774 u37 37),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3677⟩,⟨⟨Z1038,Z6037,Z1038,Z1038⟩,⟨Z1942,Z7066,Z1942,Z1942⟩,Z2873,Z3883⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4806,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1369,Z6542,Z1369,Z1369⟩,⟨(R u74 Z2177 74),(R Z7392 u55 55),(R u74 Z2177 74),(R u74 Z2177 74)⟩,Z3248⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5097,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1574 32),(R Z6775 u55 55),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2338,(R (R (R Z7557 u54 54) u55 55) u118 118),Z2338,Z2338⟩,Z3493⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5263,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1796,Z6953,Z1796,Z1796⟩,⟨(R u112 Z2482 112),(R Z7806 u37 37),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3756⟩,⟨⟨Z1138,Z6089,Z1138,Z1138⟩,⟨Z1995,(R (R Z7102 u54 54) u118 118),Z1995,Z1995⟩,Z2962,Z4064⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23753 ok23753)
