import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s41990 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178765) (lf 5682272792713718054926) (lf 57349)) (node (lf 1315079681447624741) (lf 7822176175558769311768) (lf 1062957271984472132) (lf 1315079681447624741)) (node (lf 17114325151) (lf 8043618180232095678508) (lf 17114325151) (lf 17114325151)) (node (lf 1810525) (lf 1157536165243994138) (lf 1810525) (lf 1810525))) (node (node (lf 9887797112474236461060) (lf 3391797) (lf 9224480000436622770190) (lf 9887797112474236461060)) (node (lf 11611185293) (lf 9150548914451132366872) (lf 11611185293) (lf 11611185293)) (node (lf 14027399305) (lf 9371864823832450269238) (lf 14027399305) (lf 14027399305)) (node (lf 1712289) (lf 1157554859760517188) (lf 1712289) (lf 1712289))) (node (node (lf 12147957907) (lf 3342701) (lf 9224110711864247484442) (lf 12147957907)) (node (lf 11363464596172608782372) (lf 8043744272225569259548) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 1695887) (lf 9150666042126304673878) (lf 1695887) (lf 1695887)) (node (lf 16175177937) (lf 6567716504954852261896) (lf 16175177937) (lf 16175177937))) (node (node (lf 1270064576834289691) (lf 8043492064049366286352) (lf 9076743930354720194596) (lf 1270064576834289691)) (node (lf 33539064487963) (lf 8043708244528061857822) (lf 33539064487963) (lf 33539064487963)) (node (lf 14564384919) (lf 1157554856002420748) (lf 14564384919) (lf 14564384919)) (node (lf 140204578857147) (lf 7453124193896525578252) (lf 140204578857147) (lf 140204578857147)))) (node (node (node (lf 11074117765) (lf 3227927) (lf 7748326143371455447054) (lf 11074117765)) (node (lf 3691323431) (lf 7527055291976643887128) (lf 9076861049233799479378) (lf 3691323431)) (node (lf 1548473) (lf 8043618181331607306286) (lf 1548473) (lf 1548473)) (node (lf 16980353237) (lf 801730902282879012) (lf 16980353237) (lf 16980353237))) (node (node (lf 7527046286980976582788) (lf 3227973) (lf 8707601875600417259542) (lf 7527046286980976582788)) (node (lf 1433767) (lf 9150296715071022415900) (lf 1433767) (lf 1433767)) (node (lf 14631420107) (lf 7822338323837052616762) (lf 14631420107) (lf 14631420107)) (node (lf 16711983273) (lf 1126010966175072330) (lf 16711983273) (lf 16711983273))) (node (node (lf 954848893111255172) (lf 3424633) (lf 7453367395972985421850) (lf 954848893111255172)) (node (lf 65424633258023) (lf 7895963155152276619294) (lf 65424633258023) (lf 65424633258023)) (node (lf 14027432081) (lf 141301337702433) (lf 14027432081) (lf 14027432081)) (node (lf 1675405039931916340) (lf 9224065665972369047560) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 33537051025421) (lf 9371765723749927010320) (lf 7748515307749944885286) (lf 33537051025421)) (node (lf 12819325083) (lf 9372080983420424912926) (lf 12819325083) (lf 12819325083)) (node (lf 8120901717) (lf 1157532865903755278) (lf 8120901717) (lf 8120901717)) (node (lf 114852675792886373586534460) (lf 7453178237092054122508) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 40133852209159) (lf 3473693) (lf 7453232281387094294542) (lf 40133852209159)) (node (lf 101716168335525) (lf 7600878297068635340824) (lf 101716168335525) (lf 101716168335525)) (node (lf 11953868503918762827780) (lf 8043618184630142189620) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 14967070927) (lf 882796797234806822) (lf 14967070927) (lf 14967070927))) (node (node (lf 113261375783055) (lf 3457357) (lf 801723204829069334) (lf 113261375783055)) (node (lf 11879702697) (lf 8043564128240474112028) (lf 11879702697) (lf 11879702697)) (node (lf 130305886871749) (lf 9150539933640156676168) (lf 130305886871749) (lf 130305886871749)) (node (lf 1639378441600868428) (lf 141303753916532) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 10256777044239291973655) (lf 3506557) (lf 9224434971037418749978) (lf 10256777044239291973655)) (node (lf 135801968418967) (lf 8043591150937750011934) (lf 135801968418967) (lf 135801968418967)) (node (lf 1089990970819895442) (lf 882794046778015752) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 140204444672215) (lf 9076545756577952743432) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 17044242358287) (lf 6420169582758764707864) (lf 9224434977634488516646) (lf 17044242358287)) (node (lf 8389107757) (lf 9297969753449839362088) (lf 8389107757) (lf 8389107757)) (node (lf 1794139) (lf 1157509776696098838) (lf 1794139) (lf 1794139)) (node (lf 17114783935) (lf 7231871351402665394188) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 110511187435657) (lf 3457321) (lf 882783600075374606) (lf 110511187435657)) (node (lf 12483674284) (lf 7896107267041817853976) (lf 12483674284) (lf 12483674284)) (node (lf 1026937276964839556) (lf 9372080995515052818484) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1056857) (lf 882803392157089842) (lf 1056857) (lf 1056857))) (node (node (lf 6493974569610265067656) (lf 3178841) (lf 9076743922658138800150) (lf 6493974569610265067656)) (node (lf 133602810945683) (lf 9150422815860589019164) (lf 133602810945683) (lf 133602810945683)) (node (lf 8707854109071898083468) (lf 9371927886321861476428) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135039063399170220) (lf 9076428662987640897544) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 963870386419851410) (lf 5829873768000938803216) (lf 801730901410463780) (lf 963870386419851410)) (node (lf 8120639541) (lf 8855274911780210950174) (lf 8120639541) (lf 8120639541)) (node (lf 14832804051) (lf 725164211797442572) (lf 14832804051) (lf 14832804051)) (node (lf 13872528070710125068344) (lf 9224281838754483224584) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 8191075032088930599054) (lf 7600770210677578252312) (lf 9076743938051301589042) (lf 8191075032088930599054)) (node (lf 8523341883) (lf 7896107275837910876200) (lf 8523341883) (lf 8523341883)) (node (lf 138003542139083) (lf 82471156981782) (lf 138003542139083) (lf 138003542139083)) (node (lf 3252619) (lf 9076680866765797359628) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1089541) (lf 3211535) (lf 7231799294908138962958) (lf 1089541)) (node (lf 99517413531813) (lf 9150341748868272947224) (lf 9224480030123436720196) (lf 99517413531813)) (node (lf 516145) (lf 9150485875051465343020) (lf 516145) (lf 516145)) (node (lf 6241869853) (lf 1062938033081122842) (lf 6241869853) (lf 6241869853))) (node (node (lf 95118293082253) (lf 3359035) (lf 7231817313704694988822) (lf 95118293082253)) (node (lf 15906218125) (lf 9372080980121890029592) (lf 15906218125) (lf 15906218125)) (node (lf 14027399365) (lf 8043744286519220420662) (lf 14027399365) (lf 14027399365)) (node (lf 1941733) (lf 1126007669787672644) (lf 1941733) (lf 1941733))) (node (node (lf 14295670931) (lf 3441009) (lf 7748380193164053757978) (lf 14295670931)) (node (lf 12685058227) (lf 9371927859933582409756) (lf 12685058227) (lf 12685058227)) (node (lf 5436448841) (lf 9150666044325327929434) (lf 5436448841) (lf 5436448841)) (node (lf 16577880275) (lf 8707538817509052563464) (lf 16577880275) (lf 16577880275))) (node (node (lf 102814874558611) (lf 7379454313390888255504) (lf 9224434976534976888868) (lf 102814874558611)) (node (lf 67624193450011) (lf 7896161313535881281566) (lf 67624193450011) (lf 67624193450011)) (node (lf 14430134423) (lf 1157560353560641548) (lf 14430134423) (lf 14430134423)) (node (lf 1144052860663316666) (lf 9076437672385918910476) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 13221798021) (lf 3424537) (lf 9224065669270903930894) (lf 13221798021)) (node (lf 10846928735012546469894) (lf 8043564126041450856472) (lf 9224480037820018114642) (lf 10846928735012546469894)) (node (lf 1515697) (lf 7600959373956556062766) (lf 1515697) (lf 1515697)) (node (lf 16980353181) (lf 945846092506480676) (lf 16980353181) (lf 16980353181))) (node (node (lf 25840603766799) (lf 3408201) (lf 6567788570245471715350) (lf 25840603766799)) (node (lf 12819226791) (lf 6862945485923151052828) (lf 12819226791) (lf 12819226791)) (node (lf 51132458688581) (lf 8043708259921224646714) (lf 51132458688581) (lf 51132458688581)) (node (lf 16174882985) (lf 115457378910290) (lf 16174882985) (lf 16174882985))) (node (node (lf 954862087519273092) (lf 3539321) (lf 9076680874462378754074) (lf 954862087519273092)) (node (lf 65424633159703) (lf 7379472335485979164702) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728595) (lf 137449759055994) (lf 1728595) (lf 1728595)) (node (lf 69827109511255) (lf 7453223270889304653832) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 10478164998020239958042) (lf 7527172381168909221904) (lf 9224254833649393369126) (lf 10478164998020239958042)) (node (lf 138001260109979) (lf 6715398561528040243240) (lf 138001260109979) (lf 138001260109979)) (node (lf 8120901657) (lf 1157536164438687758) (lf 8120901657) (lf 8120901657)) (node (lf 9445872513899808129212) (lf 9076491715581447454732) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 40133315338245) (lf 3178789) (lf 9076545759876487626766) (lf 40133315338245)) (node (lf 11879653543) (lf 8855256894083166552088) (lf 11879653543) (lf 11879653543)) (node (lf 117111747322053) (lf 8043681235024925491252) (lf 117111747322053) (lf 117111747322053)) (node (lf 17114587351) (lf 1157536166049300518) (lf 17114587351) (lf 17114587351))) (node (node (lf 9346855575561) (lf 3539279) (lf 7748515298953851863062) (lf 9346855575561)) (node (lf 11879653521) (lf 7379517370382741323804) (lf 11879653521) (lf 11879653521)) (node (lf 130305886871693) (lf 9372081006510169096264) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091621) (lf 1157562559697469558) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 100615582834835) (lf 3441023) (lf 6567788577942053109796) (lf 100615582834835)) (node (lf 7010591510958326464662) (lf 7527091324072197799966) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 64327403610195) (lf 1157540562082611208) (lf 64327403610195) (lf 64327403610195)) (node (lf 135805995245751) (lf 7748434226463977652232) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 52228882915343) (lf 7600761203478323494936) (lf 7748515314347014651954) (lf 52228882915343)) (node (lf 12685107357) (lf 7896026211044618059816) (lf 12685107357) (lf 12685107357)) (node (lf 67626206978075) (lf 747686058896179222) (lf 67626206978075) (lf 67626206978075)) (node (lf 1056893) (lf 747674511742386188) (lf 1056893) (lf 1056893)))) (node (node (node (lf 900803498022609028) (lf 3391789) (lf 909805197839646734) (lf 900803498022609028)) (node (lf 1417261) (lf 9298059816646293913624) (lf 1417261) (lf 1417261)) (node (lf 1753288) (lf 9297996782744185028662) (lf 1753288) (lf 1753288)) (node (lf 1827033) (lf 1062947379399721010) (lf 1827033) (lf 1827033))) (node (node (lf 7674638256168252833928) (lf 3375457) (lf 9224434968838395494422) (lf 7674638256168252833928)) (node (lf 837769598330101906) (lf 7896107269240841109532) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 1504253957957607498) (lf 9298276018015710412876) (lf 1504253957957607498) (lf 1504253957957607498)) (node (lf 16174932143) (lf 6124958618387998687240) (lf 16174932143) (lf 16174932143))) (node (node (lf 84628054252200188107210760) (lf 6862891436130552741904) (lf 7748515306650433257508) (lf 84628054252200188107210760)) (node (lf 12416639157) (lf 7527172388865490616350) (lf 12416639157) (lf 12416639157)) (node (lf 990910679573217476) (lf 1157515273583230988) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 69827377979483) (lf 9224317867551502254088) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1318945) (lf 8855148807692109463576) (lf 9224434984231558283314) (lf 1318945)) (node (lf 4228243487) (lf 9298077839840896450600) (lf 4228243487) (lf 4228243487)) (node (lf 122610245066907) (lf 1157560354231730198) (lf 122610245066907) (lf 122610245066907)) (node (lf 3318163) (lf 909804098328018956) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 2483134469) (lf 3375377) (lf 675618017215954958) (lf 2483134469)) (node (lf 125906229469349) (lf 7379472332187444281368) (lf 9224317903835385970762) (lf 125906229469349)) (node (lf 466993) (lf 9298077842039919706156) (lf 466993) (lf 466993)) (node (lf 8389369933) (lf 1107974029354909722) (lf 8389369933) (lf 8389369933))) (node (node (lf 112710479093893) (lf 3408193) (lf 693636813771980822) (lf 112710479093893)) (node (lf 1433647) (lf 6641539521041959993372) (lf 1433647) (lf 1433647)) (node (lf 1486237360290627659) (lf 9372026953419035902006) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 15906676901) (lf 1062960573539254346) (lf 15906676901) (lf 15906676901))) (node (node (lf 12147957893) (lf 3539313) (lf 9224119719063502241818) (lf 12147957893)) (node (lf 846777897163571364) (lf 6420223629252828135454) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 5436416017) (lf 9372063014101892137072) (lf 5436416017) (lf 5436416017)) (node (lf 16309182643) (lf 6051225685288554807304) (lf 16309182643) (lf 16309182643))) (node (node (lf 120407194820755) (lf 7379508356586416799760) (lf 7231925408891845099558) (lf 120407194820755)) (node (lf 11585104751533025091610) (lf 9150566932148176764958) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16577650839) (lf 1157507577135939598) (lf 16577650839) (lf 16577650839)) (node (lf 68727732084845) (lf 7748308127873434304524) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1543626759) (lf 3195163) (lf 7453223274187839537166) (lf 1543626759)) (node (lf 12215189671) (lf 6715425574329711493144) (lf 1126035154961088628) (lf 12215189671)) (node (lf 2105521) (lf 9150485876150976970798) (lf 2105521) (lf 2105521)) (node (lf 8523604059) (lf 141298250973220) (lf 8523604059) (lf 8523604059))) (node (node (lf 9961448981879765196806) (lf 3162443) (lf 8707610882799672016918) (lf 9961448981879765196806)) (node (lf 7583703087) (lf 6862963500321660567580) (lf 7583703087) (lf 7583703087)) (node (lf 59928551710733) (lf 8855419042361449857082) (lf 59928551710733) (lf 59928551710733)) (node (lf 131956697792680) (lf 1126015366369067090) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 47830836387863) (lf 3277179) (lf 909811794909413402) (lf 47830836387863)) (node (lf 101717107957927) (lf 7379481342685233922078) (lf 101717107957927) (lf 101717107957927)) (node (lf 185823505580115) (lf 1157503178686709768) (lf 185823505580115) (lf 185823505580115)) (node (lf 66528440148023) (lf 9076536749378697986056) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12684861595) (lf 9298077826646756917264) (lf 9076707902657212792870) (lf 12684861595)) (node (lf 4094124085) (lf 9150368779262130241576) (lf 4094124085) (lf 4094124085)) (node (lf 16711885015) (lf 1157554856136638478) (lf 16711885015) (lf 16711885015)) (node (lf 69827243728959) (lf 7231862344203410636812) (lf 69827243728959) (lf 69827243728959)))) (node (node (node (lf 22541666230281) (lf 3309861) (lf 7748434229762512535566) (lf 22541666230281)) (node (lf 11879653541) (lf 7379535382582227583000) (lf 11879653541) (lf 11879653541)) (node (lf 117111478853765) (lf 9298077846437966217268) (lf 117111478853765) (lf 117111478853765)) (node (lf 17114587295) (lf 1157554857747251238) (lf 17114587295) (lf 17114587295))) (node (node (lf 44531361882121) (lf 3277139) (lf 9224254824853300346902) (lf 44531361882121)) (node (lf 32439284441139) (lf 9371765730346996776988) (lf 32439284441139) (lf 32439284441139)) (node (lf 121509793800333) (lf 9150539935839179931724) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057627309) (lf 6051162634893771505672) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 118209782161559) (lf 5756068777307456864272) (lf 8707610890496253411364) (lf 118209782161559)) (node (lf 9076653869361651826838) (lf 9297978755151535980574) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327672045637) (lf 141296371925000) (lf 64327672045637) (lf 64327672045637)) (node (lf 1117028513516011702) (lf 7748515291257270468616) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 52231030431767) (lf 6198817661073102192664) (lf 9224254840246463135794) (lf 52231030431767)) (node (lf 16980091061) (lf 7379535391378320605224) (lf 16980091061) (lf 16980091061)) (node (lf 67626072694859) (lf 1157522970835828758) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105597) (lf 7748434228663000907788) (lf 2105597) (lf 2105597)))) (node (node (node (lf 1155085) (lf 3522861) (lf 945833994858676238) (lf 1155085)) (node (lf 11068316686594672459788) (lf 9298077831044803428376) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1477229061658452036) (lf 8043681236124437119030) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 1810649) (lf 1157560356110778418) (lf 1810649) (lf 1810649))) (node (node (lf 1728659) (lf 3490145) (lf 6125057707475405668378) (lf 1728659)) (node (lf 1089973376620322962) (lf 7822338307344378200092) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 14027448523) (lf 9372081009808703979598) (lf 14027448523) (lf 14027448523)) (node (lf 16107815086) (lf 7748272096877392019464) (lf 16107815086) (lf 16107815086))) (node (node (lf 1269787) (lf 8043483056850111528976) (lf 9224254832549881741348) (lf 1269787)) (node (lf 12416622761) (lf 8043681222930297585694) (lf 12416622761) (lf 12416622761)) (node (lf 52232641470487) (lf 1157522970164740108) (lf 52232641470487) (lf 52232641470487)) (node (lf 1702429936701104218) (lf 1107960283043627016) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 270353) (lf 6346436649659320827928) (lf 8707773037675025088580) (lf 270353)) (node (lf 12819325103) (lf 7896161319033439420456) (lf 12819325103) (lf 12819325103)) (node (lf 138003407855771) (lf 738675009941438490) (lf 138003407855771) (lf 138003407855771)) (node (lf 3449251) (lf 945832895347048460) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1122437) (lf 3490065) (lf 6125012664882062114830) (lf 1122437)) (node (lf 1026915284316102788) (lf 6641611576436974796824) (lf 1107996566927343690) (lf 1026915284316102788)) (node (lf 1564857) (lf 9298140892434703007788) (lf 1564857) (lf 1564857)) (node (lf 14832853197) (lf 1157562553523453978) (lf 14832853197) (lf 14832853197))) (node (node (lf 918820095555379332) (lf 3522881) (lf 6567779563046216957974) (lf 918820095555379332)) (node (lf 1450159) (lf 7600770212876601507868) (lf 1450159) (lf 1450159)) (node (lf 181425459019851) (lf 7896107285733515526202) (lf 181425459019851) (lf 181425459019851)) (node (lf 16712081637) (lf 1107996569813041226) (lf 16712081637) (lf 16712081637))) (node (node (lf 14295474309) (lf 3309941) (lf 8707664928194223816730) (lf 14295474309)) (node (lf 31339772698647) (lf 7379454321087469649950) (lf 31339772698647) (lf 31339772698647)) (node (lf 16174948559) (lf 88520216551438) (lf 16174948559) (lf 16174948559)) (node (lf 66528305913909) (lf 7748326140072920563720) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 981886983952629915) (lf 7379517363785671557136) (lf 801732000922091558) (lf 981886983952629915)) (node (lf 12685107355) (lf 9298239963929923944478) (lf 12685107355) (lf 12685107355)) (node (lf 5973401673) (lf 747686058359308302) (lf 5973401673) (lf 5973401673)) (node (lf 68727329366109) (lf 6051225687487578062860) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 13745036271623) (lf 3326235) (lf 9076536752677232869390) (lf 13745036271623)) (node (lf 26940786647049) (lf 9297969744653746339864) (lf 26940786647049) (lf 26940786647049)) (node (lf 46734412161093) (lf 7527091336166825705524) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523604047) (lf 1157562554194542628) (lf 8523604047) (lf 8523604047))) (node (node (lf 113811198713999) (lf 3293515) (lf 7231925400095752077334) (lf 113811198713999)) (node (lf 3288670225) (lf 9297933718055750565916) (lf 3288670225) (lf 3288670225)) (node (lf 100344237589254090412032012) (lf 9298239979323086733370) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68727060930637) (lf 1157560360003092588) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 30238650327047) (lf 3391869) (lf 9076743924857162055706) (lf 30238650327047)) (node (lf 105015642841255) (lf 9150368773764572102686) (lf 105015642841255) (lf 105015642841255)) (node (lf 133605361377491) (lf 738678858701897736) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986667575) (lf 7453232278088559411208) (lf 7986667575) (lf 7986667575))) (node (node (lf 14832345229) (lf 9372026932528314974224) (lf 9076743931454231822374) (lf 14832345229)) (node (lf 4094074925) (lf 7822230227550390878248) (lf 4094074925) (lf 4094074925)) (node (lf 14564368537) (lf 1157560353694859278) (lf 14564368537) (lf 14564368537)) (node (lf 14093889002893577273406) (lf 738667312487628812) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 79791760605864921497911300) (lf 3227943) (lf 9224173755661961019406) (lf 79791760605864921497911300)) (node (lf 12416524425) (lf 8043618169236979400728) (lf 12416524425) (lf 12416524425)) (node (lf 1026937276964864197) (lf 8855419039062914973748) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 761945) (lf 1125991177113255974) (lf 761945) (lf 761945))) (node (node (lf 82209907429036952849055752) (lf 3424597) (lf 9076707893861119770646) (lf 82209907429036952849055752)) (node (lf 168229171806259) (lf 7822257242551085383708) (lf 168229171806259) (lf 168229171806259)) (node (lf 8117504253868195217548) (lf 9371909871923351961676) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127393965) (lf 7453115184498247565320) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 819742003801809042) (lf 6862873421732043227152) (lf 7231925407792333471780) (lf 819742003801809042)) (node (lf 3825655849) (lf 7600896314765679738910) (lf 3825655849) (lf 3825655849)) (node (lf 12544308438262711230532) (lf 1157562552315494408) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 66528440393817) (lf 9224254817156718952456) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 87421577519247) (lf 6715326495137909162008) (lf 9076707909254282559538) (lf 87421577519247)) (node (lf 1564735) (lf 8043618178033072422952) (lf 1564735) (lf 1564735)) (node (lf 104576584825608357357961242) (lf 1157536164975558678) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3187075) (lf 9224173754562449391628) (lf 3187075) (lf 3187075)))) (node (node (node (lf 42333143965709) (lf 3227955) (lf 9076861011850404134926) (lf 42333143965709)) (node (lf 11879686309) (lf 9150512885654113337368) (lf 11879686309) (lf 11879686309)) (node (lf 14564270277) (lf 7896125297933001785398) (lf 14564270277) (lf 14564270277)) (node (lf 1777873) (lf 1157536168062566468) (lf 1777873) (lf 1777873))) (node (node (lf 12013756563) (lf 3178861) (lf 7748371185964799000602) (lf 12013756563)) (node (lf 33538661834789) (lf 9371864809538799108124) (lf 33538661834789) (lf 33538661834789)) (node (lf 13893197967) (lf 8855419056655101018196) (lf 13893197967) (lf 13893197967)) (node (lf 13577380161132188794928) (lf 9224011622776840503304) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 50031738740763) (lf 6862900443329807499280) (lf 9076707901557701165092) (lf 50031738740763)) (node (lf 16711622825) (lf 7896125284738862252062) (lf 16711622825) (lf 16711622825)) (node (lf 103367511432038939215151126) (lf 1157536164304470028) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204713140467) (lf 6051171644292049518604) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1319057) (lf 6862945483724127797272) (lf 8707809066472044118084) (lf 1319057)) (node (lf 12819292319) (lf 9372080988917983051816) (lf 12819292319) (lf 12819292319)) (node (lf 9224371956933029675162) (lf 801729254693158938) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3383707) (lf 9076861010750892507148) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 17314136068) (lf 3244301) (lf 6051207674188580175886) (lf 17314136068)) (node (lf 1315075283132653572) (lf 7895963151853741735960) (lf 9076861041537218084932) (lf 1315075283132653572)) (node (lf 9371806279240076607646) (lf 7527172396562072010796) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 6241869909) (lf 945844442769276954) (lf 6241869909) (lf 6241869909))) (node (node (lf 9887797121270329483268) (lf 3424565) (lf 6051225692985136201750) (lf 9887797121270329483268)) (node (lf 15906218149) (lf 9371909843336049639448) (lf 15906218149) (lf 15906218149)) (node (lf 1777865) (lf 8043708257722201391158) (lf 1777865) (lf 1777865)) (node (lf 9445732885817342951584) (lf 107762944999492) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 14295441555) (lf 3285391) (lf 6567788572444494970906) (lf 14295441555)) (node (lf 11363716799950966136882) (lf 8855419025868775440412) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5436465225) (lf 9372026971011221946454) (lf 5436465225) (lf 5436465225)) (node (lf 1974481) (lf 7231799291609604079624) (lf 1974481) (lf 1974481))) (node (node (lf 87421711769747) (lf 8855148803294062952464) (lf 9224317882944665042980) (lf 87421711769747)) (node (lf 67624059232283) (lf 8855364983772758523934) (lf 67624059232283) (lf 67624059232283)) (node (lf 14967038163) (lf 88520082227212) (lf 14967038163) (lf 14967038163)) (node (lf 138005018534075) (lf 7748272099076415275020) (lf 138005018534075) (lf 138005018534075)))) (node (node (node (lf 13221601413) (lf 3277079) (lf 8707556835206096961550) (lf 13221601413)) (node (lf 2751782919) (lf 7600842268271616311320) (lf 9224435001823744327762) (lf 2751782919)) (node (lf 1548465) (lf 9297996778346138517550) (lf 1548465) (lf 1548465)) (node (lf 14832803997) (lf 882795697723179044) (lf 14832803997) (lf 14832803997))) (node (node (lf 1171471) (lf 3260741) (lf 738672810045767702) (lf 1171471)) (node (lf 1564847) (lf 9297870667660967264284) (lf 1564847) (lf 1564847)) (node (lf 1679437) (lf 8043699252721969889338) (lf 1679437) (lf 1679437)) (node (lf 15369576617) (lf 1157562556744679498) (lf 15369576617) (lf 15369576617))) (node (node (lf 954862087519273106) (lf 3449251) (lf 7748515301152875118618) (lf 954862087519273106)) (node (lf 65424633258007) (lf 8043537107742221467678) (lf 65424633258007) (lf 65424633258007)) (node (lf 16174948553) (lf 17247928353) (lf 16174948553) (lf 16174948553)) (node (lf 1675407238955171892) (lf 6125057697579801018376) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 51131384569883) (lf 7379535378184181071888) (lf 8707745999584586399782) (lf 51131384569883)) (node (lf 16845889723) (lf 7379472340983537303592) (lf 16845889723) (lf 16845889723)) (node (lf 5973385241) (lf 909805195020738574) (lf 5973385241) (lf 5973385241)) (node (lf 1153060609606910172) (lf 7748326142271943819276) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 40134925950983) (lf 3490077) (lf 7748380186566983991310) (lf 40134925950983)) (node (lf 92919941079177) (lf 7822239225953552613400) (lf 92919941079177) (lf 92919941079177)) (node (lf 1459208065542299652) (lf 9297996781644673400884) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 17114587355) (lf 882796795087323174) (lf 17114587355) (lf 17114587355))) (node (node (lf 927837191354318991) (lf 3490125) (lf 9076599807470062682134) (lf 927837191354318991)) (node (lf 11879702673) (lf 8043591149838238384156) (lf 11879702673) (lf 11879702673)) (node (lf 112713566560397) (lf 9150548940839411433544) (lf 112713566560397) (lf 112713566560397)) (node (lf 1639378441600868396) (lf 137447141703713) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 10256777044238889312262) (lf 3539325) (lf 1107970178648277018) (lf 10256777044238889312262)) (node (lf 105015642742935) (lf 9297969747952281223198) (lf 105015642742935) (lf 105015642742935)) (node (lf 1089990970954113170) (lf 1157532865501102088) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 140204444672183) (lf 9224119709167897591816) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 34636696870935) (lf 6862891440528599253016) (lf 1107976775718043686) (lf 34636696870935)) (node (lf 8389107741) (lf 7379517376979811090472) (lf 8389107741) (lf 8389107741)) (node (lf 51133398278219) (lf 738678859641421846) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445881521099733975230) (lf 7453232280287582666764) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 110512261177481) (lf 3506473) (lf 9076680867865308987406) (lf 110512261177481)) (node (lf 1425580) (lf 8043681219631762702360) (lf 1425580) (lf 1425580)) (node (lf 14430101705) (lf 7379535399074901999670) (lf 14430101705) (lf 14430101705)) (node (lf 1056849) (lf 909824992068845618) (lf 1056849) (lf 1056849))) (node (node (lf 7674566190327676371080) (lf 3359067) (lf 9224317875248083648534) (lf 7674566190327676371080)) (node (lf 133603213631667) (lf 9297996768450533867548) (lf 133603213631667) (lf 133603213631667)) (node (lf 1695823) (lf 9150666036628746534988) (lf 1695823) (lf 1695823)) (node (lf 1135037413527748780) (lf 9224002615577585745928) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1253401) (lf 6198808649475800924176) (lf 9076599815166644076580) (lf 1253401)) (node (lf 3825541145) (lf 9150422816960100646942) (lf 3825541145) (lf 3825541145)) (node (lf 14295916741) (lf 693631317086257164) (lf 14295916741) (lf 14295916741)) (node (lf 16712130777) (lf 8707809033486695284744) (lf 16712130777) (lf 16712130777))) (node (node (lf 8191210140627843104918) (lf 7822131139562495524888) (lf 9224317890641246437426) (lf 8191210140627843104918)) (node (lf 4228309039) (lf 8043681228427855724584) (lf 4228309039) (lf 4228309039)) (node (lf 138003542139035) (lf 88520753315862) (lf 138003542139035) (lf 138003542139035)) (node (lf 3260675) (lf 9224254819355742208012) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 872488965) (lf 3244303) (lf 7453160223793056235534) (lf 872488965)) (node (lf 95119098552453) (lf 9297915701458217795608) (lf 8707809069770579001418) (lf 95119098552453)) (node (lf 499769) (lf 7822338316140471222316) (lf 499769) (lf 499769)) (node (lf 6241820749) (lf 1157554856941944858) (lf 6241820749) (lf 6241820749))) (node (node (lf 112710479126669) (lf 3506491) (lf 7453178242589612261398) (lf 112710479126669)) (node (lf 103915460010125) (lf 6198817663272125448220) (lf 103915460010125) (lf 103915460010125)) (node (lf 13490495625) (lf 9150548930943806783542) (lf 13490495625) (lf 13490495625)) (node (lf 1876165) (lf 1157562556342026308) (lf 1876165) (lf 1876165))) (node (node (lf 10537345157) (lf 3457393) (lf 8707610884998695272474) (lf 10537345157)) (node (lf 12148170917) (lf 9372026939125384740892) (lf 12148170917) (lf 12148170917)) (node (lf 7583965261) (lf 9298239996915272777818) (lf 7583965261) (lf 7583965261)) (node (lf 16577880243) (lf 675614718681071624) (lf 16577880243) (lf 16577880243))) (node (node (lf 120407060603027) (lf 7379472327789397770256) (lf 1107975676206415908) (lf 120407060603027)) (node (lf 67623924949019) (lf 8043735266125826129950) (lf 67623924949019) (lf 67623924949019)) (node (lf 135804116164759) (lf 1125988426924900364) (lf 135804116164759) (lf 135804116164759)) (node (lf 1135045111048782010) (lf 6124994649384040972300) (lf 1135045111048782010) (lf 1135045111048782010)))) (node (node (node (lf 1006706695) (lf 3473689) (lf 6125057700878335901710) (lf 1006706695)) (node (lf 100617059377319) (lf 9150368770466037219352) (lf 1108015258625015916) (lf 100617059377319)) (node (lf 1515681) (lf 7822320302841473335342) (lf 1515681) (lf 1515681)) (node (lf 1826911) (lf 1157540563961659428) (lf 1826911) (lf 1826911))) (node (node (lf 43432789811215) (lf 3457353) (lf 7231871356900223533078) (lf 43432789811215)) (node (lf 11745419407) (lf 7379454319987958022172) (lf 11745419407) (lf 11745419407)) (node (lf 59928551710789) (lf 7896161328929044070458) (lf 59928551710789) (lf 59928551710789)) (node (lf 16711753897) (lf 141301337981010) (lf 16711753897) (lf 16711753897))) (node (node (lf 1237015) (lf 3187075) (lf 9224254827052323602458) (lf 1237015)) (node (lf 93694038668630720082395158) (lf 7527046288075924013086) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 50033618231379) (lf 725156514947497992) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827109511223) (lf 7748371176069194350600) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 85837127663781805736280076) (lf 7822338300747308433424) (lf 7748542329347709157414) (lf 85837127663781805736280076)) (node (lf 16845856923) (lf 7379481348182792060968) (lf 16845856923) (lf 16845856923)) (node (lf 103972048106303450790821912) (lf 945844441963970574) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1153060608667254972) (lf 9224065668171392303116) (lf 1153060608667254972) (lf 1153060608667254972)))) (node (node (node (lf 22541666164741) (lf 3195173) (lf 9224119712466432475150) (lf 22541666164741)) (node (lf 101716168335497) (lf 9150404799263056248856) (lf 101716168335497) (lf 101716168335497)) (node (lf 125907840344261) (lf 7896125296833490157620) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967038111) (lf 945847192018108454) (lf 14967038111) (lf 14967038111))) (node (node (lf 44531361898509) (lf 3162451) (lf 8707745990788493377558) (lf 44531361898509)) (node (lf 16174686377) (lf 7527091322972686172188) (lf 16174686377) (lf 16174686377)) (node (lf 114912724033677) (lf 7896161338824648720460) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057823917) (lf 5239505895649074839560) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 118207768879251) (lf 3473791) (lf 7231871364596804927524) (lf 118207768879251)) (node (lf 9076653869361651925158) (lf 8043600158137004769310) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51132995625029) (lf 1062938031873163272) (lf 51132995625029) (lf 51132995625029)) (node (lf 140204310192311) (lf 8707664918298619166728) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 52231030431771) (lf 7895909108658213191704) (lf 8707746006181656166450) (lf 52231030431771)) (node (lf 16980091067) (lf 8043600163634562908200) (lf 16980091067) (lf 16980091067)) (node (lf 52232909905995) (lf 747680010172940310) (lf 52232909905995) (lf 52232909905995)) (node (lf 1056889) (lf 9224119711366920847372) (lf 1056889) (lf 1056889)))) (node (node (node (lf 900812294115631236) (lf 3440941) (lf 9076707889463073259534) (lf 900812294115631236)) (node (lf 59926672416805) (lf 9371846792941266337816) (lf 59926672416805) (lf 59926672416805)) (node (lf 1753294) (lf 9371783759039157452854) (lf 1753294) (lf 1753294)) (node (lf 1827025) (lf 1157554858552557618) (lf 1827025) (lf 1827025))) (node (node (lf 1237139) (lf 3408225) (lf 1107967979625021462) (lf 1237139)) (node (lf 1089973376620331187) (lf 8043681221830785957916) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 12322848423588720623630) (lf 9372062994310682837068) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 17114456239) (lf 6567680476157833232392) (lf 17114456239) (lf 17114456239))) (node (node (lf 10330573028833030774792) (lf 7379400270195359711248) (lf 8707745998485074772004) (lf 10330573028833030774792)) (node (lf 12416639145) (lf 7600959365160463040542) (lf 12416639145) (lf 12416639145)) (node (lf 1761367) (lf 747686058225090572) (lf 1761367) (lf 1761367)) (node (lf 69827377979451) (lf 1062924286635638792) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 270367) (lf 9150296712871999160344) (lf 1107983372787810354) (lf 270367)) (node (lf 8523341871) (lf 9371864816135868874792) (lf 8523341871) (lf 8523341871)) (node (lf 138003676356763) (lf 1125988427595989014) (lf 138003676356763) (lf 138003676356763)) (node (lf 3326211) (lf 9076707888363561631756) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 4630618117) (lf 3408145) (lf 9076473702282449567758) (lf 4630618117)) (node (lf 99517413499013) (lf 7527046284777389129752) (lf 1062960570519355466) (lf 99517413499013)) (node (lf 1056817) (lf 9371864818334892130348) (lf 1056817) (lf 1056817)) (node (lf 6241755165) (lf 1107970179386490906) (lf 6241755165) (lf 6241755165))) (node (node (lf 112711552835717) (lf 3440961) (lf 9076491721079005593622) (lf 112711552835717)) (node (lf 11142112670088899641358) (lf 6862900449926877265948) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1486237360290627659) (lf 9372062982216054931510) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 15369543845) (lf 1157554860163170378) (lf 15369543845) (lf 15369543845))) (node (node (lf 14295441541) (lf 3178869) (lf 7231925402294775332890) (lf 14295441541)) (node (lf 1499191) (lf 6641584558137745408030) (lf 1499191) (lf 1499191)) (node (lf 7583965201) (lf 9372081028500401651824) (lf 7583965201) (lf 7583965201)) (node (lf 1126035163082014898) (lf 6125012661583527231496) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 120409073868947) (lf 7527082309176361648144) (lf 7453286337776762372134) (lf 120409073868947)) (node (lf 12685107379) (lf 9298140884738121613342) (lf 12685107379) (lf 12685107379)) (node (lf 9076798002144061571222) (lf 725164211931660302) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727732084829) (lf 8707538819708075819020) (lf 68727732084829) (lf 68727732084829)))) (node (node (node (lf 2617368583) (lf 3244315) (lf 7748371179367729233934) (lf 2617368583)) (node (lf 12215238823) (lf 7379508360984463310872) (lf 12215238823) (lf 12215238823)) (node (lf 2105505) (lf 8043708253324154880046) (lf 2105505) (lf 2105505)) (node (lf 6376087583) (lf 1107975679092113444) (lf 6376087583) (lf 6376087583))) (node (node (lf 9961593097067841052678) (lf 3195211) (lf 747680009300525078) (lf 9961593097067841052678)) (node (lf 3288703017) (lf 7379472334386467536924) (lf 3288703017) (lf 3288703017)) (node (lf 44535388872717) (lf 9150566947541339553850) (lf 44535388872717) (lf 44535388872717)) (node (lf 136354744303784) (lf 1157562557281550418) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 30238247673863) (lf 3309947) (lf 9076707896060143026202) (lf 30238247673863)) (node (lf 101717107957911) (lf 7600842271570151194654) (lf 101717107957911) (lf 101717107957911)) (node (lf 185823505596499) (lf 725162012505718792) (lf 185823505596499) (lf 185823505596499)) (node (lf 8523800663) (lf 9224110701968642834440) (lf 8523800663) (lf 8523800663))) (node (node (lf 14832345243) (lf 9371864802941729341456) (lf 9224281855247157641254) (lf 14832345243)) (node (lf 4094124077) (lf 6715425583125804515368) (lf 4094124077) (lf 4094124077)) (node (lf 14564384921) (lf 88520216444942) (lf 14564384921) (lf 14564384921)) (node (lf 14093889002893577470046) (lf 7453223273088327909388) (lf 14093889002893577470046) (lf 14093889002893577470046)))) (node (node (node (lf 40133852274697) (lf 3326245) (lf 8707664921597154050062) (lf 40133852274697)) (node (lf 101716168319113) (lf 7527109335172172431384) (lf 101716168319113) (lf 101716168319113)) (node (lf 125908377247941) (lf 9371864822732938641460) (lf 125908377247941) (lf 125908377247941)) (node (lf 778333) (lf 141298385190950) (lf 778333) (lf 778333))) (node (node (lf 44533509398537) (lf 3293523) (lf 7748542320551616135190) (lf 44533509398537)) (node (lf 1378133375436881971) (lf 7379535384781250838556) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 130305886822541) (lf 9298113888429124780108) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127590605) (lf 6124949611188743929864) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 118208171532435) (lf 5829855753602429288464) (lf 747687705881919524) (lf 118208171532435)) (node (lf 9076653868811560468630) (lf 9371765731446508404766) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12544200349672429731908) (lf 1107974028146950152) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1144050661371592886) (lf 8707745983091911983112) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 86441664369572614550798358) (lf 6346391613663047041048) (lf 7748542335944778924082) (lf 86441664369572614550798358)) (node (lf 12684992669) (lf 7600896320263237877800) (lf 12684992669) (lf 12684992669)) (node (lf 50033349713947) (lf 882794047717539862) (lf 50033349713947) (lf 50033349713947)) (node (lf 2105593) (lf 8707664920497642422284) (lf 2105593) (lf 2105593)))) (node (node (node (lf 15944059559941) (lf 3359023) (lf 9076743918260092289038) (lf 15944059559941)) (node (lf 11068532865974057410572) (lf 7822347312344609701912) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 1477229061658451976) (lf 9150485880549023481910) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 1810641) (lf 1125997774183022642) (lf 1810641) (lf 1810641))) (node (node (lf 10403111059) (lf 3514795) (lf 6567779565245240213530) (lf 10403111059)) (node (lf 1482805) (lf 8043699236229295472668) (lf 1482805) (lf 1482805)) (node (lf 1712335) (lf 8043744303011894837332) (lf 1712335) (lf 1712335)) (node (lf 139654084542638) (lf 8707502788712033533960) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 32437673631771) (lf 6198817656675055681552) (lf 7748542328248197529636) (lf 32437673631771)) (node (lf 12416622745) (lf 9150485867354883948574) (lf 12416622745) (lf 12416622745)) (node (lf 65426781003799) (lf 882794047046451212) (lf 65426781003799) (lf 65426781003799)) (node (lf 1702429936701104186) (lf 1125974681821544456) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 1319071) (lf 6420223625954293252120) (lf 909834884653596740) (lf 1319071)) (node (lf 12819325087) (lf 8043744278822639026216) (lf 12819325087) (lf 12819325087)) (node (lf 138003407790235) (lf 1157515274522755098) (lf 138003407790235) (lf 138003407790235)) (node (lf 3482023) (lf 9076743917160580661260) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 11074084997) (lf 3522833) (lf 6567734522651896659982) (lf 11074084997)) (node (lf 1026919682362613892) (lf 6715398552731947221016) (lf 1126010965705261130) (lf 1026919682362613892)) (node (lf 1564849) (lf 9372026947921477763116) (lf 1564849) (lf 1564849)) (node (lf 16980353243) (lf 747687708901818404) (lf 16980353243) (lf 16980353243))) (node (node (lf 918828891648401540) (lf 3547567) (lf 7231862349700968775702) (lf 918828891648401540)) (node (lf 11879702695) (lf 7895918118056491204636) (lf 11879702695) (lf 11879702695)) (node (lf 120410416455883) (lf 8043681238323460374586) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175112393) (lf 1157560357721391178) (lf 16175112393) (lf 16175112393))) (node (node (lf 14295670941) (lf 3252619) (lf 801725403852324890) (lf 14295670941)) (node (lf 34638307680295) (lf 7527028273677414498334) (lf 34638307680295) (lf 34638307680295)) (node (lf 14027448465) (lf 88520753422358) (lf 14027448465) (lf 14027448465)) (node (lf 68727329169461) (lf 8707556831907562078216) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 981886983818403986) (lf 7527091316375616405520) (lf 9076599816266155704358) (lf 981886983818403986)) (node (lf 16845873339) (lf 9372026940224896368670) (lf 16845873339) (lf 16845873339)) (node (lf 8120901719) (lf 1157516373229092878) (lf 8120901719) (lf 8120901719)) (node (lf 68727329366077) (lf 6125012663782550487052) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 22541129293831) (lf 3375389) (lf 9224110705267177717774) (lf 22541129293831)) (node (lf 10920724719606218145800) (lf 6863008534118911098904) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 42336097181701) (lf 8855256909476329340980) (lf 42336097181701) (lf 42336097181701)) (node (lf 6375989279) (lf 801732003941990438) (lf 6375989279) (lf 6375989279))) (node (node (lf 113811198828687) (lf 3342667) (lf 7453286328980669349910) (lf 113811198828687)) (node (lf 7583703081) (lf 6715398554930970476572) (lf 7583703081) (lf 7583703081)) (node (lf 100344827939109294114947084) (lf 9372026955618059157562) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930605) (lf 1126029660020228204) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 47832447049751) (lf 3416479) (lf 9224317877447106904090) (lf 47832447049751)) (node (lf 105015642841239) (lf 9297942726354516951070) (lf 105015642841239) (lf 105015642841239)) (node (lf 133605092909203) (lf 747686057956655112) (lf 133605092909203) (lf 133605092909203)) (node (lf 140204444672243) (lf 7748380183268449107976) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 14832607389) (lf 9372080975723843518480) (lf 9224317884044176670758) (lf 14832607389)) (node (lf 4094074909) (lf 7896017203845363302440) (lf 4094074909) (lf 4094074909)) (node (lf 16711885001) (lf 1125988427059118094) (lf 16711885001) (lf 16711885001)) (node (lf 14093889002893308837950) (lf 9076536751577721241612) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 79791760605869319544422404) (lf 3260711) (lf 7453367389375915655182) (lf 79791760605869319544422404)) (node (lf 6789194545579406164104) (lf 9297996766251510611992) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 954875284611965060) (lf 9298140896832749518900) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 761937) (lf 1157562554328760358) (lf 761937) (lf 761937))) (node (node (lf 79724190736521) (lf 3359063) (lf 9224281846451064619030) (lf 79724190736521)) (node (lf 102816619602099) (lf 7896044218846057807900) (lf 102816619602099) (lf 102816619602099)) (node (lf 8707800064226900869260) (lf 8855419052257054507084) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135039063399366860) (lf 7748263089678137262088) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 963857191877664914) (lf 7379382255796850196496) (lf 7453286336677250744356) (lf 963857191877664914)) (node (lf 3825655833) (lf 7822257243650597011486) (lf 3825655833) (lf 3825655833)) (node (lf 119311307530437) (lf 725157614727577612) (lf 119311307530437) (lf 119311307530437)) (node (lf 66528440393785) (lf 7748542312855034740744) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 122606218076303) (lf 6862900447727854010392) (lf 9224281861844227407922) (lf 122606218076303)) (node (lf 4228341815) (lf 7527172394363048755240) (lf 4228341815) (lf 4228341815)) (node (lf 104576584825608357357895706) (lf 945844442500841494) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195139) (lf 7453367388276404027404) (lf 3195139) (lf 3195139)))) (node (node (node (lf 42334217707533) (lf 3277107) (lf 9224434964440348983310) (lf 42334217707533)) (node (lf 11879686285) (lf 9298086838244058185752) (lf 11879686285) (lf 11879686285)) (node (lf 1646789) (lf 8043699250522946633782) (lf 1646789) (lf 1646789)) (node (lf 2105561) (lf 945863684692525124) (lf 2105561) (lf 2105561))) (node (node (lf 14161240211) (lf 3244397) (lf 8707601877799440515098) (lf 14161240211)) (node (lf 64325524299827) (lf 8043708243428550230044) (lf 64325524299827) (lf 64325524299827)) (node (lf 13893197967) (lf 9298140914424935563348) (lf 13893197967) (lf 13893197967)) (node (lf 1657395039200477232) (lf 5682272789415183171592) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 1270046982769180699) (lf 7379409277394614468624) (lf 9224281854147646013476) (lf 1270046982769180699)) (node (lf 16711622809) (lf 8043699237328807100446) (lf 16711622809) (lf 16711622809)) (node (lf 12618104422856315822102) (lf 945844441829752844) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 139105067229403) (lf 6124958620587021942796) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 1351717) (lf 7379454317788934766616) (lf 945863681672626244) (lf 1351717)) (node (lf 17114325175) (lf 7527082324569524437036) (lf 17114325175) (lf 17114325175)) (node (lf 9224371956933029609626) (lf 882794047985975322) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178761) (lf 9224434963340837355532) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 1204357) (lf 3293453) (lf 6124994650483552600078) (lf 1204357)) (node (lf 1315079681179164676) (lf 8043537104443686584344) (lf 1107993268392460356) (lf 1315079681179164676)) (node (lf 516157) (lf 7822320301741961707564) (lf 516157) (lf 516157)) (node (lf 6241869901) (lf 1157540563290570778) (lf 6241869901) (lf 6241869901))) (node (node (lf 9887797121271134789636) (lf 3359031) (lf 6125012669280108625942) (lf 9887797121271134789636)) (node (lf 12684992653) (lf 9298140881439586730008) (lf 12684992653) (lf 12684992653)) (node (lf 14564270217) (lf 8043735279319965663286) (lf 14564270217) (lf 14564270217)) (node (lf 1990885) (lf 141300398456900) (lf 1990885) (lf 1990885))) (node (node (lf 12147990675) (lf 3375473) (lf 7231871359099246788634) (lf 12147990675)) (node (lf 11363716799950966136868) (lf 9150566931048665137180) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 7583965263) (lf 9298276023513268551766) (lf 7583965263) (lf 7583965263)) (node (lf 16175177937) (lf 7453160220494521352200) (lf 16175177937) (lf 16175177937))) (node (node (lf 102815008792731) (lf 9297870661063897497616) (lf 1062939679798427684) (lf 102815008792731)) (node (lf 34638576115739) (lf 9150512888952648220702) (lf 34638576115739) (lf 34638576115739)) (node (lf 122609976631447) (lf 141296640360460) (lf 122609976631447) (lf 122609976631447)) (node (lf 1144052860663513306) (lf 8707502790911056789516) (lf 1144052860663513306) (lf 1144052860663513306)))) (node (node (node (lf 1351813) (lf 3375385) (lf 693632415725469710) (lf 1351813)) (node (lf 3691372583) (lf 7822203197156533583896) (lf 1108000964973854802) (lf 3691372583)) (node (lf 1548449) (lf 9371783754641110941742) (lf 1548449) (lf 1548449)) (node (lf 16980353229) (lf 1157532867380150308) (lf 16980353229) (lf 16980353229))) (node (node (lf 17043571204103) (lf 3293509) (lf 9076536757075279380502) (lf 17043571204103)) (node (lf 1433743) (lf 9371657643955939688476) (lf 1433743) (lf 1433743)) (node (lf 44535388921925) (lf 9298077849736501100602) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712081609) (lf 1157554860700041298) (lf 16712081609) (lf 16712081609))) (node (node (lf 954862087250788484) (lf 3473785) (lf 8707745992987516633114) (lf 954862087250788484)) (node (lf 34638307581975) (lf 9150341752166807830558) (lf 34638307581975) (lf 34638307581975)) (node (lf 14027399313) (lf 141303753916449) (lf 14027399313) (lf 14027399313)) (node (lf 2023543) (lf 6567779555349635563528) (lf 2023543) (lf 2023543))) (node (node (lf 10478020867438799962124) (lf 7527109330774125920272) (lf 882796794214907942) (lf 10478020867438799962124)) (node (lf 12550824091) (lf 7600833269868454576168) (lf 12550824091) (lf 12550824091)) (node (lf 8120901705) (lf 909815644944941070) (lf 8120901705) (lf 8120901705)) (node (lf 1153060609606910140) (lf 8707556834106585333772) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 13745036271621) (lf 3359007) (lf 8707610878401625505806) (lf 13745036271621)) (node (lf 11342766245) (lf 7896026202248525037592) (lf 11342766245) (lf 11342766245)) (node (lf 1459212463588810756) (lf 7822320306140008218676) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 14967070879) (lf 1157532867514368038) (lf 14967070879) (lf 14967070879))) (node (node (lf 113261375897743) (lf 3359055) (lf 9224173760060007530518) (lf 113261375897743)) (node (lf 11879686313) (lf 9297969746852769595420) (lf 11879686313) (lf 11879686313)) (node (lf 130306960629963) (lf 9372026963314640552008) (lf 130306960629963) (lf 130306960629963)) (node (lf 1639371844329504812) (lf 137447611514996) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 10256777044239291965446) (lf 3359103) (lf 1125984577426194458) (lf 10256777044239291965446)) (node (lf 135802505322663) (lf 6863008537417445982238) (lf 135802505322663) (lf 135802505322663)) (node (lf 1744981) (lf 909815644542287880) (lf 1744981) (lf 1744981)) (node (lf 136905775308983) (lf 7231925392399170682888) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 52228882915351) (lf 7379400274593406222360) (lf 1125991174495961126) (lf 52228882915351)) (node (lf 12685107381) (lf 7600878305864728363048) (lf 12685107381) (lf 12685107381)) (node (lf 67626206978131) (lf 1157515274254319638) (lf 67626206978131) (lf 67626206978131)) (node (lf 2105473) (lf 7748380185467472363532) (lf 2105473) (lf 2105473)))) (node (node (node (lf 110512261243017) (lf 3522857) (lf 7748542316153569624078) (lf 110512261243017)) (node (lf 1523884) (lf 8855337958876459368472) (lf 1523884) (lf 1523884)) (node (lf 14362984648) (lf 7896044233139708969014) (lf 14362984648) (lf 14362984648)) (node (lf 106390194915959185433296928) (lf 1157536166854606898) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 7674638256168252850316) (lf 3391835) (lf 1062931983217033238) (lf 7674638256168252850316)) (node (lf 133602945163411) (lf 9371783744745506291740) (lf 133602945163411) (lf 133602945163411)) (node (lf 44535523139599) (lf 9298239989218691383372) (lf 44535523139599) (lf 44535523139599)) (node (lf 17114734799) (lf 5534662808028219293704) (lf 17114734799) (lf 17114734799))) (node (node (lf 10330428900450345598984) (lf 6641530507245635469328) (lf 9224173767756588924964) (lf 10330428900450345598984)) (node (lf 8120639529) (lf 9297996769550045495326) (lf 8120639529) (lf 8120639529)) (node (lf 14564368581) (lf 1157509776025010188) (lf 14564368581) (lf 14564368581)) (node (lf 1153058410315055288) (lf 945830696323792904) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 8191210140627843104910) (lf 7895918115857467949080) (lf 1062947376379822130) (lf 8191210140627843104910)) (node (lf 4228309023) (lf 9150485872852442087464) (lf 4228309023) (lf 4228309023)) (node (lf 122610245066955) (lf 82472030076950) (lf 122610245066955) (lf 122610245066955)) (node (lf 3285391) (lf 7748542315054057996300) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 2483101701) (lf 3260687) (lf 7748308128972945932302) (lf 2483101701)) (node (lf 125905692598437) (lf 9371702677753190219800) (lf 945866980207509578) (lf 125905692598437)) (node (lf 499761) (lf 8043699245025388494892) (lf 499761) (lf 499761)) (node (lf 8389369941) (lf 88521021751322) (lf 8389369941) (lf 8389369941))) (node (node (lf 112711552868493) (lf 3350935) (lf 7748326147769501958166) (lf 112711552868493)) (node (lf 130303739076749) (lf 6346391615862070296604) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 9298140897932261146678) (lf 1663051) (lf 1663051)) (node (lf 1876133) (lf 945866983227408458) (lf 1876133) (lf 1876133))) (node (node (lf 12147990681) (lf 3482023) (lf 747682208323780634) (lf 12147990681)) (node (lf 12416622757) (lf 9372080982320913285148) (lf 12416622757) (lf 12416622757)) (node (lf 5436448785) (lf 9372026973210245202010) (lf 5436448785) (lf 5436448785)) (node (lf 16846315731) (lf 9076473698983914684424) (lf 16846315731) (lf 16846315731))) (node (node (lf 120409073885339) (lf 8043555114444149587984) (lf 1125990074984333348) (lf 120409073885339)) (node (lf 11585104751533025091634) (lf 8043744273325080887326) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 16577716439) (lf 1157562552583929868) (lf 16577716439) (lf 16577716439)) (node (lf 1144052310303523002) (lf 7231799293808627335180) (lf 1144052310303523002) (lf 1144052310303523002)))) (node (node (node (lf 1543577607) (lf 3490073) (lf 6567779558648170446862) (lf 1543577607)) (node (lf 100067236446375) (lf 9297942723055982067736) (lf 1126029657402933356) (lf 100067236446375)) (node (lf 2105529) (lf 7896107279136445759534) (lf 2105529) (lf 2105529)) (node (lf 6376087639) (lf 1062939682818326564) (lf 6376087639) (lf 6376087639))) (node (node (lf 43433863553039) (lf 3490121) (lf 7453232285785140805654) (lf 43433863553039)) (node (lf 3288719405) (lf 7600815248872875294748) (lf 3288719405) (lf 3288719405)) (node (lf 42336231399437) (lf 8043735281518988918842) (lf 42336231399437) (lf 42336231399437)) (node (lf 136355549839560) (lf 1108000967859552338) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 17044108140551) (lf 3219847) (lf 7748542322750639390746) (lf 17044108140551)) (node (lf 93696104730989123407855638) (lf 8043555122140730982430) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1522266157846528083) (lf 1157502079175065608) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 8121147479) (lf 8707601867903835865096) (lf 8121147479) (lf 8121147479))) (node (node (lf 10478164998020239958028) (lf 7896125277042280857616) (lf 8707773021182350671910) (lf 10478164998020239958028)) (node (lf 9224227824150620029082) (lf 7600842277067709333544) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564384981) (lf 1157540562485264398) (lf 14564384981) (lf 14564384981)) (node (lf 2089087) (lf 6125057699778824273932) (lf 2089087) (lf 2089087)))) (node (node (node (lf 40133852209157) (lf 3227941) (lf 7231925395697705566222) (lf 40133852209157)) (node (lf 12416524455) (lf 9297978751853001097240) (lf 12416524455) (lf 12416524455)) (node (lf 112713432342661) (lf 8855355988668131672116) (lf 112713432342661) (lf 112713432342661)) (node (lf 17114587343) (lf 1157540564095877158) (lf 17114587343) (lf 17114587343))) (node (node (lf 26939175854089) (lf 3195219) (lf 882787998121885718) (lf 26939175854089)) (node (lf 16174686353) (lf 7896026204447548293148) (lf 16174686353) (lf 16174686353)) (node (lf 130306155323533) (lf 8043735291414593568844) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091597) (lf 5534653800828964536328) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 100615985504407) (lf 3506559) (lf 7453232293481722200100) (lf 100615985504407)) (node (lf 9076653869361651925142) (lf 8855256897381701435422) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327672045651) (lf 1157554855733985288) (lf 64327672045651) (lf 64327672045651)) (node (lf 1144050661371822294) (lf 9076599799773481287688) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 34636696838159) (lf 8043483061248158040088) (lf 882803391284674610) (lf 34636696838159)) (node (lf 12685058221) (lf 9150404808059149271080) (lf 12685058221) (lf 12685058221)) (node (lf 67626341195859) (lf 1157516373765963798) (lf 67626341195859) (lf 67626341195859)) (node (lf 1056881) (lf 7231925394598193938444) (lf 1056881) (lf 1056881)))) (node (node (node (lf 900812294652502148) (lf 3457325) (lf 9224281842053018107918) (lf 900812294652502148)) (node (lf 59927477723173) (lf 7822338305145354944536) (lf 59927477723173) (lf 59927477723173)) (node (lf 1646665) (lf 7822320307239519846454) (lf 1646665) (lf 1646665)) (node (lf 2105567) (lf 97867340349490) (lf 2105567) (lf 2105567))) (node (node (lf 1269907) (lf 3440993) (lf 1125982378402938902) (lf 1269907)) (node (lf 1089971177462849682) (lf 9150485866255372320796) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1504253957957607438) (lf 9372081008709192351820) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 17047617742) (lf 7231763262812585050120) (lf 17047617742) (lf 17047617742))) (node (node (lf 10268893321) (lf 7526974222785304559632) (lf 882795694703280164) (lf 10268893321)) (node (lf 12416639129) (lf 7822320294045380313118) (lf 12416639129) (lf 12416639129)) (node (lf 48934106587159) (lf 1157516373094875148) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727731871803) (lf 9076861008551869251592) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 270365) (lf 9297870665461944008728) (lf 9224480020227832070194) (lf 270365)) (node (lf 8523341855) (lf 7822347321140702724136) (lf 8523341855) (lf 8523341855)) (node (lf 138003407855819) (lf 1157562553255018518) (lf 138003407855819) (lf 138003407855819)) (node (lf 3350935) (lf 9224281840953506480140) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 4630814725) (lf 3440913) (lf 9224047654872394416142) (lf 4630814725)) (node (lf 125906229502117) (lf 7600833261072361553944) (lf 9076861044835752968266) (lf 125906229502117)) (node (lf 96718788214909369626001440) (lf 8043735273822407524396) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369885) (lf 1157560354500165658) (lf 8389369885) (lf 8389369885))) (node (node (lf 112711552966797) (lf 3473729) (lf 9224065673668950442006) (lf 112711552966797)) (node (lf 1360121175547961358) (lf 7379409283991684235292) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 181424653697099) (lf 9372080996614564446262) (lf 181424653697099) (lf 181424653697099)) (node (lf 974887) (lf 111061479882826) (lf 974887) (lf 974887))) (node (node (lf 14295670937) (lf 3228021) (lf 7453286331179692605466) (lf 14295670937)) (node (lf 31339772796967) (lf 6715371534432717832222) (lf 31339772796967) (lf 31339772796967)) (node (lf 14027448525) (lf 9372081032898448162936) (lf 14027448525) (lf 14027448525)) (node (lf 68727597867093) (lf 7231817306008113594376) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 837756402579759250) (lf 8043591143241168617488) (lf 7748434242956652068902) (lf 837756402579759250)) (node (lf 103916399648923) (lf 9371927861033094037534) (lf 103916399648923) (lf 103916399648923)) (node (lf 1777753) (lf 738678859104550926) (lf 1777753) (lf 1777753)) (node (lf 68727732019293) (lf 675616917704327180) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 2617434119) (lf 3277083) (lf 8707601871202370748430) (lf 2617434119)) (node (lf 1384489) (lf 7600869289869380583448) (lf 1384489) (lf 1384489)) (node (lf 9445588753034933305504) (lf 9372080992216517935150) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523604055) (lf 1157560355171254308) (lf 8523604055) (lf 8523604055))) (node (node (lf 9961593105863934074886) (lf 3244363) (lf 9076545764274534137878) (lf 9961593105863934074886)) (node (lf 3288702993) (lf 7527046286976412385308) (lf 3288702993) (lf 3288702993)) (node (lf 51132458639373) (lf 9298140900131284402234) (lf 51132458639373) (lf 51132458639373)) (node (lf 136355549610152) (lf 129753177555052) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 47830433718279) (lf 3342715) (lf 8707809043382299934746) (lf 47830433718279)) (node (lf 135802102669491) (lf 8043564129339985739806) (lf 135802102669491) (lf 135802102669491)) (node (lf 120410953392339) (lf 1157507576733286408) (lf 120410953392339) (lf 120410953392339)) (node (lf 8523800631) (lf 6567788562548890320904) (lf 8523800631) (lf 8523800631))) (node (node (lf 121506572230797) (lf 8043708236831480463376) (lf 8707809049979369701414) (lf 121506572230797)) (node (lf 4094124061) (lf 7379508369780556333096) (lf 4094124061) (lf 4094124061)) (node (lf 14564368585) (lf 141296774578190) (lf 14564368585) (lf 14564368585)) (node (lf 14093889002893577470014) (lf 7748371178268217606156) (lf 14093889002893577470014) (lf 14093889002893577470014)))) (node (node (node (lf 40134926016521) (lf 3162407) (lf 801718806782558222) (lf 40134926016521)) (node (lf 12416524453) (lf 7600896311467144855576) (lf 12416524453) (lf 12416524453)) (node (lf 117111747289221) (lf 7896161325630509187124) (lf 117111747289221) (lf 117111747289221)) (node (lf 778329) (lf 1107976778603741222) (lf 778329) (lf 778329))) (node (node (lf 82209907429036952849072140) (lf 3342675) (lf 8707773012386257649686) (lf 82209907429036952849072140)) (node (lf 168228903354419) (lf 7527109337371195686940) (lf 168228903354419) (lf 168228903354419)) (node (lf 130306960629901) (lf 9371900864724097204300) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127590573) (lf 6567671468958578475016) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 118209782145171) (lf 6198790635077291409424) (lf 9076545771971115532324) (lf 118209782145171)) (node (lf 1515577) (lf 7379535385880762466334) (lf 1515577) (lf 1515577)) (node (lf 12544308438262711230546) (lf 1157560353292206088) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1144050111280234678) (lf 882780301540491272) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 86441664369572614550798350) (lf 6420178589958019465240) (lf 8707773027779420438578) (lf 86441664369572614550798350)) (node (lf 16980091053) (lf 7822257249148155150376) (lf 16980091053) (lf 16980091053)) (node (lf 67626072694811) (lf 1157532866440626198) (lf 67626072694811) (lf 67626072694811)) (node (lf 2105585) (lf 801717707270930444) (lf 2105585) (lf 2105585)))) (node (node (node (lf 42332338626565) (lf 3162419) (lf 9224317870850037137422) (lf 42332338626565)) (node (lf 11068532865973856010252) (lf 7896134288639582126104) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 12101460473106039078920) (lf 9371846809433940754486) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2105565) (lf 1157562555134066738) (lf 2105565) (lf 2105565))) (node (node (lf 12013723795) (lf 3539297) (lf 7231862351899992031258) (lf 12013723795)) (node (lf 31339638579237) (lf 8855355975473992138780) (lf 31339638579237) (lf 31339638579237)) (node (lf 14966972619) (lf 9150548947436481200212) (lf 14966972619) (lf 14966972619)) (node (lf 17047339182) (lf 639585921662042120) (lf 17047339182) (lf 17047339182))) (node (node (lf 50029859676187) (lf 6346391609265000529936) (lf 8707773020082839044132) (lf 50029859676187)) (node (lf 16711622837) (lf 9298059819944828796958) (lf 16711622837) (lf 16711622837)) (node (lf 65427317907479) (lf 1157532865769537548) (lf 65427317907479) (lf 65427317907479)) (node (lf 1702428837122097210) (lf 9224479997138087886856) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 1319069) (lf 6641584554839210524696) (lf 9076707919149887209540) (lf 1319069)) (node (lf 17114325179) (lf 9150548923247225389096) (lf 17114325179) (lf 17114325179)) (node (lf 9224371956933029675210) (lf 747686059164614682) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3514795) (lf 9224317869750525509644) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 13221568645) (lf 3162391) (lf 7231817309306648477710) (lf 13221568645)) (node (lf 1026919682631049348) (lf 6862972505321892069400) (lf 9224480033421971603530) (lf 1026919682631049348)) (node (lf 1564833) (lf 9372080991117006307372) (lf 1564833) (lf 1564833)) (node (lf 14832853149) (lf 1157516374705487908) (lf 14832853149) (lf 14832853149))) (node (node (lf 918828892453732493) (lf 3178821) (lf 7453223278585886048278) (lf 918828892453732493)) (node (lf 12819226791) (lf 8043492070646436053020) (lf 12819226791) (lf 12819226791)) (node (lf 13826097355) (lf 9150485882748046737466) (lf 13826097355) (lf 13826097355)) (node (lf 16175112361) (lf 1126010965704917025) (lf 16175112361) (lf 16175112361))) (node (node (lf 14295670917) (lf 3375481) (lf 9076599809669085937690) (lf 14295670917)) (node (lf 34638307680279) (lf 7600815249972386922526) (lf 34638307680279) (lf 34638307680279)) (node (lf 14027432137) (lf 88521021857818) (lf 14027432137) (lf 14027432137)) (node (lf 1675407239156768852) (lf 693629117190586376) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 981886983952621714) (lf 7896026197850478526480) (lf 9224173768856100552742) (lf 981886983952621714)) (node (lf 12819325107) (lf 9298275992726942973982) (lf 12819325107) (lf 12819325107)) (node (lf 5973401625) (lf 801729253887852558) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672658288700) (lf 6567734521552385032204) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 40133315338247) (lf 3391773) (lf 6567788565847425204238) (lf 40133315338247)) (node (lf 10920724719606218129416) (lf 7379517368183718068248) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 46734412128261) (lf 9297978767246163886132) (lf 46734412128261) (lf 46734412128261)) (node (lf 8523603999) (lf 1157522971909570598) (lf 8523603999) (lf 8523603999))) (node (node (lf 95668115996815) (lf 3375437) (lf 7748434234160559046678) (lf 95668115996815)) (node (lf 7583703057) (lf 6862972507520915324956) (lf 7583703057) (lf 7583703057)) (node (lf 100344827939109294114897932) (lf 9298276008120105762874) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722466349) (lf 1157562559026380908) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10256632915856673923078) (lf 3441021) (lf 1062934182240288794) (lf 10256632915856673923078)) (node (lf 100617327796375) (lf 6862999530218191224862) (lf 100617327796375) (lf 100617327796375)) (node (lf 981902380739747986) (lf 1157516372826439688) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 136905775538391) (lf 8707610875103090622472) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 8117414157133615939724) (lf 5829873772398985314328) (lf 1062940779310055462) (lf 8117414157133615939724)) (node (lf 8389107765) (lf 8043591156435308150824) (lf 8389107765) (lf 8389107765)) (node (lf 14564270233) (lf 1157562552718147598) (lf 14564270233) (lf 14564270233)) (node (lf 17114816759) (lf 9224110704167666089996) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 110510650499205) (lf 3309863) (lf 7748515294555805351950) (lf 110510650499205)) (node (lf 12550791341) (lf 7600959361861928157208) (lf 12550791341) (lf 12550791341)) (node (lf 1026932878649892996) (lf 9372026952319524274228) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1056861) (lf 882803388063301665) (lf 1056861) (lf 1056861))) (node (node (lf 114908697043081) (lf 3424599) (lf 8707809041183276679190) (lf 114908697043081)) (node (lf 133602945179827) (lf 8043618171436002656284) (lf 133602945179827) (lf 133602945179827)) (node (lf 8707854109071898132620) (lf 9150566957436944203852) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135039063399366828) (lf 8707493781512778776584) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 963870386017198226) (lf 7526956208386795044880) (lf 7748434241857140441124) (lf 963870386017198226)) (node (lf 8120639543) (lf 7896044219945569435678) (lf 8120639543) (lf 8120639543)) (node (lf 14564368595) (lf 1157503178955145228) (lf 14564368595) (lf 14564368595)) (node (lf 113643749955258445950812216) (lf 909801899304763400) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 105014031999119) (lf 7379409281792660979736) (lf 8707809056576439468082) (lf 105014031999119)) (node (lf 4228341807) (lf 7600959370658021179432) (lf 4228341807) (lf 4228341807)) (node (lf 138003542139091) (lf 1062938032812687382) (lf 138003542139091) (lf 138003542139091)) (node (lf 3219847) (lf 7748515293456293724172) (lf 3219847) (lf 3219847)))) (node (node (node (lf 42333143932933) (lf 3309875) (lf 1107963581578510350) (lf 42333143932933)) (node (lf 15906250925) (lf 9371873814539030609944) (lf 15906250925) (lf 15906250925)) (node (lf 13490495625) (lf 9150503894947532996662) (lf 13490495625) (lf 13490495625)) (node (lf 1777825) (lf 1157540566109143108) (lf 1777825) (lf 1777825))) (node (node (lf 14161436819) (lf 3260781) (lf 738675009069023258) (lf 14161436819)) (node (lf 64324987412517) (lf 7896161312436369653788) (lf 64324987412517) (lf 64324987412517)) (node (lf 1827023) (lf 9372026969911710318676) (lf 1827023) (lf 1827023)) (node (lf 13577380161132188794928) (lf 6051207670890045292552) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 1270064574955225115) (lf 7526983229984559317008) (lf 8707809048879858073636) (lf 1270064574955225115)) (node (lf 9150418326558640242840) (lf 9298077834343338311710) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564384979) (lf 1157540562351046668) (lf 14564384979) (lf 14564384979)) (node (lf 139105067229371) (lf 6567680478356856487948) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 29140078370853) (lf 7527028270378879615000) (lf 9076743947946906239044) (lf 29140078370853)) (node (lf 12819226783) (lf 9371765739143089799212) (lf 12819226783) (lf 12819226783)) (node (lf 9224362949183415074970) (lf 1157532866709061658) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211529) (lf 1107962482066882572) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 1196164) (lf 3162383) (lf 6567716508253387145230) (lf 1196164)) (node (lf 1315079681447600132) (lf 8855193843688383250456) (lf 1126007667170377796) (lf 1315079681447600132)) (node (lf 516153) (lf 7896107278036934131756) (lf 516153) (lf 516153)) (node (lf 8389369947) (lf 1062934181702803482) (lf 8389369947) (lf 8389369947))) (node (node (lf 95117487743109) (lf 3522871) (lf 6567734527049943171094) (lf 95117487743109)) (node (lf 15906349229) (lf 9372026936926361485336) (lf 15906349229) (lf 15906349229)) (node (lf 1646729) (lf 9371900852629469298742) (lf 1646729) (lf 1646729)) (node (lf 1982692) (lf 1157560357318737988) (lf 1982692) (lf 1982692))) (node (node (lf 14295474323) (lf 3408241) (lf 7453232287984164061210) (lf 14295474323)) (node (lf 12416622771) (lf 9298140883638609985564) (lf 12416622771) (lf 12416622771)) (node (lf 5436465169) (lf 9372081014206750490710) (lf 5436465169) (lf 5436465169)) (node (lf 16846348531) (lf 7748308125674411048968) (lf 16846348531) (lf 16846348531))) (node (node (lf 120407194837147) (lf 6715371526736136437776) (lf 9076861023945032040484) (lf 120407194837147)) (node (lf 67624193450035) (lf 9298086841542593069086) (lf 67624193450035) (lf 67624193450035)) (node (lf 16577650899) (lf 1107974028415385612) (lf 16577650899) (lf 16577650899)) (node (lf 1144052860663513274) (lf 639588120685297676) (lf 1144052860663513274) (lf 1144052860663513274)))) (node (node (node (lf 1613957) (lf 3408153) (lf 9076491716680959082510) (lf 1613957)) (node (lf 3691307015) (lf 7895990173451506008088) (lf 1126015363751772242) (lf 3691307015)) (node (lf 2105533) (lf 7527172397661583638574) (lf 2105533) (lf 2105533)) (node (lf 14832738461) (lf 909817295487451172) (lf 14832738461) (lf 14832738461))) (node (node (lf 25839664226311) (lf 3342661) (lf 9224110709665224228886) (lf 25839664226311)) (node (lf 105015105872015) (lf 6420223628153316507676) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928820162635) (lf 9371864826031473524794) (lf 59928820162635) (lf 59928820162635)) (node (lf 16712081577) (lf 115459526393938) (lf 16712081577) (lf 16712081577))) (node (node (lf 954862087519223940) (lf 3506553) (lf 882790197145141274) (lf 954862087519223940)) (node (lf 65425170161687) (lf 6862963501421172195358) (lf 65425170161687) (lf 65425170161687)) (node (lf 16174948497) (lf 141304022384673) (lf 16174948497) (lf 16174948497)) (node (lf 8523817079) (lf 7231862342004387381256) (lf 8523817079) (lf 8523817079))) (node (node (lf 10478164982626875817996) (lf 8043618164838932889616) (lf 9076680881059448520742) (lf 10478164982626875817996)) (node (lf 16845856947) (lf 6641611585233067819048) (lf 16845856947) (lf 16845856947)) (node (lf 5973286937) (lf 909805198712061966) (lf 5973286937) (lf 5973286937)) (node (lf 1153060609606779068) (lf 693631316213841932) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 22541129293829) (lf 3490079) (lf 747675611254013966) (lf 22541129293829)) (node (lf 97318121824393) (lf 8043600154838469885976) (lf 97318121824393) (lf 97318121824393)) (node (lf 1459212463857246212) (lf 7896107282434980642868) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 14967038159) (lf 909818394999078950) (lf 14967038159) (lf 14967038159))) (node (node (lf 1187857) (lf 3457359) (lf 7453367393773962166294) (lf 1187857)) (node (lf 11879686289) (lf 6863008536317934354460) (lf 11879686289) (lf 11879686289)) (node (lf 121509793849485) (lf 9372062992111659581512) (lf 121509793849485) (lf 121509793849485)) (node (lf 1639378441399271468) (lf 141304022384756) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 87421443301523) (lf 3383707) (lf 9224480007033692536858) (lf 87421443301523)) (node (lf 135801968320663) (lf 7379517371482252951582) (lf 135801968320663) (lf 135801968320663)) (node (lf 48933972369477) (lf 945844441561317384) (lf 48933972369477) (lf 48933972369477)) (node (lf 140204310421687) (lf 7453286321284087955464) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 34636696870927) (lf 7526974227183351070744) (lf 7453367409167124955186) (lf 34636696870927)) (node (lf 12685107373) (lf 7822239234749645635624) (lf 12685107373) (lf 12685107373)) (node (lf 51133398278171) (lf 747680004065992726) (lf 51133398278171) (lf 51133398278171)) (node (lf 1056895) (lf 8707610877302113878028) (lf 1056895) (lf 1056895)))) (node (node (node (lf 756688309946753156) (lf 3375405) (lf 8707773007988211138574) (lf 756688309946753156)) (node (lf 1523886) (lf 9150485864056349065240) (lf 1523886) (lf 1523886)) (node (lf 1687752) (lf 8043618185729653817398) (lf 1687752) (lf 1687752)) (node (lf 1827037) (lf 945853789087875122) (lf 1827037) (lf 1827037))) (node (node (lf 7674638256168252850312) (lf 3318163) (lf 9076861016248450646038) (lf 7674638256168252850312)) (node (lf 133603213598867) (lf 7527172387765978988572) (lf 133603213598867) (lf 133603213598867)) (node (lf 52232104534031) (lf 9372026965513663807564) (lf 52232104534031) (lf 52232104534031)) (node (lf 17114734767) (lf 6051171642093026263048) (lf 17114734767) (lf 17114734767))) (node (node (lf 10330573028833030774806) (lf 6715317483540607893520) (lf 7453367401470543560740) (lf 10330573028833030774806)) (node (lf 8120639513) (lf 9371783745845017919518) (lf 8120639513) (lf 8120639513)) (node (lf 14832804037) (lf 738678858970333196) (lf 14832804037) (lf 14832804037)) (node (lf 2056315) (lf 9076743914961557405704) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140627843072142) (lf 8043492068447412797464) (lf 9076861031641613434930) (lf 8191210140627843072142)) (node (lf 8523341879) (lf 9298059825442386935848) (lf 8523341879) (lf 8523341879)) (node (lf 138003676356819) (lf 141297311449110) (lf 138003676356819) (lf 138003676356819)) (node (lf 3293443) (lf 8707773006888699510796) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 4630585349) (lf 3326223) (lf 8707538820807587446798) (lf 4630585349)) (node (lf 99517145063557) (lf 6420241640352802766872) (lf 9076743951245441122378) (lf 99517145063557)) (node (lf 1056829) (lf 9150503889449974857772) (lf 1056829) (lf 1056829)) (node (lf 6241820701) (lf 141297579884570) (lf 6241820701) (lf 6241820701))) (node (node (lf 95118293049477) (lf 3375425) (lf 8707556839604143472662) (lf 95118293049477)) (node (lf 8707709976289488437388) (lf 6420178592157042720796) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 50033081294923) (lf 9371927874227233570870) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906676933) (lf 1157540566511796298) (lf 15906676933) (lf 15906676933))) (node (node (lf 14295474329) (lf 3506545) (lf 9076545766473557393434) (lf 14295474329)) (node (lf 12685058213) (lf 6346436652957855711262) (lf 12685058213) (lf 12685058213)) (node (lf 7583965257) (lf 9298276025712291807322) (lf 7583965257) (lf 7583965257)) (node (lf 16846315699) (lf 9224047651573859532808) (lf 16846315699) (lf 16846315699))) (node (node (lf 102815008776339) (lf 8043564121643404345360) (lf 9224480012531250675748) (lf 102815008776339)) (node (lf 94905178124558541550665754) (lf 8855419026968287068190) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14967038103) (lf 725162012908371982) (lf 14967038103) (lf 14967038103)) (node (lf 2072701) (lf 7453160222693544607756) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617319431) (lf 3522841) (lf 7231862345302922264590) (lf 2617319431)) (node (lf 11678318759) (lf 9371729699350954491928) (lf 9224480052113669275756) (lf 11678318759)) (node (lf 1450145) (lf 8043681231726390607918) (lf 1450145) (lf 1450145)) (node (lf 6376087631) (lf 1157554857613033508) (lf 6376087631) (lf 6376087631))) (node (node (lf 43433863667727) (lf 3539273) (lf 7748380190965030502422) (lf 43433863667727)) (node (lf 3288719377) (lf 8043537106642709839900) (lf 3288719377) (lf 3288719377)) (node (lf 59929625469003) (lf 8043744288718243676218) (lf 59929625469003) (lf 59929625469003)) (node (lf 136355549839528) (lf 1157560358258262098) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 30238650343447) (lf 3244411) (lf 8707773014585280905242) (lf 30238650343447)) (node (lf 93696104730989123407757334) (lf 6862972508620426952734) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 185823237144659) (lf 725157614459142152) (lf 185823237144659) (lf 185823237144659)) (node (lf 8121147447) (lf 738665113464373256) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537361549) (lf 8043699229632225706000) (lf 909818391979180070) (lf 10537361549)) (node (lf 1548349) (lf 7895990182247599030312) (lf 1548349) (lf 1548349)) (node (lf 14564384969) (lf 1062938032275816462) (lf 14564384969) (lf 14564384969)) (node (lf 69827243728991) (lf 6567779557548658819084) (lf 69827243728991) (lf 69827243728991)))) (node (node (node (lf 40134925950981) (lf 3260709) (lf 7453286324582622838798) (lf 40134925950981)) (node (lf 11342766217) (lf 9371765728147973521432) (lf 11342766217) (lf 11342766217)) (node (lf 125908377215173) (lf 9150503893848021368884) (lf 125908377215173) (lf 125908377215173)) (node (lf 14966972575) (lf 1062940782329954342) (lf 14966972575) (lf 14966972575))) (node (node (lf 44531361898505) (lf 3227987) (lf 9076680872263355498518) (lf 44531361898505)) (node (lf 1466419) (lf 8043600157037493141532) (lf 1466419) (lf 1466419)) (node (lf 130306960629957) (lf 8855392030659290234956) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091565) (lf 5682227753418909384712) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 118208171548823) (lf 3539327) (lf 7748380198661611896868) (lf 118208171548823)) (node (lf 9076626847213796245654) (lf 9150404802561591132190) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 64327135158341) (lf 88519813791752) (lf 64327135158341) (lf 64327135158341)) (node (lf 1144050661371822262) (lf 7453367386077380771848) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 52228882882575) (lf 9371648634557661675544) (lf 9076680887656518287410) (lf 52228882882575)) (node (lf 12685058205) (lf 9371765736944066543656) (lf 12685058205) (lf 12685058205)) (node (lf 67626341195803) (lf 801729254424723478) (lf 67626341195803) (lf 67626341195803)) (node (lf 2105599) (lf 7453286323483111211020) (lf 2105599) (lf 2105599)))) (node (node (node (lf 900812294652559497) (lf 3506477) (lf 8707809036785230168078) (lf 900812294652559497)) (node (lf 59926403915789) (lf 8043699234030272217112) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933166948361) (lf 7896107283534492270646) (lf 48933166948361) (lf 48933166948361)) (node (lf 1826977) (lf 141299190497330) (lf 1826977) (lf 1826977))) (node (node (lf 1466515) (lf 3473761) (lf 9224480004834669281302) (lf 1466515)) (node (lf 1089973376486105234) (lf 9371846795140289593372) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 14027448523) (lf 9372026966613175435342) (lf 14027448523) (lf 14027448523)) (node (lf 17047617710) (lf 7453124191697502322696) (lf 17047617710) (lf 17047617710))) (node (node (lf 7969822190145161576584) (lf 7895909104260166680592) (lf 9076680879959936892964) (lf 7969822190145161576584)) (node (lf 16711622839) (lf 7896107270340352737310) (lf 16711622839) (lf 16711622839)) (node (lf 65426915254295) (lf 801729253753634828) (lf 65426915254295) (lf 65426915254295)) (node (lf 69827243499579) (lf 9224434961141814099976) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 270361) (lf 9371657641756916432920) (lf 7748542345840383574084) (lf 270361)) (node (lf 12819325111) (lf 9150512894450206359592) (lf 12819325111) (lf 12819325111)) (node (lf 120410684874907) (lf 738678859909857306) (lf 120410684874907) (lf 120410684874907)) (node (lf 3416479) (lf 8707809035685718540300) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 9463472261) (lf 3457297) (lf 6051225688587089690638) (lf 9463472261)) (node (lf 810742502202318980) (lf 7895981166252251250712) (lf 9224434997425697816650) (lf 810742502202318980)) (node (lf 1564861) (lf 8855419034664868462636) (lf 1564861) (lf 1564861)) (node (lf 14832853205) (lf 1125988427864424474) (lf 14832853205) (lf 14832853205))) (node (node (lf 774704907479523460) (lf 3506497) (lf 6125057705276382412822) (lf 774704907479523460)) (node (lf 11879702695) (lf 7526983236581629083676) (lf 11879702695) (lf 11879702695)) (node (lf 181425459003467) (lf 7822320309438543102010) (lf 181425459003467) (lf 181425459003467)) (node (lf 24025940006) (lf 141300801110090) (lf 24025940006) (lf 24025940006))) (node (node (lf 12147990661) (lf 3277173) (lf 7748434236359582302234) (lf 12147990661)) (node (lf 31339772796951) (lf 6862945487022662680606) (lf 31339772796951) (lf 31339772796951)) (node (lf 14027448521) (lf 88520082333708) (lf 14027448521) (lf 14027448521)) (node (lf 68727597867061) (lf 7453178234893030866952) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 981871590655615122) (lf 9297969740255699828752) (lf 8707664934791293583398) (lf 981871590655615122)) (node (lf 138001394393267) (lf 9150666011339979096094) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973401685) (lf 1157515273717448718) (lf 5973401685) (lf 5973401685)) (node (lf 68727732019261) (lf 9076473701182937939980) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 1122313) (lf 3293467) (lf 738668411999256590) (lf 1122313)) (node (lf 22542605918217) (lf 7896017195049270280216) (lf 22542605918217) (lf 22542605918217)) (node (lf 1613893) (lf 7379517383576880857140) (lf 1613893) (lf 1613893)) (node (lf 6376054815) (lf 1125990077601628196) (lf 6376054815) (lf 6376054815))) (node (node (lf 9961593105864873598982) (lf 3260747) (lf 9224119716864478986262) (lf 9961593105864873598982)) (node (lf 7583703085) (lf 8043555121041219354652) (lf 7583703085) (lf 7583703085)) (node (lf 59928551661581) (lf 9371927876426256826426) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 141303082811500) (lf 1941613) (lf 1941613))) (node (node (lf 47832447000599) (lf 3375485) (lf 945840591928442906) (lf 47832447000599)) (node (lf 135802102669479) (lf 8855220868584682405918) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410819158163) (lf 725164211529007112) (lf 120410819158163) (lf 120410819158163)) (node (lf 69826975031351) (lf 7231871349203642138632) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12684861581) (lf 7896161305839299887120) (lf 945847188998209574) (lf 12684861581)) (node (lf 8389107771) (lf 7600869298665473605672) (lf 8389107771) (lf 8389107771)) (node (lf 16711885013) (lf 1107974028549603342) (lf 16711885013) (lf 16711885013)) (node (lf 115457138711704186634616894) (lf 8707601870102859120652) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 40134926082057) (lf 3211559) (lf 9076599803072016171022) (lf 40134926082057)) (node (lf 11342749833) (lf 7896044216647034552344) (lf 11342749833) (lf 11342749833)) (node (lf 125907840311429) (lf 8043735278220454035508) (lf 125907840311429) (lf 125907840311429)) (node (lf 778321) (lf 1157560355305472038) (lf 778321) (lf 778321))) (node (node (lf 82209907429036952849072136) (lf 3391829) (lf 909809595886157846) (lf 82209907429036952849072136)) (node (lf 168229171789875) (lf 7600896313666168111132) (lf 168229171789875) (lf 168229171789875)) (node (lf 8707854109071898132676) (lf 9298122895628379537484) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307497500845) (lf 7231754255613330292744) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 118209782210711) (lf 6715299469142098378768) (lf 9224119724561060380708) (lf 118209782210711)) (node (lf 3825655861) (lf 7527109338470707314718) (lf 3825655861) (lf 3825655861)) (node (lf 12544308438262509879364) (lf 1125988426656464904) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2039929) (lf 9076680864566774104072) (lf 2039929) (lf 2039929))) (node (node (lf 86441664369572614550765582) (lf 6641539518842936737816) (lf 909824989048946738) (lf 86441664369572614550765582)) (node (lf 16980091037) (lf 7896044225443127574568) (lf 16980091037) (lf 16980091037)) (node (lf 67626072629275) (lf 909815645481811990) (lf 67626072629275) (lf 67626072629275)) (node (lf 3162371) (lf 9076599801972504543244) (lf 3162371) (lf 3162371)))) (node (node (node (lf 24740957921293) (lf 3195187) (lf 1062927585170522126) (lf 24740957921293)) (node (lf 90673421238059478307602444) (lf 8043708241229526974488) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027399365) (lf 7822338321638029361206) (lf 14027399365) (lf 14027399365)) (node (lf 1810593) (lf 909834887673495620) (lf 1810593) (lf 1810593))) (node (node (lf 14161207443) (lf 3424615) (lf 7453223280784909303834) (lf 14161207443)) (node (lf 64325255864371) (lf 9298077833243826683932) (lf 64325255864371) (lf 64325255864371)) (node (lf 1695947) (lf 9298122900026426048596) (lf 1695947) (lf 1695947)) (node (lf 1974385) (lf 9076437670186895654920) (lf 1974385) (lf 1974385))) (node (node (lf 50031738724379) (lf 6420178585559972954128) (lf 909817292467552292) (lf 50031738724379)) (node (lf 12416524441) (lf 7822338308443889827870) (lf 12416524441) (lf 12416524441)) (node (lf 12618104422856315822162) (lf 909815644810723340) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 1702429936633724986) (lf 5534662810227242549260) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1319065) (lf 6715371531134182948888) (lf 9224281871739832057924) (lf 1319065)) (node (lf 12819292335) (lf 9372026945722454507560) (lf 12819292335) (lf 12819292335)) (node (lf 8191345281055680184474) (lf 1157516374034399258) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3547567) (lf 1062926485658894348) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1155205) (lf 3211543) (lf 7453178238191565750286) (lf 1155205)) (node (lf 1368103) (lf 7379481339386699038744) (lf 1062964968565866578) (lf 1368103)) (node (lf 2105535) (lf 7379508373079091216430) (lf 2105535) (lf 2105535)) (node (lf 14832804045) (lf 801730904430362660) (lf 14832804045) (lf 14832804045))) (node (node (lf 918828892453707908) (lf 3195205) (lf 7748371183765775745046) (lf 918828892453707908)) (node (lf 11745419407) (lf 8855148809891132719132) (lf 11745419407) (lf 11745419407)) (node (lf 14631403723) (lf 9298059835337991585850) (lf 14631403723) (lf 14631403723)) (node (lf 16711983305) (lf 1126010968322555978) (lf 16711983305) (lf 16711983305))) (node (node (lf 810733705035399300) (lf 3408249) (lf 9224173762259030786074) (lf 810733705035399300)) (node (lf 30239992635415) (lf 7822176178857304195102) (lf 30239992635415) (lf 30239992635415)) (node (lf 16174948557) (lf 111061479989322) (lf 16174948557) (lf 16174948557)) (node (lf 1675407239156768820) (lf 9076491713382424199176) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 1286173) (lf 8043600150440423374864) (lf 7453367402570055188518) (lf 1286173)) (node (lf 138001528610995) (lf 9372062969021915398174) (lf 138001528610995) (lf 138001528610995)) (node (lf 5973385289) (lf 882794047180668942) (lf 5973385289) (lf 5973385289)) (node (lf 114852675792889672121417788) (lf 7231817308207136849932) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 22541666164743) (lf 3440925) (lf 7231871352502177021966) (lf 22541666164743)) (node (lf 97318121824421) (lf 7527091320773662916632) (lf 97318121824421) (lf 97318121824421)) (node (lf 1459212463857270853) (lf 9371765743541136310324) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967070935) (lf 882796790993436705) (lf 14967070935) (lf 14967070935))) (node (node (lf 113260302041231) (lf 3391821) (lf 8707664925995200561174) (lf 113260302041231)) (node (lf 11879702701) (lf 7379481341585722294300) (lf 11879702701) (lf 11879702701)) (node (lf 114912724082829) (lf 9372080998813587701818) (lf 114912724082829) (lf 114912724082829)) (node (lf 68726792233005) (lf 135250735710324) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10256777031044749778950) (lf 3473789) (lf 9076861018447473901594) (lf 10256777031044749778950)) (node (lf 135801968418983) (lf 7379508364282998194206) (lf 135801968418983) (lf 135801968418983)) (node (lf 1089988771796639890) (lf 801729253485199368) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 136905775538359) (lf 747672312719130632) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1302559) (lf 6198808653873847435288) (lf 9076861025044543668262) (lf 1302559)) (node (lf 4094009373) (lf 9150395800859894513704) (lf 4094009373) (lf 4094009373)) (node (lf 16711884953) (lf 725164212468531222) (lf 16711884953) (lf 16711884953)) (node (lf 17114816735) (lf 6567788564747913576460) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 92919001391241) (lf 3424553) (lf 8707745986390446866446) (lf 92919001391241)) (node (lf 12483674284) (lf 7822320290746845429784) (lf 12483674284) (lf 12483674284)) (node (lf 1026937276696404100) (lf 9372062981116543303732) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 729169) (lf 882803394304573490) (lf 729169) (lf 729169))) (node (node (lf 114910844559501) (lf 3539287) (lf 945838392905187350) (lf 114910844559501)) (node (lf 133603213615283) (lf 8855274910680699322396) (lf 133603213615283) (lf 133603213615283)) (node (lf 8707854107422429315212) (lf 9298140910026889052236) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080994217999302828) (lf 630578722407284744) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 963870386419859607) (lf 8043465042451602014224) (lf 8707664933691781955620) (lf 963870386419859607)) (node (lf 3825639449) (lf 8043618172535514284062) (lf 3825639449) (lf 3825639449)) (node (lf 121510330785989) (lf 725162012774154252) (lf 121510330785989) (lf 121510330785989)) (node (lf 13872528070710259286072) (lf 9076707886164538376200) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 7010483411371519295630) (lf 7526983234382605828120) (lf 945853786067976242) (lf 7010483411371519295630)) (node (lf 4228341791) (lf 7822320299542938452008) (lf 4228341791) (lf 4228341791)) (node (lf 121510733439131) (lf 1157554856673509398) (lf 121510733439131) (lf 121510733439131)) (node (lf 3227907) (lf 8707745985290935238668) (lf 3227907) (lf 3227907)))) (node (node (node (lf 42334217805837) (lf 3326259) (lf 1125977980356427790) (lf 42334217805837)) (node (lf 12684992677) (lf 7896161310237346398232) (lf 12684992677) (lf 12684992677)) (node (lf 1712329) (lf 9298077847537477845046) (lf 1712329) (lf 1712329)) (node (lf 2105553) (lf 1062957275004371012) (lf 2105553) (lf 2105553))) (node (node (lf 10537345171) (lf 3309933) (lf 9076536759274302636058) (lf 10537345171)) (node (lf 64325255864357) (lf 8043735265026314502172) (lf 64325255864357) (lf 64325255864357)) (node (lf 14966972559) (lf 9372081013107238862932) (lf 14966972559) (lf 14966972559)) (node (lf 1974509) (lf 6124994647185017716744) (lf 1974509) (lf 1974509))) (node (node (lf 1270064576834273307) (lf 7600770206279531741200) (lf 945846089486581796) (lf 1270064576834273307)) (node (lf 1531963) (lf 9371864810638310735902) (lf 1531963) (lf 1531963)) (node (lf 16577667287) (lf 1062938032141598732) (lf 16577667287) (lf 16577667287)) (node (lf 139105067032763) (lf 7231763265011608305676) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 29139809902597) (lf 7600815246673852039192) (lf 9224317900536851087428) (lf 29139809902597)) (node (lf 17114325167) (lf 7379535393577343860780) (lf 17114325167) (lf 17114325167)) (node (lf 9224371956382669815962) (lf 909815645750247450) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326217) (lf 1125976880844800012) (lf 3326217) (lf 3326217)))))))
set_option maxRecDepth 524288 in
private def p41990 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d0c08081030b7a16fc59f8b6d16e60d84307871925cb06b4182883f1246220a53bc7070d0d077e0b880a303e6077c0b892e502ee29da97cc209079a0c4297bc371023d4bd61da835506e60ddc1b68b13162a4bce16883db0cba0c02978c6890d0d4bbe0fb8b430cf616e42de812716324bb61e682c508694bae348869309ad4ba6346821c94ef107405181e107fa19a4322864f168628a40568a76a5cf07cc0ef52e5883a028c0f083f307fa19a43278b4325c729540568a1ca5c32c5c1bb89daa5bf210c20a87f5112d4b7631287aaa5b7282c95f8be6a5b34b640ef843513a219ec5a152d983e607dc4e852d7861a090410d52d596624afc4ea52838a664a0c40f52d38b722d0a968c30b023d4b3e3458686a5931a3c34352c5847e10d295fc1f70b7a05ba5a1c1f702dd20260f983f303bd0c9624a8809063324b445941a38382011402380cd03e2028c007800b001a1a540d192b3257e4b147eb8faf1f9a3f5434986870e123f442ea83190522098c133828306fe3f4c3c892c88633002c96286951fae04ac42d8319064a2d0a966c5312597125c6b8d281119d2d0e0058e21001e3f340068faf0d261a1c3848fd10baa35bc6b8876702e24b241bf83b504ca099c32e827f04f20a0c15183010f4a10d40ef830d16854b260c08775106e239c49952c587164b1295fd2b30346011c022800b257e070434a92c91fae1c1c7ec52bf83464acc02380450382003c005800d257e4b2618f92c510b64b1e1bf829104cd4b16000831f027a207c3ee887705b14afe7d792bf1f9938861e18e20a587246c40552c18012001a95fc6930d0d068e95981a2a57b15c42b68664a5771a3434352b981e2001a95bc70f0d0d4ad64a38888a567002495252b189ee1282957c3a704cd4ab63de8754a5571ef437652998946125a3ddc7c70c721eea94ac7c70f7538863e48615082a06b444888f9927620f245ec7cd0df6207620a890b121a22520d1c1c1008a033406780012556068c14880ad103a0c7c09e881f0fba21dc16c837f04cd1b0e3e487cd0d8520760cf804503e2031c40e83c30012003400780c7255a22f404c84a3092a4a5445847e5830220d43f288b7093122f604b809905024564261915a903b0024006800f033e4ab4710800b0002089409e881d103e1f643ee88f911664a6445e8494a5334a6430a81ad107a21043f787f3120e230437d84b90d894a6636386c30c2612e437d88bf125f24ec4834577919e13a648d892e83470704955819f008a011c063800d0012216c18f8e210aee0ed41e181a32532060427492ad812e0a04144915e89d300240638047008a216c18f80cf000213a405b88070fb223e436388bd89460262274c00f00160034004800109c618bc956856b027e20743ec88f90d8e123c25c84e9118a22f2956c09705024564954c47b08c94a66022800110621f74404881f016e04fc94bc4e3252715ac2354e219c4222d614080968aef011c02281c110b60ca418f92ab033e033406781f1018e003c005800d00120004954888f112222543fc87ef0fe6236c41e890b035a194c32c86090c1e184c30a929325324a5c24b88b3116a1f743f0881f119e15dc09f529380024a4c363813f11f224ac40e5297a52e025a955c19f018e00241348096a5530c641928414a54f1c2c34352a581de001a951c94711b54a8648288c5928e231294fc53111a7234c39187e912314a7617482f10e161c3c185918ea53724ac47c52998132130c26491caa52f4754146915aa52b1f6447c86c68aef14c42bb52938df615dc360853111f224ac465465d9102220c3f787f1112220fc20a865d0359216e0008229027a216c411c90310454a4633f8675000e0074947c01709c14a3621884270052008c1474c398fa21f3c61c928b8e1e0e9c3c35265a4a612623efc7df0005498692888328fcf000c3f487e69873087c3ea87d10f9e19d43368c390e0e1e1493086ed09ee17da61cc695187138d60e08181016e20c46dcc92d101130e6336841f08661f3c3ea8db90dde109c3e88685054a07943c286ed043e10b41a5867f0cea39c434686890d1613dc76083111c6a3ae426b85f705fa4a149328c38a50b03dc2c481609b731f543e786ed250a1f543e887cf09c64a2c3c4878506fe1c34377825d054a1a547578e151b723b0427b80331d36174c24c88b50fc21f7c43c800305ae495c00482f3043a38d2945c4f70cea19b42fb92898e1a1a1a943c025000d4a1634a8e70a50724b44665281923622d2429c015040d1fb63f68852a4ff008c2618460a4fb491c46552718faa1f44938523d800648f4103527b8e2e1c5493cc2d724d214c293bc8e711a549d603d8d80a4e7240c468527185061b72937c47b0d5949b60758006a4d714cc16c926991a6239c43e52679d82153c74352658642497a931c023000d49863e987cf085a107c3a6874f0b160d2261dc025024d30e63ea87d1187230ec35c8c3ca4bf0c7c6f4525d86420b6292dc87524b324ac424525785fa0b5a400c92b100121ee481887aa4ab125c929c003116a494648d87dea49f0054101524da492110a45cc8e71171492e2558496a49322c4923c92b113949163e987cf2487161c3a65241840a48fe001923d909224ac3eb523b8b12150a91cc6bd0d7e342a91bc6951d3548d64968856a4671f543e782a10ddd) (q (ReplayFast.packedGroup 6 0x11aa96cca1f015a2972962c23304b538968c185d322f519761d8835705a2105432e830096eb28bc0568a7c96d3286c0568a40939328640568a349383270405689c8965304ac05181f71686165433486710cf616e42de85bf0b66078458c8b6f16da2dcc54a87cb021a2cfc38c8361089e15d4305860d16d22dd41eb8435037a0f6404a8b29077221ae18284150cbb220449d88908aeb1f2c2ac88d70fde23ac48f86650aea1d72227c2c516520ee418288830fe221ac13841a3838205c40958045008e03340f880a300160034227876703460d5420c842125ce38944e8837106d6275c4ec83bb25e64b841d682cf0602220c32e87f107c621ac4ea827124ff09744e94e25884210641aa837306ee0db497a8b17162a2c4c1d683bb059e0c04441865d0fe20f8c4358b1104e2077e12e8b0e8347113c0d181c1025601240228047019a033c0f880c7001e002c00680370012077c96c89d11c4a27743b3819f001e002c006800924fe105c96292dd1f624bbc090930581de0c4296ed2c5083e105c3b3819f04120c2c4e992dd02424bbc7e68fc10716276c974c3ef07e208ca962c41f082e1d9c0cf8129262a4bbc98c527f801e002c00692c524fe0c241e2830f13b60e2c7d7527fa60a49fa962c19f001e002c0068009023e04a407780f10a8a4b149748faf1f6a0e2c987c5d5261b14c497dc181119e20ce48d8832a5d309fc97452c5a61e49fe96289d29c4b00dc022812b03be07040248009001a002c00780c703e2033c023844f25b227744e88e25083e105c0cf927f000e03bc97c8096a5df107c20b8567262e1e9c1e189eca4ff067c4eb811f02520eec07885b5262e026430f85689c4b00dc02281df0092277402389d1033e031c007800d00124bbc97d819f1c4a0f3404b4e258ece067c71282c5012d38960cf81710d463894990812124fe118407780f109a20eb49864e259c4a388c21a5321833e4c7e2248098a61b17f44ed817713cd4bee0cf88b4a5df011402489dd008e2744063800f001a002445a811f025203bc04b8099058a11247128e2322b210d41c583c713b54b663b3819f02562d0c97d86710cf616e42de85bf25de049c58c8b6d16e6105c96c92b3260e1e9c8b6871516e94c1e345845ea567082404b444f8346067c0e08171025601240228047019a033c0f880a3001e002c00680092566113c20c8421085a4b9c98389d113ba0dc44eb83bb262a09049868fb0a62b275c1dd819f1f824c3698b8128a60f0dcc1bb836d25ea2c5c983821704623eb2983d30d260e3eb2986c21b0d263f04983c25d0459113e95981a3033e07040958049008a011c06680cf03e2003c005800d006e00240ef9307082e107c98a92fb13a2277498689d3089e4b761df80ef0212278c30781ad10821fcc436827725ba0c4298ec5a10ab14b7610882450d6e3f0423086a925ba27a435d89eca61b4c341048fbd263a3eb2986c1c102564bec98689dca63b0e8c14e8266a61b275c1dd841f082e067c094931726194c661228fb0a62f159c22489df0c2606b442087f3118212f435b87ab13da1ae435489e8a62b002401b800d0016003c0f880cf019a011c022804903464acc09581df260e105c0cf81c125b227444ee9315023e4c5c0cf811f02420c44108824526314c6e1df85670892277c30981ad10821fcc43682770d6e1afc3d589eca633274c7e084490d52277c4f486bd0dbe3f1a98bc30b1f7a4c4c7d65315808a00dc09581df0382011c004800d0016003c0f880cf00924acc06681a3260e4b644e8931504123ef47d6931325f14c5601b80450256077c0e08009001a002c00781f1019e011c02492b3019a068c98392d9033e047a18cc319103d4c4e1cf83390e1e0bc296cc19f02562d0c2ca85b90b7a16fc2d9812716322dbc5b68b730c1e1f2c9898b29077e4b62989c41b082e08247d8828f08be1b5c22d5307833e0704095930725f627444ee931313a60efc962844f07a227b430a81ad261721043f9886d04e1113e4e992e91f6204a422784490d524c2a962c3bf13ba09c443687f3108206b430786130c2a278c4ef89ed08921f447d88d73258a3f02989d2fb13ba4c144eb83bb261e0f544f687c90c2a06b442187f512821e7438b93118d5627aa987d305261e0b1421a8d6b048a359a987c9d70fa21f4c4f689eb0e2e3612983c19f25de274498389d3077e27740cf812104e221b43f98841035a184c4ef8449261b3ec41228fc0a617277c4f486bd0dbe3eda984c69304394c1e08f9305858a0f341048d699ad2359c21a52ef833e04ac5a192ef0b2a16e42de85bf0b662ca45b78b6d16e60efc30787cb25b306b441e883f0fde1fc447588d9257a154a959c19f038205c40958049008a011c06681f1018e028c005800d006e002495992c1012e026496c83550832108421692e7260a27441b8836b13ae276497992e104ba0a244ea83e31c424b744f652f387764bca982c35506e60ddc1b6837b25ea2c5c5928b15162609741dd8b1107c6040c32e8b1f0e320c1296cc0c7033e026404b81f10146077c96c841b25f62744140825b053a08cc981c3ef04cd4c063518686a5f72d0c97d81010b7a0eec59f52d9833e05c413d828505024b6497e89dd0d4638dc343870d25f204a42da861f25ff11242b44e379c6e38e421a52fd83ee2d0c33d8434a5f7) (ReplayFast.packedGroup 6 0x20f43f78891082a0d74636c6ab14f202b45154b1b963629aa624c0ed023d2ee609580a300124b9c5dc8c458306001a542c2f1253a1c3c3b7876b0f4e2a12604c351180b1c2c1774bb98256028c0f981e70ca2192c322866d0cce18ac1fa81a3008a011c06781f100162ee460289bf141a281450187c70c12069c41d883d0ff21fbc47188eb257a17643b3876f0ed227e450583c50f4d3016006800b019a011409581a307ea2ee460280a325ce07cc0f38645180f03b40cd4c05814607cc0f3864f0cda07c41e28435058a0b044e08bd517ff0efc98581a497af1c1c3a64bd5941e02b450a4bb98256028c97380ed17712ef63fb88f4977300241fa811e96371f1c5774b0f84560d22577ca3d1466219c52843f5834604ac0248047019a033c0f880a3001e002c006803700120fd420c92e715db03b49604ae997ae2f642ab8bd491832ef45dc8557177521b63f889208b2f069c20dc665107a24ec47543f583e604ac5a185950cd219c433d85b90b7a16fc2d981e103ce03b41ec83f307f20ff4200841b030e04342cb883107ea1f1c3e58cc687eb21b430183f5188e1974637486d9892197463848319982311463687cb0cb9165e64e87cb192e326464d85578c060fd220dc3d908362f445f28bc315560ed43e5835d097b4b7c0d2441b824e0f6420d8ac915de2ba45768ad30e621f1c1ae84bd04122acc1d9841504e222442a9c93b10d112f6983875322dd106e20d84bd034a20f441f88410fde1fc43f988eb11b221b496282090aae183c2a98271180e30243e592bc8aaf09c460244bd8836105c1da83c3077e327c5ff820904b60c4498987a687eb18b42cb41a383e2033c0668047008a01240e081a307ea028c095817108324b9c25e89d106f227ac000800d06e2275c1b589d90f96219c0bd88310fba207c09f859b0ad64b844ee89bd085a10ac2108355018e00242ab83270e321c5c4f189ed0c4616d408387ab0f4e06f43be877f0a8615a414484490135219e1ed865c8aaf07c406780cd008e01140e081a307ea028c095817108324b9c25e89d106f227ac1b889d7137a10841aa800f001200041dc83b113a605ec201883113be1f7440f813f0b364cc44f187190c1615d225ec42106aa05c4007800d00020dcc1bb836d06f62a2c58a8b13164a043c58f87190b420c9c1dc83b1161e05ec201883116361f74305881f0aea04fa193c7cb060a22043f78891123e1054193875c87eb07040228037001a002c00781f1019e0334023804902e2068c59492ef001226f499583f4881f1aa4377440383ea189c04a81bc87eb00dc006800b001e07c406780cd008e011402481710382068c59492ef13ba04ac98c89d7265e4b5405689e1083e105c4de81f513a2031c00483f513a60ee435489e910ce4c840de86230c4e278c25e89de87eb4c6420b81c1008a00dc006800b001e07c406780cd008e01240b881a316524bbc4de81f52666278c20181bd0c021874313862913ce277c4f6840f0f921c6c1fa876d0f3a24f449f87f10fe6236446085570ba612e2201c1c1008a4bbc01b800d0016003c0f880cf019a011c024817103462ca499989e313ba04ac98c932f25aa02b44f08517083e26f40fa8001037202544ef860b081e0fd41bf933513de100c3e38313027a207c3ee883102fa18c42cb89e50b5e191c34145978b2e14ac3328553267323ac99bc93b11ad4cd628b841f07b20fec32689d90d0619742dd87cb13d50fd61ec800113b605ec1f783f5106227644f787dd06ae1f1c40f8415027e225c2cb863511e31fd44788664a65f0fc499789da881f182c98c83d925de00dc006800b001e07c406780cd008e011402481710382068c594812b0002103c1d889db02f60fbc1fa83f1106227644f792d50fba02b440f813f0b2e18d439b866511d223ac3fc87ef128a22fc3db84b90bae1f92999c1c1008a00dc006800b001e07c406780cd008e01240b881a316524bbc4de80092663041c003532f87b20fdc1ff89d913de4cb63e3865ca63307040228037001a002c00781f1019e0334023804902e2068c59492ef137a4c64004932b820a001a25ec60b0d7a12f298cc1c1008a00dc006800b001e07c406780cd008e01240b881a316524bbc4eb89dd13a226f40049319075e0f4c1eb81b713a627b443789df2656112422589e3043a1c6c7dc532b9f621a8c10e53298b2a16bc2dd85b513ca27ac4f183610e3218342ba486f8c221afc25ec277097a21bc461c8f311854c660f880cd008a07040d18037001a002c00780cf008e01240b88b2925de275c98c89bd03ea27744e8812b018e002421a82c505960b044e989e925aa0ee43e680ad13c2219c99081bd0c02188c313862913c6277c4f6871b0d7e09dc3d0886d121a24fa990c1f503724c82433c7cd0772002c00680010c561904326864713ce27bc4f283eb265204f440f87dd106205ec3b782710f724c8c433532986ae1cdc993c415252a4c964479323928e2512990c51713ae1a0c2ca85af0b7616d44f289eb024a278c1b080f10e3215d404d860313ce126c2fb5319801a00043e287cf0fa21f4c4f789ed13d60ef438b8361060a22043f78891082a0f841f3817b027a20c498bc92d103d4c563e287cf0fa21f4c4f789ed13d60fac97ac3bd06c24bce38b886aa5df05c409580a325bb07cc0f0864b0c9e))) (q (ReplayFast.packedGroup 6 0x31c007800b001a0024624811f025203bc1c7821101323e647cf8f9d139609042b382911f36216c18f82830dd2292451f8fa50f561ae452642118892095487a41a78306068c0958049008a011c06781f1001600dc10881a713f62c645558b43039e16542dc85bf17be2f9430787cb0b2d069e1088183034604ac022804703e2031c007800b001a00dc00492bf13a202a40e681cf015627cc0d389fe85170fc421a41a782564afc4df89d10516238c6b08d651f323e7c6b18693043608641fa830f06160afc50284351f3a18241ff83f107ee069c50689f913ee20ec3b783230ff225143db428b82564afc4e488e3051527261fb89f70276118c501428b82564afc4df8a6b150a27e41da81a510761fe44a2800701e2025c04c82bf05160f3426884c3139217dc50286e90dd6281c50687cd0ede1ee2542c25d012d29ae094838f01320afc224828a94cb190434145d98bb2207a1fac64107ea2dd2108caed0421288e6b98d7508692726336866f0869215e224861f09b118ae3208517083e107430c84830d05176605680ab25a90fd630b861908c108462ec8183034604ac0248045019a07c4063800f0016003400488570c56277405481cd143e2724084821107e927261c789cf1466271407789c90251273e1ff83f107ee2c6a4e4c3bb034a20f43f7889105820a2c5878567147a0d5c710841514d21f143e683d50f561b3c532462b8c56068c063800f0016003400489c908f63e7a4e5ca1b063e08cc7cd49c9812e08244e0c47b21e9207e4f080a914451f7644884148c57270420f841d07b2215c2ec81a3008a011c06681f1001e002c00480ef01e204a42da8a6b1f3e358c7ce8fa30ace3e9c35589c90a2e1a0c31586410c9a191c40f83ef0fba0bdc17d8415111e22443fc87ef128a20f40d289cb139e27344e185730ede1eda4e4c1a3001629ac2ec885701de3e746b189c1008a011c06689c905220fdc42d82a91f3529ae00485d90252003400780c7034602642248c289383215c2ec818303460114063800b001a00244e08a8514d6025c7cc8d61025603bc7ce830f16d210d2542cdf3256635924e0c00d0016003c0d18009018e0e3c162828b0bb204a422480991ac235947cc827f08690a2e6fe90f51f3e37ec14548578bb2060c0d18049008a03340f8800b150a0f6420b841f10ae27740548a1f07fe0fc41fb8c9c90b70c7c42d80ab1481215e5ff82f3150a107c20e85d90346011402380c7001e002c0068009024216d44e0851716d63e647cf830b0ace158c3558f9d0d063e8c32686470fba207e3a98c9f1f511f76000831305aa21dc3ee881f10ae050c09e857301523ea411483451f352dae28b81210b6a107c20e931f21ea0824050861f09fa1a0a4e0c5d9001204845ff8a850306068c02280cd001e002c0068c451f323e7c10482a3083e105c0f889c117aa4c6c0548b6a988b0484063931f256643d2614c8b521e92ffe2ec8009023d2ee609d8a4093930f640f889c113920eec0d2883d0fde224420a836118d92a162ec81a30092011406681f1001600340048a85138a047c5ff8a11041237cc5354a858bb2060c0d18045001e002c0068009150a047a5bac51708f21a0a542c12b018e04845428d611aca3e64187830b086a3e745b4c2c1047e3e6c1a4831f143727640548a1a950b2a145b48df2950b29ac54280a096d702ac5114b699bfa082422480a0950b112487a8dfb061e094421a4a6b841237bc976428b851610d22ecc1a30256003c005800d006e00245a185b90b7a1764471c0ed000d222629e853f0e1a17ea2ecc3f5018e08441c7820d08be22d47cf4211a56608422dbc5b7015a02ac59845b796d602a461443f5a60e43d21c7c0971f324c247cf42119f323e7c108845e8307068c0958045008e033c051800b00120fd40c1841925ce31141c745198f6e103e9928414871f04ac05181f30832079c328864b0c8a199c315842d084207c41c789bf141a281450187c70c12069c41d883d0ff21fbc47188eb257a17643b387690f4e282a1c7c12b0146106497380ed25ed060e1fa81f30256011402380a300122ee41fe838f030627cc05689ff0c9e22220c1c38f177210041fe83f907e6107c20b83d907ea07cc0958049008a033406781f10146003c0068b690c9e07840c18187081e29ac5288a3d1636298c3e3876f0c6206cc28c86830b6e299c395835d150a1edc4a287f9111e10541d992f9142116de2db85b114be155c53045198c621f1c28c8a650f7225143fc89050df52da61c78bb908020ff41fc83f307ea011406681f1001a00245b48b7525c61f1c433932b1391222662281e0871f2ee420083fd07f20fcc20f83d907ea07cc0d18049008a011c06681f1001631c44fd89bf141a27e44fb89f30f8e0ed405681a513fe20ec41e864f0a2e1fe43f78889112210541ae831714120e3c2dd876f0ed61a0c502861b141531c65dc840107f20fcc20f841707b20fd40f981a30256012402280cd03e2028c0058c9d18e2193c64b81e098e310041fe83f907e60f646384c9d938a29ac5288a3d0f8e0ed40d2883b107a1fe43f788891122105418b838f0ece1dbc3b58a6314d2186c3d34c97992e03b464e4c9f8ae60c8c5224c9d8b6a00240904c978a2e1a0c00480ed0336185c0904c7183e22da496c8b7525c627043e383b5034a) (q (ReplayFast.packedGroup 6 0x2e8a145c37b06da0ddc1b9842d06aa16f4087828b0a2e0d5c1d7846317762fd45f88bf30f96168438c8603089d0ebe09d8bcb17662f1c5e686030b421c642ba428b86aa2fbc5db8bc517da1f2c2d0871910ce0c9c5e983b904ba2e920efc37b06da0ddc1b9835516262c5459287cb10ce043c9708b1f0b421c6419383b903bd08461088b1901522eaa108c21103e216f4087828b01522ea409d8463175d0a2e28b8357164a2c7c59184630f96155c5904211842202a40558bac84232c440568b1c839b069c0c181a30092011402380cd019e07c4007800b001a00dc00482110516274405481cd015627cc4ff932b075d18ae3468218875f04ac4fa83af0f8a1f443e992db25ea28221d7c9f513f6145c0fa812b071e0ebc50085bf0b2a19a433885af0b76280c504813b0aae0d8438c89f7140a15d41fb860d0c16282c4fe83d7093610d45ba84d705361b4c34383510e160d222dfca010a2e0d5c2318a050aae280a1d7c9fb0b6a27ec28b81f50256188c3418647140604ec4fb83f7075e10d415f8217138206bc23d8fb0875f27ec1d783d307ae085c4f892db10de27f422481b121e90a2e0fa812b03e22d0c95f810d021e03fc2ca86690ce219ec2df85b316322ed45ef8be517c202a405587190f960d8409d855717562f742ba8bc317c6183430583f717ce2f6c1eb849b086a0c0415f81af042e3ee2108c1a7030601240228047019a033c0f8800f0016003401b800904220a2c4ee80a9039a287c99582c103ea28cc4e7862b086a1f143e887d314d24bd4533462b87920f4c132428b8012069c995828a8bb3290c09d8a7e8a3304ec5218557148d113e33293390ab10f8e33287b7264623a21abc1f510b50a2e0048037001a002c00780cf019a011c02280490306069c10881a3025607c41f181cd039e02ac22785190b2a19ec2d785bb0b6a1eec3f085d9058207d43158a45150229fc1ab87cb0e32219c1938a57075e0a2a315c2c103ea04ec5258a430f960d8441887190aae10d42ba8a470c1618ac51f47e1825629d42ec8bb88f7704ac3dd4519858204ac3fc87e10a2e1aac23185d903ea14645228a810f96219c52b83c907e210d43e7875315061cac43545198276292c41885190f9e293c3a9872910d738540d78d888a3307d421a83ff07e2293c51d87290a32291c42dc61d14c920c61b087cb075e0f5c20a8a4d11221c5c3f7882191020c123f0c2c103ea1764520835710421aac53c87cb10ce29541e484350fa21f8453d482187fe0fc453e932d14a91fe60958a3508c61eee51b813b146217661fb87ba889f02a40fa812b03e2176450c8517089e165433486710cf616bc2dd85b5144e28ac51287cb06c21c642ab8575145218343058a2d1442126c5ba84d909ae02543698007043a16de0c590f4889f145c05481cf039a07c43558a2b0f960d842318a270276286c2db844f0fa228b43f0c3bd25e5113e0fa844f0d0516de30e86231452155c512444f86c21f2c320864d145228bc3948519143a16dc162844f141d14661b087cb0a3119763e787d50ddd0f8e0048037001a002c00780cf019a011c02280490306069c108812b03e2275c1f1829105824cbc3dd89d92622069c0fa8183008a03340f8800d00021f2c1b088670cba276c05b83c9101610d43f087d1104227b409f83bd0e2e166c19347bb84562c3c1a886a3254d19761b087cb03ea219c4ed83c9086a1f3c3e889ef13da0f9c39583bd081e1eea1f1c12b03e2031c2ec92d513ae4c540fa86ab13d60d841f185950cd219c42d785b52652279409289e313da03b438c83d7037a15d4990860b0b73100c4ef43e388c60f8a28cc3b10ede14622dbc1f507920fbc21a444f87724c9a1f1c9d703ea4c5435589eb0f960d8428b89e50b364cc44f187190aea155c3008a6513cd084609581f116864afc086810f01fe165433486710cf216fc2d98211015207341f182c10cba16e422785b706ae0d8463945b987ee08ac6048b0e8b6f113c2db85b90f96330c09d8c728cbb0f241f892fc8b73197441883b118e61c6443545b798c604ec64c444f986e04ec62343e383e216dc6158c2d183e30c438c83610f9615d42ab860b185e309c24d8301035e137426c868f08bd0c0644485f6842304ac5a185b30b7e043c08692bf033e2dbc5b68b29167e2dcc38c81b106c21f2c227855725fa2dc41ec818d16aa0ec443541a78306068c0248045008e03340f8800b034e0d54108830113f62c64555837306f607345da85b917c90c061aa837106ee0de451989dd138a1fe45334211834e0d540c181a3008a011c06680cf03e2003c005800d0012084418089d1137e02a40e680ab13e627fc1c784bd076a0efc4fc825d13e10e3e3e386eb14190c061aa81f1018e16f41b9836d06f60f8c18081cd0156216c471838f1f323e7c1fac69304350e3e216842b071e02641fa90f508971a3410d43f58a2e112c22484d104360fd409386831be203c4326864721f21d4c57488c121fe19742b98bc8871f09741c7485b976e2fbc2dc8aac86032a2c5898b25162a0eec3e581a5107a20fc3f787f11122220c20a831d06010f8e0f883e3015207345d38aa70b722ec21f1ca8b16262c9458a8b1107761f2c1f184bc8ff307342dcc3bb0f9612f22cbc0ad01562752108c1a706ee0dac1b8842d0842060c0d18045008e) (ReplayFast.packedGroup 6 0x1a444c889021a22a475b49c9801e110a4a2c7cf0fa6324c3e88c950f8a007c4a280070212041c61f8ad106c220c2454c10d0f9e1f4c64987d1192a19fc33a87150e2e321c61f844909c2007c4e0488988e200dc08687cf0fa6324c3ea8c910fa2325433f86750d7622245fe87f9134222a427080710126025456888d1190e25144608717187e27060848006928b1f3c3e98c930b52293c081800691831f443e78c95078618543ea8c910a260af40f887d319261f1421988c091a31f443e78c95078618543ea8c910a260af40f887d319261f1421987150b4223063b0891f12421fbc3f8883d102a23b40d580d50cca05c40e480a303462d4a454c7cf0fa2325444487d319261f1421b8449190e1c542d0860d0ec2247c3f788d70ab121be3e787d519221f4464a86b9021a360403c8ad10aaf165400341d182561f443e78c950f8a19b4219841f0c2a0f0c33281ab082a07440b881e316a511c608687cf0faa32443e88c950cfe19d445486bb0d722ff4640888910de155c2708071011a02544d08ad103e20af430a83c308e2204c3f7883d035922263e787d3192619ec216836706c222245278c3f16860444936486f8f9e1f4c6498c870fa2325438a8d510f9e1f4c6498c870b421f4464a87150f8a1d8449087f1102a1f5464888a90d72320435d8bfd021a19fc33a886f08e2122c270447180e202344d081f108e122a608684871a9922261b28367179e0194527486f85760af45e780631341155e08687cf0faa32443e88c950892320435c848b1a9911c628980d8821b1a243e787d319261f543e8867b0cea1b6c2ab810d0b42169464392ff18e904362ab87d50fa21b6c35b87cf0fa6324c64a87c50cf619d4336810d0e2a1c5c6438c3f0ad2045408d8437098211245278ad118ea07bc30a83c308e21fbc41e893903521e7c0b885f7191e175442dc5d71d1d11c63e787d51922143c4548470821b1adc3e787d319261f5464887d1192a1f1433f84330862043456881ed0c2a0f0c41887a108220d941b3893912822f3c52787ef0fea241c42186fd035a143c289807118ea268403280e8821b1f543e886db0dba1adc3e787d3192632443e2885b0ec2247c49089270fde1fc43fa8939121220b40868a4f03de05ac01b87f9134221ae15e85130df904363e887cf192a1f14087810d190e30fc3068867877a1e8242dc36706c2293c0868c3e90630f0c30a87610f42207e48f87fb927624e23fcc67f086610c404680e88fc31c542d0860d0ec2155499b891e8aaf155c33447bb802a182c22346698fa61f54357460b914e1fb4103460190a2176647388a48aaf1f543e886dd0f9e1f4c6498c95085a1a1c38892f9187e1c5c3ea87d10dba0a242ab45bf8fee20ba2dec615035916e607c80068b2b19d421984270b71155e3e786750866109c2ab859515a216e607681bc8b2b1f3c3368433083e165463580ed1c1e05cc5a9859781d6078a2cac7cf0cda10cc20f80ed1c1e03bc07585751bce078c7298b53038208cc14f8db48aaf001c2cb8d850f9e19d42138433037a2b4433f84310032009c0748595134201e464084d909f2030414f85568b2f05c43e787d519221f4464a8d230f8a10c4213859715a218541e181a910861fd44a087a10d6e1aec5fe85b7a50e0a3a2cbc7cf035e001c0858a4f1b0a1f3c33f8433086210b400c80251aa203a42ca89a100a22f3c12d829f258916566da87cf0cfe10cc2188d5101ce03244d04575884e107c61c83ac8aaf009472987cf086210b471880191aa2096c11b8bce8a331c3c1d480f905e1113e3ea87d319ba1ae468444038a660ebe00188d112061f8a1c7c3a903290dee3ea87cf0dd90d5e49587fa86ab1624235432781f6001a108c5d10a61077e3ea87d10db5073e162820904b507360e683b707662ae20e6cab107822b8a0d3c41b0359068e20f866d03c9060e0248045008e033406781f1001e003400481a30306069c0fa81cd06aa10b40e781df13a227ec05480ab13e627fc1c78517266228042df85950cd219c42d785bb1406282409d855713ee28141b489f50e3215d430589fd09362dd426c8095042e16dc00341df839e10841aa81f1018e0dc41b5837903be0d5c055837b147a29745198a6702761f2c5308aef05160ebc52f85a10e320c9c1dc83bd142229a4201862904210ebe323842d03ea188c2d682110a2a1a0a108c42103ea08440de437b86f20dac1b8842d06aa4cc41bd83af08c617645228a371502168438c83270772285c1d8825d14ad0ebe1bc836b06e20d5451a8a4114f229cc3e585a10e32219c1938a550772097450a437b83ea15ac09d85d9148228c452585a10e3215d428b87cb0c0218343058519149a28fc320849b16ea136426b86eb012a1b4c3a98a4f000e0874394818b21fd0d5e1bc836b06e20d540f889d713b227ac3e5886725c24cc44f185a10e320c9c1dc927e85170624003421184ba026a0efc36b039e165c50d881f03be02a409d8a1f08c6289a0efc1cf0b2e207c1b58a1b06f20dc4216842106aa07c44ee89d713d61f2c43392e12662278c2d08719064e0ee44e981df0b5e27942ab857513ce182c0c685b883bf145c231835713ca155c4f341cf885a0d540f8837306ee0db41bd821103be073c055828b176a2f0c5f287cb10ce2f440878bdf0b421c6419383b904ba)))) (q (q (ReplayFast.packedGroup 6 0x3b42fc49ff81d226e24fcc113000d2796088800693433a1c2558e9a914b1f4c3e887cf1a2a1cc468347e98d7a30723f0c7d10f9e1f54689867f086610c421380e9051e26ec60e807b0d7a360208bc7d50f9e045a315c7d50fa61ad20ffce7124be395a08bc6b90d7e306a044c117254a1f543e78ce70fa233b431586bb01121f4c67587c5085a109c1888c530e2e0d8471881ff046a1fa429487e119aa158c742801513b2111a3f4c7d30f9e33ac3e88ced011210b4213831118a61c5c6918361077a028403881170f8a19ec33a866d1d561fa466c859b0ec2247c3f7883d127221242b48cd50c1a14ac0d6879d19c22be43b381af0bf11fa608b856b0fd22126345847b08b91fa63e987cf19d61f446768089085a109c1888c530e2e3aac0ff82351a4638c41b083bd0faa339c31586bb0f8a19ec33a8e850ad2005466a82030b42183442488510ec21f643f4891f1242232c45287ef0fe214cc221893911da143c3ce85cd0cc907fe3e987cf19d61f446768089085a109c1888c530e2e38c43ea811717d61ad435781ff08da1a143458e85088622743ec88cb134215ac95c8eab0a66170424f87851d2e174476349a18f9e022421684270622314c3e98ceb0fa233b438b87d50d5e1a143a68cd90e5a3b02315c08913421f4c3e78ceb0fa233b421684270c560c444f28eb693eb10b4213831093e7122c22e49b3888e24be30082048c57045c95240a1822e02244d087cf0fa233b43ea8ce70862109c1478c130c5626cc050855715f1206e18f810c8c5702244d087d50f9e339c3e88ced084e10c41478c130d76045c33f866d0866107c07480e5000e165457c80ed01d603bc70581e316fe05cc65385751ca216f61278215853e08ba08bc08913421f3c3e88ced0faa339c2188427022e007c1478c130d7600646a6420f8fee206a08bc01f006e10b421880890f9e045c5f5825b13421f4467687d519ce19fc33a8433084e0a3c0748c1313661aec6c0807701922be46d881bd053e097c0c280bc822f00dc04489a10f9e1f4467687d519ce19fc2198431084e007c14780e9182626cc35d8e2f1b0207f403b8c53022e2be2044c20f0042022431585bd01121f4c3ea82148b7b02241078021089509de15b86bb078209dc37e892f10d1022610780210f9e1f4c67587d119da022438b871518a63354104811b013d068e07e80068113083c010807103f61f4c3e78ceb0fa233b40d189b301122be404f861507860824629836103da4b92044c20f13421f3c3e88ced0faa339c04485bc834726843e787d119da1f5467381a3041216f660986bb1d6d068e3ea87cf19ce144c15e81f1041e01c40fd87d319d61f4467687c518a60ef41b083051102220c3f787f11026224441f80d5082a068c2de8af88347028c3e78433035e068c5bf81c71c1d27c62d4816a93d719fc219843100c603a2107c9a10fa61f3c67587d119da1f5467389eb18a627c4104820f18262be435d8eb702361c5466a49f18d1a19a2107c7cf13d6314c4d087d119da1f54673867f086610c4104820f04ae304c07480a1136527be34687d50fa6091435749eb8f9e1f4467687d319d61c5c6c2868d0faa1f4c3e7867f086610c4357825701d235444d980c91b6a0a9437749e58e2e314a10ac2150d5d278e22189d98c02080a4ebc83d1276209a4d0c68903bd25163f9890a91a3329c3b68ce09183005c14740a1833e09a435d8077014236023fcc7d50fa61ab2238c70b0e9d10e634486ac83a3005c003410f8036001a086c7d50fa61f443e787c5192a3244649847118ea143c2d2810f149e07bc1b387f917fa0adc35d86fd12121fc4414816b021a01c43e7810f149e11c463a867f086610c401b805301d22682086c7cf0faa32442388c750a1e1f4c64987d1192a1fe45fe86bb0f8a0adc37e890b0fe623bc44a89090fe220a448387ef107a043475b8717187e043c527836703de10e42d2811b02ce074456847f98f9e10e43e98c930fa232543fc8717187e22260848821823a001a3fcc7cf0fa6324c0878a4f06ce1f54648847118ea1694287810d0fa232543e2867f0cea3adc3b086b9124a32043f988ab0ff211d4460843709c11fe63e7810f149e11c463a803700a61fe44d0410f88721f3c3e98c9308e231d42d2810d0fa232543e28431084e25144688115021e30fc56883bd06c21d84444891f051e1fbc0fd882091a310e43e787d319261f444688c94928b10e43e787d519221f4c649810d0fa232545fe86bb1d6e234638b8115187d230603887cf0faa32443e98c9308e231d42d2850f0f8a0d9c3b089210fe222240f7881515a202244d082bd01b1222603887cf0faa32443e98c9308e231d42d287d1192a1f1441888c10d7226840468c80887311c421c8027260d10e63e887cf192a1f4c6498c870e2a1f54648847118ea043433f8675085a10e464084e100e23adc35d8bfd011a024c04a89a115a223441b28361179e30fc95292f888731ae421c8e8088e304343e787d319261f5464887d1192a222464086b908e2321c38a8eb690df009c23044718f9e1f5464887d1192a222464086b908e200dc086867f086610c44a280e91b02268403c886f02322b424a2c01f0f9e1f5464887d1192a222464086b90fa6324c003894502121c5c61f49d381e2273e00f80069397024c00348a981e6) (q (ReplayFast.packedGroup 6 0x165e13887ef107a165c46b87cf0faa03fc213843102960a3c60d867f104210cc03b826f1372371407280e92522098c13280f301ea0a7c2ba8e1c91af1f3c3ea80ff084e10c40a5828f183619fc41082710fde24e43e88d130c2a1f4c68887c50866219c6c08c5d00ee09d44dc929101d120860a580ff0faa1f3c2188427011220841478c1b022e01fc6c04821829609c43f789390fa21f3c3ea8d13078618543e98d110f8a1adc43387a118ba18ae38a8275104233f20a5c7d50f9e1f4468987d31a220f0c13887ef127218543e2862b0d6e1e8438a8cfd10ce31740a5801b138118ae31582710fde235c3e887cf0faa344c30a80ff0fa6344433f8675145a138421b844919fa1c5498e4a2d8296006c13887ef0cf619d45168a33000e03c42b44a338296122c3154a31905a1fd44938760945f38040798dd8945b022449c87d10f9e1f5468983c30c2a1f4c68887c519fa1c542d087a111ae20f430a81ed143612dc2ac4a2b8d26117a45fc4dd022e0222315c14b04ae18aa182c71706c20c120a5c2710fde20f43e887cf0faa344c30a81ed01fe1f4c688867f086610c407489b9117e1c5c62e8a1b00ee306c104862b0f9e1f5413887ef1102052c67e48bf8faa1f3c13887ef110233f449c883d0fa2344c1e186150f8a1e743d086b70ece1f3c3ea867f086210cc07f80e913721f4468983c30c2a07b433a866d143606a403c8171014213842b185f91d56175468648818f9e1f5433f8431086603fc07489b91272235c41e87d11a260f0c30a81ed0fa634443e286750e2a16843d086b71436156403c843709c202822cbc7cf0faa1f4468984b9878606ae30a8302829727bc3e787d50cfe10c421980ff01d226e413887ef117e20f43e88d13078618540f686750cda165c21b8449011201e428681ab1ada12e40b88c39091a36342fd814a8b2f1a343e787d50cfe10c421980ff01d226e413887ef127220f43e88d13078618543e98d110f8a19d4357830300ee01e460d80a10412138462e86b710cd0c0e0f681ac84e31f3c3ea81ed0fa634444138271150e16a41b3816684e31f3c3ea827113ca3172138c8270f9e1f543e98d1104e22a1c18185a119fa040c4fc43038f9e1f543e98d1106c21f446898717123e1f143b0427186c207b42d4816681ff03fc3e887cf0faa344c3e98d111456317438b801f000e03ac6f340ff8fa21f3c3ea8d130fa634445158c5d0e2e165c5cd80ff150e0d9c2d480710f8a10b420f812b025e0434138834d0e4a1d7448f87ef107a0f0458581af06050f060f7861514350c0e3e787d30faa344407f8a8706ce16a43e287d11a2628ac62e87170256165c5cd812f021a10b420f8271069a1c943ae891f0fde24e444083bd003e109c1818007020e383c67e860d0f3a1d9c1c583c084e31f543e780ff150e165c5cd81311a0604ac00f82710cf619b423881a30b2511c63e987cf067e11c2515c01f04e227bc13a8006945320ac430c90d10c105560aa846a941707bc5054a25882a05a44498887924620a2434c01f11c5165e00f800701da165a32ec8930829165e3368433083e165a1e0c3ad19750c963f7891f0ec109c613882e1803e49b2138c01f0f9e1f5407f8a8704e2001c3ea87cf0cda10cc216841f01da03bc0f18349173604bc0864275885a109c98242718f9e1f5407f8a870fa634446e6865d05220b846c880330dda138c27b8dd904ea221c1388869127628a213ac65d083e0b843ea87cf0dda13dc6ec84e31b9a3644019866d0866079c5cd82910fa6344407f8a8706ce16a40f787c5006e005c0b48007104e20a43f787f110d2224c13883250782105413a8289144a121c21cc68b0d590f063e887cf0faa344c1e183bd1616041462e4325885a107c0e383e51b82043407c834884eb1f3c3ea8c1b1b8a0ad413582b31372377c5fb8063087109c603887d50f9e1f4468981fb0502306c1e0827104ea0ad408b832501690b8607f82e1002e036c243806885c337343ea87d3110e0084140800704ca1a3435692710d0e087423d82e1144a15d427c8193094128a61b385a903de209c0b34a259bb2377c33f86751baa135c2558088910f34d46e687d50f9e10c4216825b1b8a08dc5fb47f783de05ac06c835d9052248c40a432f99fa046c62e414b8bae34320a4c68d0d5903fe51280ff139d051e3e887cf0faa344c3e98d110e2a1c5c67e811518b903fe09587d50f9e1f4468987d31a221f140a380ff0296052407a80f701e62e6c5858d03021a1d4c2cd873106ba0f9470a8eaf1ce205d40b9927b19761d742ba8929065e1fdc4434a27928e2212512c431085a109c20f92fd002e01c400384330fa21f3c3ea8d130fa634443e286750cda107c07680f10206040407f81e319fa31745858b9b0c1a1c541de8d231436383c42181750fea34344a085f90ece1e7220dc1ed02ea18cc20d81aa943b23cc416415182a22d0a50dc3c303592866078853e90cf1c5c4334a178faa1f4c50ac2350d69206e7378e53085a107c6f38349103510e63ea87d30871284633288179052248c47647f38fe6205a4f2c10113c9283e0858006908b251c4224a0d81d60482505c16b13ae06b2504c52f24d20b523f4c7d30f9e1fa2503c0eb140b006400347e98b221d3208bc7d50fa21f3c08b87e91a25280e2188427051e045c3f04a01800e) (ReplayFast.packedGroup 6 0x1e467640658f9e1f444dd81f10292022c15d803703f61f4c68a80a10f8a1bec4858911121a226c4158865107a2fe40328a8906ce27c241ec365047905263ea87d30291197e38492448987130c04c408d913622ba045c0370fa21f3c3e98d15014210cc33f84310cbe196c289850b137633b4072806300c20234045807117f22a2460e8b0d06ca0efc50542bb81421f443e782bb057a2fe403189ba90631adc435482186921c2c3a646f38f9e1f54379481991e6206240fc2bd0a2603523fac7d30f9e1d323f8d23304b51fbe075815a8fb323cc48786fa8f431f443e787d31a2a19ec336842d083e164c1a68d07021a1cc409d8de88c570a7c06244518c2a286c22887a08b6f16240ad43258faa1f4419280888b2b00744f942718fa21f3c45282711a0d156607692868a0707bc1b385a91462059a228c941065f23cc4214271826e37a208bc11716122b940bc8aa4822f045c5b38175196d077e27c84a082971124270411782ee05cc5ca40ff871649aa068c47d00d1028607f87cf0faa028458580d10032155a068c1df01fe361406887cf0faa19fc218843301fe03a44dc81df0cea109c0508b0b037a35440648db5022e009c26c84f90942061c05f41178f9e1f5407f80a10aae2c2a068c7cf0faa19fc218843301fe03a44dc81df01422c2c2ca8d5101a22fdc028811681a31f3c3ea81df01a2052c66241df8f9e1f540508b0b0fa2344c3e98d110e2a1c5c197414b8f9e1f5433f8431086603fc07489b901422c2c2ca8d5100a6045e5078a8681a31f3c3ea867f086210cc07f80e91372034408b86a303bd045e07f84270f9e1f540508b0b0b2a10c42db40d1811203fc3ea87d10f9e306c370811724e9028607f87d10f9e1f5468987d31a2219fc2198431085a109c20f814b0256034407492fd13722a1c050808900f234b40298051198a2fdc6c2871718ba09c4192c6e1022e3602138c431084e0824351811583be0a3a050c7cf0fa61f546888431083e109c216814b0256034497e8a8706ce16a433f843301fe03a44dc80a10fa2344c1e18615022a1c5467e827110ae3314182c053028d045633f80ff014219d426e86b70f9e1f4c3ea8d110862107c213842d029604ac06892fd150e0d9c2d487d11a261f1441840d18f9e1f5401b80d119fa045454387d11a2618541e182710fa634442d48450828f07b4192411584e202843e887cf0faa344c1e1861503da03fc3e98d110f8a19fc33a8431084e051c08a8c5d035220fc42187f10fea220c4a083050f4207ec35b828f117d09c6050814b025603fc3ea87cf0cfe19d43368433083e05c40f18b9b02e605d465d8d0d0bee140c54381470ac636147428e9709b212b404440d18142052c09587d10f9e1f5468983c30c2a1f4c68887c50cea19b4219841f0e2a1684068817103c62e6c0ba8d0d0bf617dc3b385290f3a24f43f8827081a31f3c3e987d51a2216843e88d130e2a02841e1861503da03fc3e2867f0cea06a441f88430fe21fd446c89410ab21e8421b84d9011212dc6c240a1814203b406845978b4211460f68367064b05ac4eb81a881a3281405080ed0faa1f3c19280d119f90c963e787d30faa3444218841f084e10b40a5812b25fa2a1c1b385a90fa2344c3e28715064a2202068c0070a8a1f3c3ea8431083e109c216814b02564bf4543867f086603fc07489b90142034468685ef0012114466280531a5a352403c85311196009c3ec8d43113a111a228c67b0cea11442b440d18b8203422aac027000d0346050814b0256067c3368433083e1284076819709f2079a050c14b025603fc3ea87cf0cda10cc20f81e31736028468681750c6635942aa8a870f9e1f4c3ea8d1106ce16a43e88d13078618540f680ff0f8a19fc2198431035220f43f7882711d605ac332803701a227fa2aac7cf0faa107c336814b025610cc0f18b9b02ea165a050c7cf0faa02842aa8a870b2f051c707455581421f3c3ea841f0cda052c095843303c62e6c3e88d130fa6344433d8675026204bc681810d0b2e155467e85350bf2164c3a487868b2f1f3c3ea87d31a2202843e88d130a0633f42aac7151c1d09c646c85548143028413880068a071f3c3ea841f0cda052c095843303c62e6c3e88d130fa634443e2867b0cea16a41b38131025e340c08685350b2617e439287490ece1a1c28187170ad2317434982db13e9140e1e186150f3a207c3ae40a18f9e1f5420f866d029604ac21981e3173605cc65d81c50fa2344c1e186150fa634443e2867b084e03bc1d687670bda028467e810902063174543871706c216a4098879d1a0624e42c987ef0e4a247c3ae40a18fa21f3c3ea8d13078618540f680ff0fa634443e2867f086610c438a85a10f3a24e449e89410fde1fc43fa882711d6236442186650ab2286c25980a1093633bc28385031372331407489eb00c200dc5fb8a8706ca05aa138c7cf0faa107c336814b025610cc0f18b9b038a070c1388cfd0f9e1f4c3ea8d110b42052c09587d11a260f0c30a81ed01fe1f1433f8433086210b4213841f003203a497e888113722a1c3f78367104e2244475816b082a034c33242718f9e1f5420f866d025610cc0f18b9b0cf619d40898027150e04c468185350ad1052e3e887cf0faa344c30a82710fde052c3e287d31a2224e42cb86b710ce31741e1862b0f41))) (q (ReplayFast.packedGroup 6 0x7b41da8177035104562ce813102cd044e012844a822307c403c86130359040e0f683bf00ee06b2045c00324c205ea030c3670b52199440b816680bf1f3c3e881111512018404587d31a2a10cc336841f003205b44f2800718c2040c07780ed19fe078c38c881b053e08bc02f80bc8223022c01b87d10f9e1f4c68a87c5086619b420f81ef06ce16a40b5882d11e6249c00c800701d603c407780ed03c62e843d087250ebd022e3e887cf0fa63454219867f0862053c07489bb03e20444095811315120d9c2d4808b124620a40b341138cfe018c08887cf0fa210c4219814f01d226ec3e98d1501421f1433a89e501d6318400383610216044c5868cff0b421c646c2876100f22484676892309c2242441841118f9e1f4433f84310866053c07489bb03e21f4c68a867b085a05bc54483670b52022c491882902223324029816a82231f3c3e88433085a19ec0b78a890116248c414867f0862053c07489bb0fa634542d4836703e204445fc805102d504463e787d10866053c031842d0cf605bc54480610fa634543e285a906ce022c49189210ebe1c94336841f0d4604444f7802506a2001c64a827101e2164a088c67f086210cc07486750cda10b4213841f04b60a7c11980bd01820d340f184f9074a136408a825e81171f3c3e8867f086210cc0a780e91376018c0508513057a07c403080a30f8a19d440a890901ae207c43580510d6e2fe42708ced0222280c105808a829f018403187d10f9e1f4c68a87c5086619ec336842d083e007c434800701de03ac078816f03c60aec5448ba103de0d9c2d487a10e4a053c664875f124e23cc4168167025e04c464a8d070692118c315414f8fa21f3c3e98d150b520d9c0f78061014602843e2842d083e015c3af8bf9123a249c4a388f310e620b40b3812f192a2c3c1a48c35043e0ac41f4829282931c1c3c341118f9e1f446768c1d00f60c92032c29f04cd018603080638faa1f4c23d843880c31f443e784330cfe10c403089bb01ce00dc243814880c301940788111000e151403080631b2e368400a87d10f9e006400f8113023234c46ae8a89161a014c028807713b21112088c0631b6a018403280f10fa21f3c3e98d15086619b4218842d084e107c67f871918c20c44388853f0b12079c6c88ba1029e00640888d311512014c028812f19922fe464a846304b608ac379414fa57201960318da11b6a1f443e7867b0cea01946d640638fa21f3c3e984330cfe19ec3368431085a107c031848701ce26ec0d2816f065607940a7814d192a1d4c4528d550192362400f88a886570184031848708f610cc216867b034a05bc07587cf0fa219fc21880e7137619d45d080ab19e20cac12d866909ee1a2426b8ced139e1f82195c7d10f9e2e84031867f086210cc24380e7137602ac678846300c210b433d81a502de03ac0b080a9186a109c19e822b062219a4630868513f2018c243847b086610b433d81a502de03ac3e787d10cfe10c407389bb0fa6345467f8a190e320aec06489cf1b0906963e787d10cfe10c42198063090e039c4dd847b00c219ec33a866d085a109c20f8a890aae0aec2b480510a062fe4188825b08e206940f38593174209c40548c95045630d20d2c061085a10c403184870f9e1f44544867f0866039c4dd847b0aae0aec0288bf904b6087c21386750cf615a42818311059e09d406487d31a2a16a41b381f10cda107c095833d02ce32540ac8825105207944a3892302e2221441f832b080a0f6c0d28cbf030a2c322abc7d10f9e1f4c68a8a890b520d9c0318487014219fc218843301ce26ec28982bd03e21f142ab812b0af6059a2abc7cf0fa219fc218843300c6121c07389bb0cda10b420f81e7174202a40558c3519e2118c6838557026209c469a8c9500a20d441158bf88a071f3c3e88c611512018c243867f086210cc07389bb0fa634543e2866d083e33fc38c8d510a0603240958d8503ce007c5d08125038203b4707457b8fb220b2031c06302931f4c3e887cf08d20284664850f1a2a169423988ab121a20ac45688f3121e249c219867b0cda10b420f814903ce2e840f5857b01e2161c5028d5102de3554544875b02d515ee3e887cf0fa6345405087c50cf619b42c987250ebe104437d41498fa61f54356868b08d203ac2c48a050575018e3e887cf19921f4c3ea84330cfe19ec33a8431085a00dc07389bb0192014c544816f08d21ab42c4868b0ad233fc1708d751b0a153c6be4061804a49b403187cf0fa219fc218843300c2039c4dd81f1004a19ec336842d083e05bc0f38a891742014c0288cc917f205242318cf10de602ac6c8812f192a4a9458741498fa21f3c3e98d150b520d9c216841f1a0e04c431b8167104a251c46d857b0e4a229464a89ef06a1018e03087d10f9e1f4c68a84330cf610b40a4816f151216a41b38062829327bc37e847b02911bf615d8589057634f42ab86951aa9155e38487f48577350c6a887d10f9e19ec33a8d4900cb15a42a78cfe80c702843e787d10cfe10c4219806101ce26ec28982bd03e205ac3fb882d11e6243c05087cf0fa219fc218843300c2039c4dd8513057a00943e286fd029211ec045406183f61f443e787d31a2a00dc0a482bb00ca018c0308bf915120d9441e81ef0b5228a40b5408b80e21f443e7867f0cea1adc2ab84e1161a) (q (ReplayFast.packedGroup 6 0x2f2e2a7872297930c8416a4bc78cee1a040fa81f909ae02625e2c4b109563f025dbc54f087f10fc4509281092a138c5db846a950b15cc542440f881e1ee25e1d281092d2ef62e08530977703b48864bb981da442221fc43f08da11a45dbc56b15f12ed60078aec976714bc5d8c46d175f15ac2344bad848a08ba5d5c0fd05e12ea60078f22921711ec4854ba781de45725d2d2c5045929ae2458a6a961b16241aa84690a2e2c325d1c00f005a1f7a5cdc4ab088d2c362348b0d0906179a5bfc02d16eb1f7c576928112192dce16c8b6f90f61f8a5b5c70d0a8214fc2be85e696d31e343c283cb0f552d4e11586b4967f0f443d54b298dd21ad2592c36f0ec92c86279847f08cd2c7e19182d8955b03f4177435388ce2ab4234434f86a610641a74b1d8b82150458dc545162b290c223490d921a125212cc2590ec9179e2ee85e70d052c4e07885610a812c460788540961f008c22e4b0d8e1a150a585c24d045d2c26923844295f314bc46788cb2502491c24a890d087d2bbe965853295db290c2214ae985e60b52572c4991ae214c2568c02b075d2ae61d488e684930a6c124822e955b13f42c94aa7832e07d40da86829263174c4984aa59ae21262544c323148d2a1e1d7852e950b0ca401a8144950711ac2348a8189c611b453ed24d092929ee1b3888294f311dc2334a7588f6119a539c02708b526e611b89b894d700749834a69801a248a533d31702892996939853294c3211c20a4a5f8e1e4b3a52ec47b08d1295e3458023260e11742d6861f0d05295635886ad06f2293e2d88764949b00ac79b4a4ba4921252524c015001a3cda523c2fd05a9290e923800294830dfc18982f09477036c0354a37846a08c251ac02b0fd528ce0a188230fc528c601587e6945b0c8c515c7e710fa0b52514c7eb1176125250dc36b0699283e4a2825e94071484073430f861e0872500c7790d0d27fe3df86ec93f31c6c363491f923e1fec3ce49f5853608fc11749f3a48e10fa4f8c4d108c127ae1fc81e6939312ac4e449d98192020a4e0cefd001e426a4dcc00d0405263e46e8947a52e126249dc4e308d524e62e9846708d2138c2b58931893235c446e48eb8ba623aa496c467119e24ae27192810931248e01687e69243119c48dc46d0885245e280846692270f543d5490d88da242e2718466920700ac064800b0fbe200c04148fb85fa0b5492d820691ef004410148f591e22532479c69300521182477c70f075223b607c82ee91d74b2c46e48e98a5e49f422348e781da06bc0cd48e5804222a2470c5c109c6126246ec5d30a65236e37c88d9928a22720f6c619140102362d3808c834f07b40d344bd83da12f2166c511059901860f7806088a307b4228441b8c12106a2cbc60f0b2d09de3e4827691af07b4710411583de0452094c7c90251219e3e58866915b07b450d489b86d62c3a3b0c7cb0ec11d7e3e5875e835307b40d447b78f8e1eda3dcc7c70f711ece3e387b28f6b1f1c3da475d8f961d7206cc1f101b103560f880d482d707bc0b5416783de059a0b2c1ef02c905a60f781688f3b1f243ce479f8f921e7a37cc7cd0df121c644d8870911b23cc456484791e6211a3f5c88d0fd521fe446887e9073223441c47ff911a1ffa41bc8e7106d20164738804918f2434463469792461a5a45fc92311b922d649d88e4915f240c48b4835920620d2455c91b11f5200e48d88028ffb24b43fe45ab925616aa452c92b12251a5e47b86968ccb23d4332489d91de199244cc8ed0cc9225e4758664912b23a433245ab91c216aa20ac89708291f5e44a841480071f5c00147eb8fd6000a3edc7db0005074e0f581d283ab07ac0ea40d783e2035a0ebc1eb03ad0aee0fc82ba8987008c2614893805228aa40fc1f1103d053e304814e90d71f3443541cf86e2073a42bc51d10ad224601088b4911f0dc497c4885804a4b5a074c1f901d1038e0fc80e281c307e407040e783f2039a072c1f901c906f60fa81bc83cf07cc0f341e383e6078a3d5c7d10f551d963e9876483c307cc0f041e583e607923e1c7cf0f851ea63e887a88f4f1f443d347a58fa21e923d1c7d10f450a4e0fc8292847708ec20a889310bf248c42f4883882a19945de88989103223c20a4873882a226c44c486583b202fa42dc50108d5210e07981d9033920c64a38872905f0a2413247e38fc6000a416c29f046520a63c886c0903730e40a4c3ab0fa21f3c0a44817819202d2407c0250439202e17e82008feb223440747e18fa21f3c9454433886619fc21880e7002e03923ecc90312611e86043828e8dfb1bf442d8e048dfb17542e88e008df719d433685fb0af703ec2fa410d8af6155c3e8810d0af61dac64646f38faa1f440508d0b0ed632c2334c25d0db918ae2eb849883ff18ac6e681ff064638f2315c1ff06420ca46e845a583b203122d0ce511d720c84735457b8fa20434633876918d1155e3b7876d00bd113e2278d0e8a4f1f440448ca50ed2328a281cc010ed63062238cd8d09623af2057c44b130202bc4c7444b815602b459a443999be336c35d8c0c865707040188325816e000c928880a811b05ac239808d105d0b3602982b500ee1fda15dc2c701c90a4e29382cd01cd09c628e86190d05097e3e686fa835b1f441ba8764834b1c2c0b7c0fd0a8504a61e1879e824704a40028122829f) (ReplayFast.packedGroup 6 0x5263ea87d30fa21f3c33a866d085a107c3428c370dda1bbc2718291029209d43c3828b1d361d3c280865f0fd236a42fa81e71bb200c4919834907b24b0c2198c471c0110ce07c819c87b330dc0a492331c921f3c342828b1d361f5437685011b521fa46ec80310fa61d34231874f06261bbc1488859142a08a2145d233186e052434a8e4884eb0f643458c3702921f543e786ed04ea14046d44275829230dc73c867f0cea31c426b8e930faa1f3c37780a304ea12dc6bc825d07721f543e786ef04ba10cc14543b9803e026a13ac67f0f9e1f5461b81490cea31c426b86ef0d0a1f4c919825d1c9209d41dc85a10e9a48da2d0c68519d6001a1dcc149186e3a8c6388e930cea19b42fd843918c6001a13acc37029248cc72480330faa1f3c377825d0cfe1bb4336867518e2135c751837f1d260a4427186850012001413a83a50bf6380421c832b0dfa48ec6ec4275801230dc0a48e491cca052461b86850fa61f3c3f3869510fa3a6c16c83130e9d05263ea87cf0dde30dc1dc9233054a09d42d083d90292396c6de8009004600cc6468b751d1516862d082750faa1f3c37684e3186e1a1463887d1086210b4213841f0f0e099475e8e3704d23b1c3458c8d1d16125400a88b124b2491c94d820713f2111a0a4cc3718e219fc33a87b10faa1f3c377825d0772052465f45a1877230dc33f867525d6008414081490b4109d61dc8c370cfe19d43b3827525d6008414085a1997e099213ac3b9003e32dc3b392330d0a1f4c3e7842d083e32fc50b80070b421d349368351021a07fc13a82ea8b43001c3b38a17196e32fc3459233186e1a14638842d083e33ac66b8c5d069604342d081ff01ee1bf42cd89a100be1cac6304cd78d0a48cc00387cf0fa610b420f874f0fd203bc1a44cbf87721f543e786ef04ba0a2e04f828b000d32de33f8c370cea31c43d84c8d98e2323475e4c9999b2338a50bcc370df6001a484c6bb199d1ec634584d68b371f440448cdf0ed6149a0a4c6850fa21f3c3c287870292063404f43b98f9e1a143e883b90f0e0f661d581498cea1f3c3e886850f0a30dc33685f718721e1c1bf85c10faa1bbc14886ed09c610b420f9233054a1f840a48df71b3607941a58cb7250a37321dcc68d07b219d43368c37077217ec21381bd18e219fc26e87d50f9e1bbc218842d083e0a3c2cd84390f6238dc70c8d8d04de0a9455a81e502ea2caa3d8cc71084e10c414780890fa2175c3b48df3182209bc6b244398faa1f4421c459b98e2109c218828f07b219d43368c37077217ec0de867f09ba1f543e786ef1b02382c75e85d7181a2bcc03b82a501ca26ba1dcc3b907b31a2c51143b998e2109c218868d051e30dc33f867509ba1f3c3ea86ed09c61f4c3e8842d083e285c1dc8ebd1c6e3634008826f092a30446078cbf11610ee661b8c710cfe19d426e80890faa1f3c37684e30d160ee43c887691c5e3a046c08491002248cc4588e51248e1a542238eb90a9e32621dccc3718e219fc33a84dd0112109c218828f0faa1f3c37786ed0fa61f443e2866d085a33946088ce9056e0a94072826513620e940f885130622097c628891112120d841dc887310da0f643d8875f0b36335a50bc68d18e21f3c3ea86ed09c61a2c75b8e311d0a3614008826f092a22c492c9247040633242368a16944710c42168427083e33bc2588a23095633be6388e81095a3602675c7d30f9e19ec336842d083e03ec07980f90b260d243a74ce7867a0562670c4b71af1337692c820499b7005438b8715136533663e987d119d21aec6074c4d8faa1f4c3e88ce519c61c5c6264cd58ba614c2664c0150885331e4368898998b153c2224cc390f60b52660c1af013d32fe38b9259040d03fe2ea80fe9977007c050c1af01da049a02fc0a10d72017a65bc0311c69329e2f7849e993f2d745a2813713b52d9e3b48b66993b019c35180689933197c7524c978f36220a634c70f0fa21f3c33a866d18d1325614080210431324e39287b699231c1c2c94c8f804e1172639c01b18e5323675184ab1d15321e2b58532990309a44dc4c75802a111a639c243043131c60318c7093c700544f14c71986e1f543e8867f0cea1a2436e86db18db0a2426c41498cbe19d433685f5029217da635c015249931a63c38785075217da631c767084e107c1d680fd0df90a2e0028427083e0a2c07783ac98c31f4c3e88d0f0ed632ca62ec67b0cda03f407a859298a7491c2224c0998121be2623c1c1016d182e3058442988b11ac29c84a0987f00544d94c378faa1f3c27b86ec94cb29944514c3590fa0b62618c54f0a5930be1448262985b1a443434c2b80ba03a2614c5d10a65309e1d58266983f0e941334c1d8b221d4a60dc4e30921304e2e88aee981325144a54bff848608ba5bec4c909390f9e0448769092d0f661ec83ed07ce2df463f80bb02ae079a5fec1f1113a22643f9888701ae10440b54bf98c2e17ea5fbc0bb17e52fd6014845c97e70ff40f24bf18b6a16b42324bef8e1a17c407d854097db031405f82c301d12fae940849497cf11b42344be58ff61f72574c31315d12f8e2558447092e15142e0854097c30c4c1184bdf80262dd25eec03116e92f6e3f1883502f92f561e682bf08692f4e0158b74967f1e343c3861b167d2f466be8d7b08692f3e7028e0308692f3627692a104bd))))) (q (q (q (ReplayFast.packedGroup 6 0x4a0424b80631919041e293805b0dfa48cc04a8869020d02560a48007012a1a1c3868707246603b4083c12b0cda19ec2c9846b09c6023c61c81071bed025604a8c710cfe19d426e8007030a016c04784710df6238c70c85a10de61cce5798b7b02e6328a2d0c149084e107c1d682e70d0d10ce07d85f1032d062e5468b2d02ee2c9a04ac0950a4e1f443e7843303161e24003814903121a1c383859b8e4e38520c5c6750cda001c0c580f10bed10ce0b885a102e230e4047812b029219ec33680f10d0e1c1c2c9846b09c648cc083ce4d0866395a04ac05b011e052433a866d084e238c70c81bd0bf6166c04a800701e2041c7598ec710de174c6468e8b0a9e33322cdc6750cda238c2fd805b1c32166c003805b011e05243e880f1020a03bc759821d1cea3b1c2e98e390e330bf462d459b8b3619d433688e30bf6016c70c837b011e1aec00380f1020e3acc76385d30e2a30522cdc6750cda238c2fd805b1c32016c04787d50fa2166c68580070de7174c0788eb28b37016c04787d5000e03c40828eb31d8e174c38b8c58830b018c095866d083e078c471867f0cea31c426b8185025619b420f81e300b6166c646837b00b61f4400f8559030e363471c826f1821166e095866d083e078c0c38557875609920c2c557078606122abc5570309061e6388431084e007c2ac828e830b04ac336841f03c61f443e7859b0de606140c387888de71bcc003871906f6023c63887d50862109c012801f004e288c1478af50d762ad238ccc710cfe19d426e926309ad166e02d85270b36197c37ec7271d91166e02d8ec70e2e1c54095866d083e078c379800718e219d421884270bea1bf443e87190336046400f8559051e166a38cc05b06fe0b5c1d28e748dfb00241bd805b011e17645cd80271d151bce095866d083e03b40f14557825619b420f81e3086210b4213855725fa1af600c88e28b9b25042e2c32f0351155e095866d083e078c0f380a30aae17120c8c7d10f9e06440c787888b8b31c433f867509ba18540cf817100b6023c21884270ab206a41478841065e1fcc4a0879d0e2a1c5c2cd88891892006401380e91446264c6268bfb00ee207a2cdcc710cfe19d426e837b011e05243ea886f144624246054557825619b420f886903c5149e33f867518e20dec044843980c6135a219c57312610dee638805b1d7a05241bd92891d490dee2198c71087238bc294805b1d7a05243ea87d30cf619d4216842706f631a47358eb706220bf4356806308c63a042b4854f18a910ce63884391c5e14a42198eb900b63af43e987cf085a109c75b8c691cd60c4417e87330e5a317a21ccc7100b63af44f78e510ab230e2219c05b18e2042c75e408980be02221f3c7d50fa20f9c6068c190d72305a1f3c2690faa1f4491c843880b705243ea87d30d5a1abc2438431085a016c3f842779142138c5f5405b84ee27bc02d83e708661e4434a8e52886719fc33a8c7100c6135c04784ab01121f4c3e8843287cf018c34a8e4480b727bc13b867f0cea31c403184d702921f543e986ad090e1abc3b3808f0fa219ec336805b1d0e3a1432f87910bea15a473e85d119be342c6878cfb0d7a1c6460c81cf18b5016e047806302921f543e986ad0d5e08d4236867f0cea31c426b827713de1d9c3e8866d0956149c02d8e571ca6197c3c885f507ce3932293c67f0cea31c403184d702921f543e986ad090e1d9c04787d10cda35546a8865f0f2217d46a483e78ba2337a02dc4ab001e2724017889f11421ff4940805b00b20f9c3ea87d30fa2339467483670b52144c15e875f04be251449242778a4e155c0fd808f18e23a942e886750ece19b42fa80631d0219fc26b87d50fa219ec75b85690a9e333467d8cf9095a12945118277050230522abc1490faa1f4c35684870d5e10c421687f08a4f31c432f8eb924661a54728450b98e23a942558e7c8a0712642718c8708d510ce3938ce887b30c7c16a410d8ac61182047d233011d042e0a48a76811f023c280837a81231f4c3e7842d083e20843a9408f9c92023c751881b246d023e724810b1b5202440868e4900661f543e7808f0ddd0a2e2c8834a811f052473286750ece19b42fa812b1c921f543e9829107b20c4c04782d910ee48d4145408f86fe155c1c58e01145e066c047800687b348dc3e987cf1839043673287671c9200cc0a487d50fa61f3c33a866d085a107c6ec8349063e042c2fa810d06fe0b6443b92350dde0a44145c22904eb08d4357410b8cbe48da048ce4902920244388868681231f847518da918e23a4c3ea87d30fa21f1433a866d0bea3a3c13a812b01ea10cc145819b000e042c048808f0b8a155c2e6852700be1da465c8cbd14b6142c030408f812231c474987d10de6166c02f86bd0a064a340478ce11cf10246638867f0cea024426e428b9b5209d421980f50cea1f8433685f51d4631c474987d1083e079470086fd07b2168414587b1996a05cc58345a18cea109c4e781bc886703d43f08ea318e23a4c019837f074a1bf474b87910eea24cc96087e687b331c474987d50fa219fc33a8b8f17261ae435d8b7b165a272c26e42758cea1f8433685f51d4636a46388e930fa2107c0f38dd904ea0e9470086fd03822e4c145c7911d2d09d633a87e10cda17d475187d10f9e10cc70086fd03822e545c9876b16bd) (q (ReplayFast.packedGroup 6 0x1b403385af0a4a061262dc2bd0a26097a1aec3670b5205a41ae80d698b31294254889898ab19440f3458581fa1c4462c82f110120fcc0f2858518a9316638880fd07f224bc0f28c558c8a150a626c5d50a6116d62da85ad08d1311e2978c39a4fa111261bc4fb09390d0e1a18232984b15140904c238a4a039a60ec24300361a345d6821b18e6306611883f706d2016a60bc28104c930562d78592981f0a740a44beb85022faa606c2830d221b7a605c36f02912fee3468a7697d7098c1328471145d02e616180b901c92f5e2a787d297ab0a0414184e0976b0fdc9814b6b8f561e225a7c3cb04c92cb63268b2787f61f0a587c49d0942119c23581918c7e064252dc2830d221b8a517c021050232545178a5b04392c363c8872295eb17445724ab58522098a553c26504c6086410e8a57078a2a9a559c01b04ae08640358b210a020aea52dc3c514b52a9e1f88a5b8582052252bc21d06e20862517c281004232541b8821c9447032402c44df8036090c26f47ff8ffe0162339c61f0309137e10c83cd0435136e26f867309b51ffe3ff88a6942f17444fc49a1853e26840324a1584ce0f1c1314a0d849e08ba0c8c5af032127e624c8d710a6527be26c86de87370e6c13243b985120ee24ebc267134308bc13183ef06d6238a4c9c26711c6098a497c3f902ae192c0f349098542099a471c2c5078e052244fc36b0291216612286b29043370c69987e983f207dc3f4481f9ad6206c6af47e980361fa240dc1f303ee339a3fcc1f303ea1fc61d281948fd3090c03347e183f207cc3e747d5804a07d40fb80ef25a11f4e3d984468fa30e9c2fc47cf853e02f23e2c01f14191ece93e85308f430a943a94783a48e33223a9c1f903e602f239bc02702411cae0fa81f701de0482394c7110a7d1bf636e86df07a21bee31287a68de70a8411946838c96078233fc647030919ee3de874c8ceb17b424f466d8e1e0bba32fc4ab0929192616387a08bcf2c9439f92f08b371d14592458b8b5a14d42c9457581ee162c384853e8adf154c139456d8c92149e1fd874b0f85142e260849c89ab135403c807f13151356559807b12d512be2c8846a83ab275c0b340cb908e23c406581d4894f134c587447184c60fc4132444f8dfe1bc221ac6190c3e1502218c09f01320b1c073442d8ce206e42b0812702420dcc5a144278d12135420fc6ff0dbd0f9e263849c87c700c46dc9317016e4a5c0a2437b849a0cdc118405b80b62f5213ec05b161909d602d8a5684e3016c553420b80b62daa0ffc05b0bcd064602d8270830b016c341414980b610d2085c05b04c608bc119827d06d610d2083ca43088902562e084a081231ec45c9408f82ea2b8a044cc23184a1da4610406385e61c8a02fc015125e111202dcc370112016c031805f24da37b2031c08900b6023c0318e8a811f022402d8431085a109c20f808f004a38da047c08900b6007c6c6808f06f609bc04a809113c502560a487d50fa611b4356409182921f543e98274811f022402d808f18e2323401184708113024408380950111041e638867f0cea137401184d68113024400f8091029231c43ea87d30862109c044828f04161aba044c10b06f602240478149020e0614137868704ca0eac3c183e703fe06446f985d31c5507fe3ea87d3193106463f08265075615d404781910ba627bc6fb418586f602243e98c0f030a06460a486870e0e1c9c757418586f61f4c6078089011e052434382650e0e0eac3c183e70ba6166a083c431085a109c20f8bd106f6023c0a4868704ca0eac3c181071ac9042e04780631445041e2e983e68123001c07580ed00be30e49198dcc80bf024408387d30fa204ac085805f03223412083c10b00be0dec0838091025605243ea87d30d720614680410d8c7a0fb41f1410b820e128c048837b00b6023c0a48c710fa61f4433a866d191a11c4011846110d2158c70c85fb1d66174c227405f820e128c02d808f029231c40ff857300be32342388eb30046043202fc37b020e017c0ff87370ade15cc3928635011e12bc25884a7012204ac02d87d30f8a10c42168427083e02545e8850b1a4223c43f0894d02160d345a7843987da1ee20ffc56b00b610e42b681ff0cbe025476441ff9d6607fc757443980b615ac21c837b020e017c31a808f095e129c3e288f1129a1eca21ccd2703fe3492083cc710cfe19d421c810683ff1f4c3e78bd6832305240c2c67b0cda02546488686821719b420f81e30322498a083c10700c6042c236805b1d16121c6ac802d1769042e0a487f8820f024409581490fa610b420f87e10d0e1c1c1a68c7d246607fa048c063020e061404880090cbe1c2c3e787d30e9a15ac085805b1d8e3a2c6468eb3030f153c47441858a4e041c02d87e10df9041e0c28091020e042c1bd805b011e31c43ea87d10cfe19ec33a866d1d8e3acc2fa806309ae15a47458c8d0a9e334c6678ccd0d76174c60581871c310616031841f085a04ac1a68107030a149c1bd8c710cfe19d426b86f30e4e2682379c6750cf615a4095866d0b261bcc757926716ee332c09d8c768de71ca43958c78820f149c02d81068123149c02d8091020f197c37e809582924a22048c149020e29dc08380950256016c75988690121168699187b88123016c0478e190ba61684643923301211686047805b119e) (ReplayFast.packedGroup 6 0x377446f92a30f2e16fc440889501a605a23aec1f303ea2aea196c0890cee10943b387a903e607d4196875d157705e40bb876d15451d763b3866f083a1f0c39281f903ea270c3ae892502ea25a4289850715be1b9456b475d8eba1e52513c1f903e625e415e8b60938707cc0fa8b6302ea2b82047c1f303ea023a492c1f903e625e4289850716c21b945ac479583e607d40fb89c302ea276a3aec5cf0b9207a4663438383f207a40fa81f715ba2c1c5828971139a2c0c1c183890f920d9c2d482bd0a2621cc49489110eba1e4437c432d8ece19bc20e80890f861c9433b84250f5207cc0fa8bfd07160e0c1c48795065a18de582817317210cb64f3872503f207a40fa87cb06ce16a43af891d124a24a4513894510e633c46638cf902e618ec31b81c512e22bec580832d055e1bac3a58aba99f307e40f9898118b60abc5c786e7166933c60fc81f319de05cc4c08c5b0a0e2e3c3728b8099df07e40fa897118b6141c58186e515f51e5633b84250ece1ea40f981f519d62c1c3c987951d6933ae0b986151725279e0f981f503ee279c0b989cc998f1f2c1b385a9198e1d7a5fec1f903e607a40fa81f716be269c65a8add14b232cc3e4861506ce16a43af8925124e251462d8cb10dca32a431d850711e1022633b84250ece1ea40fc81f303ea07dc08b87c719ce33945af89a7196a2b7452c863d0c2a33ac15e82b9055e32c45ec80890d4e1aa43748cb3193632a42d480530a2202ac5fe4ceb83ea2b7433b84250ece1ea465a8615078607cc5af863d07da07dc52c81f9134e1f1c0f48ceb10e6253c94a8cef19621c9c65986a5193614442d3888299df07a4439891103f2316c4d34ceb83e62d7c31e81f714b207e44d387c703d20d8c1b38bd919661a9c65885130d56097c64d890f0b4e23c2674c0d70fe61f5a530c12f06b629840eb4ce783e607d43b7876b012133960f981f50ed2023e0478b6499c707e40fa8425085e0a3c011809899c337fc6b084b11c1133661b4835099af16d40c24cd3857e0a3a667c46708d611b42b58c46997f121c49c464ba1f6070481a42c7872609920abc15703c7192c0f140e9858e03a2260c4c1093d32f61528266997311a428b846a996f00040e0813c99331c1c3c64c8d98c2175497d4c31893e2ebe28a84a0968f186426e4b3182ee0b5a44fc3a5004a0c2c17482ef0d0a307c132821b057e0fdc13f889e963321e446782d70a620bcc55fc545024d2aae1d282648ca319443e149f1804627c2528c0f905de0da41784a3d800a062404f4a37840e287e16b89fb84d227761bf8264938b11e422f49a38b0e11aa2bbc5310aee1dd24ccc47b0d161ac21c7c0f9071d26460028098931709bc47b428b885607cc20e81f702b20a2c0ad498986fe0b5a4bdc54f187230c24b5c6810cee4b3c343868909c1256e0fc81f3017d21560fc81f309f202fa3fcc0f90ff1211634a8e4a903f007c04c47ff9a6608dc6e145b783e607dc07b85b68fe3391c6a289b91c4d074e0d481d3108a20ea305c0150c1500ee00f803a8773221c32e41d5880a101c0ea8302820f07e426483b8814f0f0c3ce403f84d2081a01dc1f903e600fc4bd8855146e2d1c01d87f1163208ac59880bd1ab6029c0138d73001210ac212842f083a00946b481f503ee1fac00188a7191900fe01d800503f207cc0fb8107025a357c0ac87ff10aa0064695802b007e356c4c4822b01791ffe0f9810703f202946ad81fd8a0202fa083c03b004e35cc0028009003234ac4b58855146e294410f81fd0fe2041c40f8b731add041e20e842f085610940128d690032041c69541fd946e00940fc8999134607f44c887ff05b635ba3ffc1f9132210ac21282cf062107f600c8d2b10aa009c6b98025001207d40fb82f3024615140fe87ff088907f620e842f085610946b481f9046a08bc0fe825d13151fc60fc81f7046a01440378d2a807707e40f981f712b6277442a8a37157e28f450f822b00de27ec695803b0fe20d1c6af8baf1389298e27180be938b002451947f183ee07d44e281f313ba294451b8a3d0fe235bc53185c1000a10ac20e834d02b615ac93585891af5294600281f303ea0dfc0b981951ac11fc642a8a3703ee28f453180050cde206c19f84690b1607dc51b8a3d03e627740fa812305b629440b9800503e607d43f88d60946f215400281f303ee0c4c0ac8d5f193228dc5554c9983e607dc09c813313b92aae0128aab003234aa555c0271ae61074217842b084a35a400281f703e60c4c0ac8d5f020f0024083820514d22142083c00903ee07d417981230a8a041a42ac0271ae60014004842b03f207cc212842f083a07dc6b58aab00de34ac01780251ad208dc4c48b1913f62afc42a8229062604bc0ac8d5e90ab07d40fb885d10aa1764646d259088a08142a28ac985e6048a55fc1f903e62afa531c1f703e6277400281f5032e298c0ba8d60957f0a4405480bd1ab52aae215842f004a006412d496b806e10ac0fc81f5085e07dc4b589c500a22aac55f8ac90456009412d4ac983ee07d44e281f3152a00140ac8ac9025e357a55fc1f503e62a540fc896b017a2afc0548d5a98fb1a546c34c798ffa1f6a63bc4c90dc21dfc24f40b98a3602e2638c37106d208c2634c021051a0872631c30b022531862ea853298bf121c23342bb80ce01b429282ba98bb))) (q (ReplayFast.packedGroup 6 0x1e244a4894d129e181c75d886d07d2270c35386a50af22aa21f4c1f903ea25a40f483670b521d84478879b0a0e21cc56b82af0dd22af21f2c32d03f207d4086817512d218cc044867d085607cc0f483e515be1b9c3728797157a2b5c06183e9011e0abc05485071b5e36ec3e487bd1b6e1d946d989c30eb21d6c64b43e583ea04340ba8795011219f421581f303ee0f944e186390e822b1c0af812f1bd61ef43b243e583f207d40ba89690a260af43e686330f2a07a42d483e507d307d421286770c0e1eac57143e591e20e36487825e865b07e40fa810d02ea25a43ca808903e610241f681c703860fa41f28117157a2b1c373863915be270c289835d0072014402287e7155221743cb822b045239643de891c821b07cc0fa832d16be0e34658810d07da0fa408b86e7184104360fa832d15ba07cc5af838d19621e5c3d883c30c2a07dc52c810d196616a41b3885f03f2269c04481e91576045c31e87b9129a253c47888730a0e0abc56dcca90dd2308255dc1f9134e07cc5af81e90dce1b946108ca9055e18ec2838882887318f421c491f923e1d821c6c1f7065a29640868cb310be07d456e81f9134e07cc5af81e9084a19dc56d81cb857a16a41b383c3071a072c0e28415143a059a1c6c3c30c2a144c15e85a906ce220c0e18060821b217c19681f714b207d456e81f9134e07cc5af80890cfa10ac0f484250cee0e341b1835b17b2319c35386391962045c28987ab0eca1aac3d88725193618542d3810c90bf0cb40f98b5f03ea109433b87c915b50e361968b07160a0e340fb8a5903ea2b740fc89a703e62d7c04481e9084a19dc21784150fba197440c89290ff6217c64d8abb17b201443d587b10d4a1854094823d196207ec28986bb01b23004038828e95770cb45838b05071a2aea583c1f316be07d41f683e5022e18e46334b0583ea0cb456e81f316be109433b83c315b71eac3d84abb83ee29640fc89a703d2105449486ab193524a650e85a711bd0e360fc89a705720af45ec86a719610cb604481f903e607a40fa89e7065a05cc1da8981071a1954330859d0b4e16a45c68b71172221843a0811711ea249443982b9057a2c8c3548b8e924b07cc1b186ab164523d633e842b129e23263db87250ec91d0633e842b0e821d92430c1f303ea0f6c1f08b4b107b18e408b438d83e60cb40b981f913020ed44f381e903ea0e34591805105720d8c464811711ea2e3c3e6851307720f6c5a5863917221fdc1b182b900a207cc0fa8425085e01c403b818b02d60a3c41581fb10c220f21dcc363077123d60fc81f3130207a437286e71702030c59a850708960f7468c8ce89193279c1b181f903e605cc4c083b503d21f1c1f083b8871b07cc196817303f226044f3808903d207d4212867711920e34203835b06ce2d2c5c886a7171e144c31c81170e861c943a28b8d0c6a1edc4a688f10f5633aa3a1c67d164918e633e874316490e36196817303e6279c0fa838d07ba0f6c1f08b351696045c11586e7171e1e5c48e863911ea2dc248ec66f085610743e1834b0e1e1e2a47ac747260118e60fc81f3130218e4415894518b518e60fc81f311be26021c6c32d02e623240fc81f3130202240f481f5084a19dc1c682af057a2cd45c786a90dd21b9c5b88b81022e2dac28886390f521ee467588f4871b0cb40b988c903f207cc4c083b513ce07a432e888711be2dc41c686ab17210e36196817303e6279c0fc898103d223241da865d110e237c5b886a9171e220495a88731286109433b87ab065a0ed40b9808903e607d46758b9302521e7438b86bb1682062c44782cf0719237e029816a919307cc3e687cb171e1a9c5c848c18f562e4a3dac6a30d0e1c342b4479983ea07dc2a281228773014415c83b902d50cb60fa832d0f2e2c1a393c7270f6d1e5e33b84250f550cb60f981f5153a0f7c0fc897113ce1e3c1db832d160a0d9c2d487970f121e6415782bd15821b9c58147998f1e1e241b387c903ea07e44b881f3153a07a443988c9122233bc45e8b030dca2bec31d80ab09d91e5e0fa81f3011219bc20e8ebb0f2e1f0c08b81f303ea2a7431e87c903f225c40f487b516060af42898873110624a43cc87608f6b07cc0fa8a9d0c7a1f240fc897103d21ee44a4894d129e21b44398761055e1e6456088f10dd2141c57d47978f9207d40fc8971011207cc0f487250ebe2474494932310e60abc15e8ac116061b9c3da8116865b1e3c4f3832d0f12022475d81f503f225c40f9879716061ae435d8733156e23046ab805300a22bac3558aae918307e4340867703ee22fc355848b251e019a45fc1f9084a10bc0fb806f00d2095c460479783ea07e44b881f70d4e1a94557857980de01446ab432d8cfa10ac3b281f303ea2a744f3808903ee1d0c3a08acf02be04bc3de8dea811319bc0f981f5084a19dc20e81f70ece1ea404487c3065a1d0c3a0815f0af2237c4f3879702e61ec458088bf159d1e5e0f981f702be19dc21287670f522e4c5a58b8d026e1e5a46fc1f303ee057c33b84250ece1ea45af8cb5195e319c45fc13b0f2f37743c88de28af31d9c337841d0f861c9433b84250f5207cc0f481f70b9217542e7875d0f2a023c3e4879702ea249464f8b5d0b3a226445f85788f2f1f240f981f702be07e40f481f5152625a45638adb025e0d6c1f2859d0af2) (q (ReplayFast.packedGroup 6 0x6960f981f503320224958814f1bfe382421581f9084a1a0433b842f083a0694383870b0e121ea470b8e0d1bf22f3c3c885d119be13744488def06221c6211ec3910b8a222a065c3df0196222c1c841ab84d209920d2c08903e607d40cc8e1103e607d40cc80890349053e6ff8e0903f207d42518ce1095602744488ce31bf504360f981f503320224086814f0f7a38440d2c26705421a546fa414f8af204320a5c14b0eda1dac5ca414b96ce2d7a086c1f303ea06640448e171c120cb40f981f50332022470b8677084a1ea40a5810d0cde10ac217841d17262d943b783b517421f0c0a781ab07ba0f6c1c38b3b16a237e4375874b034a12845e785d11bfd06ae0f981f9047a26120a7c1f703e627b41ad836716a218e45ce414b811207cc0fa819903f2109433b814f0f52385c0d586b917262d944c2876f17421b9c372838d02962cea35cc1f3029e02240fa81991c2e0fa6704832d8f2238320d5cb61171e1db45cc414f83e6053c2bc81ab0dce1bac5c141ab8af2053c0f981ab16661b9459b41ab8af2053c086808903e6109433b832d03560e360f986e50f2e2e1a196c7bd03e607d40cc8d1d0cfa10ac0fc81e903ee18541e18765071a1b945ac89e112fe0cb45c2438d878618540fc81f303d207dc4f48b6113062e5c196c3dd055e0d9c2e28414829f02240f981f50332053c2bc84e303f207cc19686e70186364c3cb8985015a2cea0a5c0c302950cb633b842503e606ae3d58b98829f1e3c3c484e30ece02240f981f5033219f421581f90f7a38443c5870f1bf21d940a78d9301861b9c1558df5123a0c845a6414f83e607d40cc8089021a34740fc81ab029e25e45b080ad0dce2cba0d5c1f903e626045c786e70895053e1e1861503e607a40fb862f029e06ac283838d0dce27541968b38871b0f0c30a81f303d207dc4f48b97065b16a444b88f9035106ae0fc81f312ee1b9c4c1414f87860f740a7883b256a0e42086c08903e607d40cc81f915262a744b0810d153e1e5c551876d1c2e1e2437386e5035504360fa81f3021a1e5c55141ab951e030c54c814b815a364a086c6f703e607d454e8a9303320224704867d08561e3c3b686bb1c2e2a343c487bd0f161a1438787651c1a2a8438b8a91111e1aba044c1f903e607d4044810d029605e40bb896103562a7c15e8513065a0e3408b83e10f350e3619681f5021a052c0bc81f903e605dc4b081ab153e144c3e681e9084a19dc1f28c5b121e23c4303838c87cb07d40f981f7137a16742d48a9b0e822a82196c1f5021a052c0bb817903e6109433b832d076e0e363d58aa2865b052c086817902ee07cc0fa8631022e18bc54c86eb151e0f740fb89bd0c5a2a6c3a08aa106ce07e44b081ab153e08f628982bd03d222f20d5c10d029605dc0bc81f303ea06ac318862f022e1b9454c41ab821a052c0bc8177047a06ac0f981f50f2e2a8c30387c903f225840fb89bd011219f421581e90cca16fc1968a9500a60e3455086a70eca01bc6ab87bd0f110e360f981f703ea26f41b3816a865b08f40f981f503f225840fb89bd0d4a1aa45508a8b06ce01440b5423d83e607dc0fa89bd0b4e16a454a86a5154106ae0a581f3021a05e40bb81f50f2e2a8c1db87c903f225840fb89bd011207a432b85070a222a6454a86e50dd21a9408b8a8f15420f841578367081d052e086808903f207cc0f481f5084a19dc3ca832d152625e41f2823d13860d9c0a586570a26141c5b08b590dca1ba43d58117165e023c1f582af0786103a0a5c10d0f2a08f44e185a906ce0f940f981f5065a2a4c30481f912f207a40a581170c6219942df81ab11be168c5aa80510d522c5a0a5c3e5021a1e5411e89c30b5207cc0fa832d152618240f483e90cca16fc10788f1124e0d9c0fc8979071a2d6435c86e70f2e2cbc3b0808f055e02b438a88df01aa2d6c0a58b548d7307cc19683e5021a1e5411e89c30b5207d4549860903d20fa4478890f16c2289c12f45a38b7e05aa1f4c32d03e604343178b59071b1b940d5c32d03e62d840868795047a270c2d4836703ea2a4c30481f912f202243cb8c5b011e243c48383c3065e1fec48f81290e2a1c5c35c86bb16b62cf45ab81ab031508f61f281f3065a04340fa83e9071a08f4316863116ba1d0408b43e583e60cb421286770f920f921c6c1f3065a04343ca85a30b4e2d6c5aa814b0d4a289c0f98b6107d207e44bc86ab162e014406c88190719052e0f981f912f207d454986810cee01c403c814b16ad0fa60f981f912f20f06289851116c21a945aa423d821a07cc0fa832d152618240fc89790f2a07a447888970cca250443188f90b7e08f45b086a70d4a2c5c5aa836311bd08f608681f303ea0cb4549860903f225e43ca8089084a1a0433b86f7057a0fa43d5808f02521ae435d8b57031608f45ad81ab167a0d7c1e088df00e2052c5aa41ab83e607d454983c30e3601c40d5471b884a1a0433b842f051e1384346820908921ac211ec1f303f225e40fa8a93084a10bc38d88ad167a01c414781fb04122c5c028836304790fa60f981f51526109433b80a707cb1eac5b2432d83f207d4086817512d20fa456f8513057a07cc1f28117065a18cc044879b8f72283c4a54579884a19dc5b543e983e607d41f281170f8e0cb40fc810d02ea25a43198795011207dc3cb87b9011e) (ReplayFast.packedGroup 6 0x72e30a87c9077607e44d381f714b207cc5af80cb00c61adc0f481f50396144c1828b0710d6243c4888945103221cc260835b17b2051c35586391936045c2d3863d11391d661dd81f9134e018c36786d91962328c03c86130eb22104181475983f2269c28982bd00c61adc38dc9450df10eee06581f9134e07dc52c8063084a19dc20683bf03420eec1e18c01188232d43678cb10e3601440298bd91936223c3d3870f26011c6e0fc89a70a26018c35b80d91032243c37c46ad83ea07e44b88add0196018c15a82bd156e1b3c31bc1f303ea2c0c0b98b8e898301441b180d9034221ca182c0cb060a32ca048c0cb03e607d4048441b87c21eda182c1f303ea18da0a3c0cb03e607d46338b4502ea2b1a065c4c10d76032a069c2fd11a614ba065c1f303ea066403180cb1ac213040fc80d30e1a1e2c0a3809d0daa1a1a0a3c0d309821c343d440d3885619f4031876503e607d40cc8e1101963584212842f083a2f3c35687611b7e15cc0698147060a37ea0a3c1f303ea066403184c1019635840e98dff1c1a347433e867703ee10dc38d8569199629fc67a8b89195633cc57e84a50b520ed420d40d3883a10940f981f5033210ac2178bcf0d5a1d846df8e110ae619f403184c10eca032c6b081d31bfe383468e81f90cee07dc25184d315de37ec2b485c30b961c6c67a89b7171232ac57e8a7f0eb61d641ef83b5028e069c06984bc8ec307cc0fa81990196358403184c11c1a07e40fb815f06261d8404b809904d20a3436c84d31bde1e2c6fd870f002a23ec6fc476183e607dc002815a8d5b19f433785930cfa07cc0fa819900c6032c6b0867703ee0c142b487c488ab1a2437f86ac860b1a3c23d84a6819707cc0fa819900c6130433e866f085610943408677085e107403887610196136434787a90e1e1c343838df9179e207442f83050b261154013845e88ab07cc0fa81f70a8a115429780eb11aa056408f887f15d10c160f981f5033207dc18287ef1b7d0c160f981f50332130470680710ec2032c3d4870f1bf2107421587071c2219f43b2881d10be07e40fb812b06460d346458c65159a26745228c8918de0d9c3ac83b50c120c1242fc6810cee11ec26c481d8d0219dc26c87b18ad62972065c7b10d0a032c23d8c8e819710ac33e84c103e607d40cc87611bfe1ec43838765083a1094217870d179e38343b38d1d03f207a433b81f71bf615a4256871b194233344d58af116ee29b466883b50c66170c2d480ca8f634bc403147618ec2127a38cc6eb0e311ea6031878b0f361e323b0c0630ec213023cdc6d314011e5e2b481228ec3128413382650db21bac3c4471b88561094217841d0a8a153c5e7870d16211c6634486ff25e215e43bc86da8e2b07e40fa898d00f22ada35dc7bd193113060f981f50332130435d8df48983018c337841d09821f0c15085788d7713040f981f50332171634a8e108983018c0f981f50332385c26085c5256237fa2e2c42b084a10bc20e85c4898307cc0fa819904ce0a846fa82a51b2600cc031882f1ac2109433b84c11bfe1e9c97886850e161c5414186dd0dd212bc35d47159bf2383421581f903e607d42128def0622004417e87df168226545619281015601e424a46bb9b7e37d421581f903e610746fc8349063e267c64180ab169513060318265093e130414186d703e607d40cc8dfb1bde19f421584250cee10bc20e86871c1a1c243858bcf0ad237e4188854f05fa315a35cc1f903e62e044da80a9186517162e88bcf0b2f1c2497845798dfe1bba293c7090b0e150a1f4c2bd0a2620741c843db8dfe018a1dcc70b25e10e4615e86f8871b0af428988da847b16a453d41d38992127a0d4c7bd0b2506960fc81f7021b095c033408984ae0862031c10d00c607cc0fa819901124ac40a781f9084a19dc134809d1ac206a403b8af315aa06943b3876d0f522bda0d4c1f303ea0664044806303f24ac40a789a5135e06940fc84250cee1d9c3b687a9136106960f981f5033202240d284250cee074a086c063034a07cc0fa8199011238249588dff029e04340fc81a91c2e1e2c3c786c711fe22e424b8495071a25b44d2860907be08f21c6c4e303f207cc05580bf1b250cb61c68cdf0ede33b20d4c1f303ea066404492b1029e069403183b91bde06a433b84250ece1ea41968c1117d20834343432d83e607d40cc808907d1074e70b87ab0f1506a604481f303ea066495881f900c6053c086866f084a19dc01283db065a25b44d289af0c120ed40d483df0c6620ec0e992b5025e04c41c8899b135a1d9c3b7876d0a4e1ea44dd43db80c607cc0fa819901124ac40a7810d03ee294c53789c707be18241ed823d876a08f21edc4250cee07dc3b3876d0f5229c2196c23503f207dc028832c8773018c0d281f303ea06640448e092562053c0868d1d03f207a4212867703ee07ec3d58e0d0f16385c3c886c7194a2bdc4d88a71182223fc48083df076a338c2ec87ed1bf6332492785a707710e3646887690ed6328a1c3c2a1045d0cb60338d3680c707d434086772562137426b802303f2025c13481f3033202247048891034a053c21281f70f5638343c58e170f221b1c48088fd0fda22bc196872b01de1514031811e865b38346f7842b03f207d421281f71bf20c4417e8ac5188628e44cb83b510161c8c38f80510b2d)))) (q (q (ReplayFast.packedGroup 6 0x36520ebc1f703ea040c4e680d503f225c40988051155e014c57586ab060a0d9c3e58add03e62a741ef81e9082a211c0ea81d705bb1de498041d783ea040c56e81f3153a0f7c0fb89cd019610ac0f4841d022e32643c6863d0e1e075c530812b069a2b3a0eac4250cee1e9a098c67d085604c41c181f503f2040c4b881d501ae206406a8add03e62a741ef81f7139a018c21581e9083a1f2c1b3835d082a04ac09783b307622b3c55b8ac3069a1b54166c2dd0d0d04c60fa81f9020625c40ea80d710224c8c40c8add03e62a741ef81f7139a032c39282cd060a0d740978131038a2b3c58087b70e96045a166c0d503ea040c56e81f3153a0f7c03181e9047a0b3420a83b307622adc56186d5035a1cec34342cd83ea040c56e80cb00c607cc3e687c71a5218dc08b87790d921a1a11ec1f703ea040c4e6835b06be2b3c5618639035903560ea81f502062b7406581f3153a0f7c0fc8971012208f432986110c1a1ccc57f82cd01aa045c3c4832f076a035c40883892646324a1dac1f703ea27340fc897100a6011401c8aeb15da1124744438983ea040c56e8091076e1f240f98a9d07be07dc4e6867d085607a440c841506ce0e0e3b28304865f040c0fa81f3153a07e44b880ab15f602a456080cb01aa045c11e82cd03aa2b7403186b70dd210e4604863681ab07d40f98103153a07e44b880d515f60cbc05486eb15810cbe08181f501aa2bec048823d03e6194c56e83b70f92075454e83df03ee27340fc897103d229845678639060a0d9c3eb84150fe6211c06b81d700a604c45758463160103560fa8103012208f43068aff03e6032c30887330ca62b741db87c903aa2a741ef81f7139a07e44b881e9015629845678639060a0d9c3eb87f3118e035c06a805300e22bac42b848d09d50b3604881f303ea040c54e81f912e21e4c0d38afb015602fc6d9423d83ea040c56e8091076e1f240ea81f3153a0f7c0fb89cd03f225c406581e9059a1dac08b81a715f602ac31d8a61047a2b3c31c8304834f1d9c337841d03e607d4065809102062b743b581170f861c9403181a707061cec97842cd83ea040c56e83b70f9207cc54e83df03ee273406580630d6e19f421581e90f3e24dc4a1932310e60d6c1b38acf060a18e408b863d119107560fa810315ba07cc54e83df03ee27340fc89710196018c35b81e90cc6196c28685130a0e1ccc31b8afb0da21b3404881cd034e1e7c4a1887306c60d9c55781cb8d4e0c120d3c0cb03e607d43b581118dca045a081c0cb00c61adc0f981a713ce05cc08881cb0206101c1c48861060a16a40ea809119d604a449e888702d6032c0d3817303e607e44c089e70222072c081840700c61adc1c481d519d60244094894112522dc449f894500a22c8c354886b0c6d075606581a713ce05cc08881cb0206218418285a903e607d41f0811707ba2cd40fc8981076a018c35b81e90dce18dc28981d503161b645bd80790c260b344878819118623c406a84bb09ce1bac5c042cd83f207cc435898083ab144c03b82730aa6241c37c41cb83f207cc06581a702e6260403181f50f9a1f2431b8b930d9a1b3c5bd809d00f2345a088c1f903e6032c0d3817313020abc15e8b350c6e1b9c0fc81f30196069c0b98981057a18dc03181f5056a062c3688b7b0d9e33ac04883b50d6e052c0948941065e0442081c1f30196069c0b983b513ce07a40fa84250cee040c32a859d0b52169c5c6830516e21d04492811710e623d43b387a719cd040e0f980cb034e05cc4f380630d6e07d4081835b06ce0d7c5a58305168218e408b81ad012233ac67381291282072c31a8b8d0e8a1d0a0e5c1f903e6032c0d38173130207a4478851307b618da0d6c67d084a19dc0d68c990f4d040e0fc81f30196069c0b98981076a018c35b81e903ea1f5c43987dd128a250c47c81cb03aa040c4418ceb0c261ccc36683e90c6d040e06581a702e607cc0fc8981076a018c35b86530df218dc08180910f3e052c37286e708962e02081c1f903e6032c0d381731302018c0fa86cf0206062a0eac1e9034e0ed43ee81cb0fae25143f981f903e6032c0b9898100c61adc0fa80d500ee01e40c587330da20e4431b41cb83f207cc06581a702e626041da80630d6e07d428685130e6618dc368818b00ee15ba0d3c1f714b2018c33e81a706b60d9c0a385e70609069e0fc89a7034e300415a83bb03ee296406581e90396198432c85a902060c141978b070829072e2128677039632d43d381f9134e069c6008077056a07dc52c80cb0cfa07cc0fa82cd1936075432d86130c1e1fdc3998cad00a211243da8bd883ab07e44d381f714b2069c60082cd193601dc15a83bb03e62d7c06581e90206282c41f832f00a2221c5ec81670d56070c18287cb0829072e0fc89a7034e300403b82b503ee29640f98b5f019618540e583050b520d9c46b81c303a9072e0fc89a7034e300415a81cb19621f241dd81f714b2032c0f48b070d4e1a945ec8c9b06c624a420a41a7877607e44d381f714b207cc5af80cb00c61d6404887c90c2a130420882b9057a2f6465886a70da20c1465185a90a1a01e418181a7107e0714443816689831d6404881f9134e07cc5af8063039632c43688ca30a1a01e426087f301aa02a40558ada898307e44d380630eb202440e58cb10da2328c1dd88410221) (q (ReplayFast.packedGroup 6 0x16a40fc89610f96018c35b81e90ede18c41f0808f1546181c1db879f1282250c47888730a1a144c15a8a97153e1b440c5408f80720f8404886310ede0294065817703e607dc0fa8179137a0d9c0fc89610f96018c0f4808f0c0a2a5c36686d9153e062c15e83b3081d023e03180cb012200e40bb817900c20f84318876f014a07cc0fb81f5137a16a43e581e9112a4c8c393406183ea07e40f989610a1a144c54b86cd153d00e60fc81f50122032c030817512d21e5421286770206181c30286030b8e023c56c87a70156014401c8aa88157018c065809100c205d40fa81f912d202ac56f8513057a02943ca83670b521adc06b81c102d21c6c415403983ea2b540fc896900a6011401c8ad315da4c04224870d1cf5035e0fc81f512d2144c15e80d71032243c435410383f207d404880cb00c205d44b480ab15be18cc05287950b521f2c03186b703d20e32055c1f50122032c03081750c6602943ca85a90f96018c0f4813102222aa405586650b7e07e40fa89690f2a0d9c2d4816b00a61aa456940ab8122032c030817503ea07e44b480a50f2a0d9c3e5806303e614342838ad515ae1b4455886e5056a045c1f681030155044603180cb012205d409881f903ea25a431980a50f2a0d9c2d487cb03e607a4094850d0a0e2b5456b86cd011e051c3b48110828f05d40fa81f912d207a43ca8633026204a42868ad50d9a023c36881cd00a20ae435b80ab0f3e070c49e888702d104c60fa86070c0a023c3668ad48253014415c81310cca083c06b40ab83f207d44b486b703d2196c2868ad50da21b340e6808f10e6250c3cf406183e607e44bc80cb00c607d40558a27056a0abc0c58b2f0da22d5c28686e700c102ae04881f303ea2a4c30481f912f20294065879506ce1f2c03186b703d202ac08b810300c21434289850716ae2d845ac86d10d9a1ba40c5808f165e0efc3cf83eb17c90186065809103e607d408b81030c622a4c30480a50f2a16a43e580630d6e19f4337842b03d2109433b841d03ee23c44a08129011e1e9c64c878d0e1e1c34030812b069a164c64f4103884a19dc3b387a719c9035602985110b461992055c09103e607d4549860903f225e405280cb0f2a16a43e580630d6e07a405586ff071a2d82055c0cb0122018c0f986570d6e02ac37c86ff16c102ae0f9862f16b2173c0fa8a930c121adc2128677120e1fec094808f0f4e1e6c38c40a58122032c03186b703f207cc0f481f503ee02940ba860902ee25e44ed8b6301561aac3538b5507822d842d387cd10d6243c49488f106b618c441e81468157024406580a502ea07cc0bb8b1701960244052817703ee07cc0ba89db03f225e402882b916c6018c35b867d085607d43b283c101560364038807700f2062c5ab86d912d6023c39d873f0e7a1c1c0a58c9f02be37aa055c1f303f225e41e081f713b6014415c8363102a2064443890f0df22d8435280d516a9029604880cb00c61adc0fc81f502060294055879512d205940b385130a222b7c3528ad282cf07e40fa89691552014415c816701ad05960fc81f512d22aa4028836303e62a4c35b81c10dfe2b7c435890f143a05920d3c59108d1059e0fc81f512d22aa402882b906c6205440c8887121e1be456f86a515a603562d3816a8157024406a87250196018c0f981f502f2059c54580ab0dfe2a7a055c1f303ee07d4065809102f226f40fc896100a2018c35b886b120a243c99180ab07ca045c3b7841a815728741b1816a814b032c048810300c61adc05586ab034e07e40f981e903ea1e544b48a9315be2b4c31987cd057a144c43585a700a6243c40c888d11e2035c06c84750c0a180c05280131629069e04880cb00c61adc0fc81f303ea07dc0bc8961137a2a7c54a851310d6169c029890f111a11ca0b3c091019607cc0fa86310c5a045c3a08a9a820707cc0fa89c302f22a8206ac67d08561d92055c1f501561a9c57040ab8122032c0f981f502f21a9c5504091819607e40fa810315ba25c405582b9057a2abc31b81cb00c6040c05580cb03ea2b740fc8971057a18dc06a86ad01220ad455b86d115e6184428686cb05722abc1578ac10822104c0f98a9d03ee273435b81e9083a16a40b38169025604bc0e28acf11e2226c4a08867059a2b0a0b3c10301561ab404881f503f225c415a8ab700c6032c56e82bd0c6e1b4457986110a1a103420981f3153a1adc0f48827110e1fec44c879f0c76069c57d413183820724508816881ab07d40fc897105722abc0fb89cd00a61aa457540ab83e607d40818a9d03ee27340fc897115ba032c06a8131038202a40558ac115f61bac0eb840b07622b0c0d683050b52059c0fa8103026207cc54e81f912e202a456080ab15f61bac56e80cb022e073c0e483df0b4220920ebc1f303ea032c08180d502622a740fc897101522b040558afb0dd6045c3e381cf0392070456e83df03ee273433e842b03d2075c16e8305047a220499188c885bb16a41b38a2483af073c0fa810303e62a740fc89710262032c0e480d515ba0f7c0fb89cd03d201440298aaf15d61aac18287cb06ce220499181d50f720b7408b41cf81aa109433b81ce8263035421286770262073e3b387a6826307d40818add03ee27340fc8971026200dc028804500722abc3f3885103ae0ecc1d88ab704062b0c0e7820900ca) (ReplayFast.packedGroup 6 0x229c43f84ab0a6217042e885d307b213ae17e89b30983088416a43d98d0a41641c1901a876f0bf41ec4367802a0edc206836689771a1406b8063076e11d42538b9b201e41ec81180350775129e45192730a62290c2e885d3006a425223ac3a511d9018e13d840d00c50bae13d86851b4a41a4820906705d641942c38389209e0bf4253846885d741a423a82eb209d11d600a82fd094e069c805831f05aa23ec43e88750bb2229423a8c74894f11b4243805f046e3bba175cda504f61a1417544758d7e2f2a21cc685206240dc81a84390a8a153c81984738b0e286221cc38d13a640ca1f6c93b09290fae34280fb0a7e150c30b85c10bd21244271846517e211fc0c2438d89564b3434285c10ba2174c81d901707071ef41d5878c85d703bc176838318090b4e13d84ab002a1a145cd88a1114e228c455887f115e0bac82587bd081a018c81e82fd0e461c843c787570f0e1d3c1bf831305a50bae6cc86850f221b1c39180f104d20bf41328471071a40f2031c7bd0d0a0e9c17580630f0d0d9e00a854f208236648228b9b114e228c43f927305d640f417e82d50a5e0c4c2b581ce85d74abc1d382a306ce0baa1f4d04f0956414a1e3d00b0956403a1dbc54f2082412c822835f8ba22e6c255819397862282047c35f032611d41f683b705fa11cc342808f0f7a10341f483eb078e178427b8c5f0f5612749558ef109461a7434c8237177e336c5e0408f83260edc1f6835f011d0ede1db9070811f023c23a847305fa129c2a284f708722c3a253c01509ee127462f84a318ea26cc4518237115e3bcc5868ef888eb0edc8284473876e410a228cb6f24ad112e3449044887307dc0fa8122885b1a1437686990e9d106e2b583130eae1d421f5c7bd07d5064e0c984130a9e0f066d9835c832740dc2a783c0811f09ec264882f16fa30bc0e98289011e0fc40c983ad0dd20f2c3704413882610562e092b0882714c4465924718ea128c1f0c4f709390f061f083c0878f074c1e343e9905e2df461782890dd231da1e3c68507d2127a0c6c2d90eee0c4c3d68754811f13244178c2f03a60a241e3808f07e206341d6441189c60252207c6eb0ea91036142839a8813131c0c244078bf200e2202c2fd08030e2c2ea927887db0edc81943c788460f1c1e4808f893a023c04e43eb8bda19d40e983e9898e2da21f2cbf10ad10f8600083b087bf2d0c95f85b308c90f7627b8b7c87b7047c9698126878340dc27b854f0942317c2e08ee70a62003c1d743bf89ee317a1ddc7eb11aa31321dbc4f713450ed62e083b4876313dc667435f86c60d7c1d843b58946127a1d9d0751b760e221d8c0d706ba36546d58d8f002a13dc2c38035093a11941c8c4a308da2bb21c6c39307190d7e1af852909ee12841f3835d0cde1fe42fc438d82920cd4176435f8d0a1ef41d3878704ca20bc1af438981fa052c1768383873a0e4c1b3c335029109ee13d829904c50d8e6cc835c86bf1e3430d891286bb13dc587432f875e14c20f7cab318bd02360f7808c834b006c0d2432d86fe0cb2182c3f1145d0b7600f842c859b0f0c22842b581f2227a157c00b13b109ce4eb8232814f1854053416f8e2205ba120c01f198108fe07b923a847b2684416420f8c7e162a0ebc0f5103507563468858839f1c1c95641cd8e0e19ea06bc0f501ad0246348809082af0fe40ab41cb8d2231a20e1c4010ca106b62008c5483171fa460e41778b62166a0b4c68f094d059e07e872882cb1c445d5415f8d262fd20a5c7111559051e1188233048208fc60741318dfe1aba094c0f505d9045e2ff86670bf9044614d823282070d1c11940d78e160d0417640cb8c361e9a055c3cb0efa1e9a052c1ef06be1f72048c021051a0862047c51b01ce07440724063884a19dc030d2f10f5500e60f981f500c61adc0658091007205dc0bc808f022e029403086530cae18bc54c80ab15460edc3cf893f128a07d40fc81f312c21b941c88a9e815707cc0fa80cb011e045c03181d50ef21a1c36a8264814b109433b87670f4e1d72030c1f303ea032c0478117014a024401c817703ee05e44de85a903f225843e580630d6e07a4055840507ba2a3c06b806115461e7c4a088f10a261b9c54f406180c602943e580cb012200e40bb817903e607dc0fa89bd0b5202ac202808f022e035c0888871081207e44b086b703d2018444e894502522a5c0988103031504c603d82728253018435b81f303ea04a206bc1f303ea109433b86070c0a2a8c54b879b0f4d02ae0f981f501960294048803902ee07dc0bc89bd0b5207e44b087cb00c61adc055891101ae062c1d982b50222196c303860515462a5c094c6cd0df22a7a088c9430d6e07cc0f481f50cca1e7c0308aa281af07d40fc81f312c207a406b86650a1a144c54b86d1153d035e0f981f5022102ae05280cb012200e40bb81f303ee07d40bc89bd06ce07e44b087cb00c607a406b818b01560446303860515461b6454b40ab819607d40f98091007205e40f480a50f9605dc0fc896103ee26f41b380d7031616a403186b701562a8c081c6cf071a2a7a06bc3b3056a21ca055c0a50196024401c817703e607dc0fa8179137a0d9c2d481f912c21f2c03186b703d20edc3cf887312820af415a88f1153e062c28686d1152d023e05280cb012200e40bb81f303ee07d40bc89bd06ce))) (q (ReplayFast.packedGroup 6 0x41a42a79064820b04144e743c78d0a0e7417883f704cd0e36250849d0c7e18642fc4105820a03bc00282f3078e11a42358cb9011e11b4241843101ce128c188842908560fa413486510c160e32328c4f508110f1e08280ed01de03ac080800505e615ac328838d002a0f1c103820504d208d4131809700da0b0c1f443c7802a213c1e3887b0caa194c32c854f20860edc80643e9812e280c04f43c790a2213c2ec927710f631d429783c707d2410c1db9070871b40ac81985a1206240d434a838c8ca31a64188842b06b901b6002848700d90f3e0fa81f9012d0f3643e925681cf0f3c1e6865108460f3c1e680e7012d1a9e2a986a68d5b174c966438d871a40e2355c0ef0d4f31c41884699879a0f1413245218a42135a33fc7910ee919ee0dc81208ccb081c36388ab1099130643f84c08cc749a4297465b87ee016a266c7bd167d04a62518105013d018e031865b0251037626680dd013519860dc809e8cb71e6428d4659a0e241a48129011127212ac24382eb005a3bd232bc01f036e0a1404b4655a0de153c83b4653a0a2153c82a4651813e148404b44bf8aa60a8413d823304ce0fbc0a44409897e102231ec24f046118ee342863a890b1214234463b8afa16d429f4639894230c433f46358c6a052231bc7bd0f0918d619b824b046118ce34286ed0d921e121fec3fd03cd18c6078801f0ac206e4093461389e61c04378461183ee07d408f460f88c62ca2306c57d090611a2116c313045904a64e981288c130814661884e8bcf1c0c28e86b48b7f186c3d1455385422852209cdb30a3504a60318689082616fc2f3906520e210dc837812920a20bf42a945e79b560d722f2c7ed10fe179a28dc2a104e5104e2df80150826146c8348869204a174c49c853108da30e22a9c015173612ac45385e51365146e20985bf086e1a2443481290a36229c451887f24e614c4297856b08d21a8c1188313148e413c2e9901a8a37005463a844507d211b423484670ad6138c06990671262408a094c01f0d0a03bc2f0812905da0cc42a9848709064afc28d811f037215a22a9c46908ce191c2c985ad0aa5104e20985be8c0f0bf42f346038f6611122f2c87f0bc917fe2e984968bfb214443e85e78bca0812069c2fd002a14bc06988cb24b2491c10386bf18e9179611a8be105a916fe2df9031206621a480b85d30a62233c940849709561a2481a45e181de0cfc17645c78f220e2c2bb45bf9b2a0d722d8c6a10e9d04a619e81288b531a7c3a845a38902119a2d0d0370a9e40ca2cdc0fd05d916061d3882e89d7120c2c0846888e71d5c39043e790fe291a1c1c6170c3e127a031c68500c611cc00a838307ce1a54275458b895612422b7c7eb11aa2372275c7990a8a1a14823854f2086007c0788a19024e160c2be81b9164206121f3c54520fa41242a7907301e2286428d856b0b12058c809803514660c4c18f82ed20ad0e0e031847307ce0e0c27586950d0a36642c5856f2009162e82080150d1241142558b9b1142229c94087eb092a00b42718c5f1dd113ae824868909d515be1aa80f70b1208fc27984fd0a7e185c66b44eba0d60054342907909562e6c45088a725020e248098355047e138c2e08490870713ac1c186950ad60054820904308d611a4271846d088a22849408869203213c62e98498870713ac2b5907d209241cc83580150d0a1a2404790791dee12ac5cd823713660bf482b80ef05c20e0c17744eb89d61a5482090430a5e005446592471736112a275d06b20e6005429788cb248e2e6c344907887cf018c275856f0d2a151427886851b32411c2a784f720860f9c2508a190bca162a2b7c4f11b6e41f42b7854f09ee41cc1f385830b1715f40c244eb88e6018c1b184eb0ad61a542b7457585fa2f222b7c4f11b6e13dc1f384a108ca14b6241869b030a190c37644eb86c613ac34a84f11b6e41f427b83dd07ce128483c85e50bda06142b7908089d71a5483984f7094212742e084a309d614b22b7c7a30afa2fc43c88cf68aa716cc28dc01f024913c627884bf093914461d3814a89d7232c9238c74894f09a455a447380c640ac21cc6952071018e3448062881f185c0c243d9914e0f621f6c40f08d50e0e23a83a7094d0d9e92c887524ad02860e7840d18160732047c48708d1018e04786850872005403180a106ce1514342838307da11cc83744bb8b0e14fa1f6c685076611cc170900c876712ac00a803516e90e0e239904286cf15142399064814315142a7904720d241dc00f84ab24da404401a82eb01424092175c5d324a90b4e45d849680c70054175806320ee12ac5cd88a125020b4c838858707d90b4e45192730d0a14c42e085d10ba641fc1c1902480c700541b3806305a60ecc83790530b0e12ec17e85870d0a495c1db82d506fe403c1898267081e0d5225dc01510fa0fae2ec83d997ce11121d9c0151736229c43f88a1250212ac1c484eb0d0a367482890070b0e0d542ba823f01ee0fac27e827d17f10e2601a87ea85a7410c169904480c709ec342806308ea0ecc1ec906f1b5e0e221ecc68509562e6c3c888a1114622ac27488af0d8e1c74134875704ca0dfc3ba87730bae1eb4921902086cf005413d868509760d9c1ec905305fa144480781a708da121c02f82371de5144600a850d806a141e5b783b687b300545cd88a324e6) (q (ReplayFast.packedGroup 6 0x13d427c898d090e078481681c116d9278607780ed04ee278c25b812b13c2153c4db89a703c6018c7be49e589ee253a4f1c27701de278c00a8e1f06ba456a4f1c0ef01da09dc09589e10a9e111c47488a30ad649cc04784690a6211b424185c113b6078c8278d9d1dd6194401687cd1ef927860778e6d06ba475a4edc03115d927664d389b682af055c5dd49d78a02333a13bc68d04ed26ce0c0813b05b1241641a81808d4f0a441f142ab8bfe24e4458846d161109de15584ab0d4e24142a7887304ee00540078af90ad6023c0768f1084ef0aac25586a7120a153c5cd8277199d24164d98015001e24144eac939090e3cba4d9c12b17ba03b44d9803505d6078c81249b397760bac47ec939005a121c79f418f997a0a94280818f01891e0e2ff8939116211b43c146a7886e1adc155848d136519462508651093d0fae0e0930c85571a3415588fd05561adc1f587ad0a9e14a40958171086e1a9c0f1914d206200d426381c1001e1c0479442ab8d1a0aaa4e6c0ed2049270e27c8855161d26f627b835d093a19dc34081f503f222442704785961e1e1413949bb8fd626de46a88a70d7d1c060478c5f0ad6138c29788cd1b724c5c059813f018e1c023d6c4f706ba1cf462f800f1a711a9e35387ac91fb0fac4d088fc936b00c43e349a181da37bc1ae43eb8a9e0054069856b07d61de23b7c5d924ee31d41da853085571dbc4d0415790b60aac416850102ae03124d9c0050f1312fc5e387ac8edf1adc4d98907002a05c409581e31d2a41a425f84c7235d078e2808cbd10b60a9406283f303c5131e18f803503821f9c3ed887d098e0f8a0ddc1bb02450b4600a80310f1207043b787c70fb61f7c0cf82f30a8a4c5c419812302c604fc09e852b05a206024d9c5290256001427b835d0942127423584670cde19f40f685930d364aaa4d6c0ed21ed26ae2b58402934f00c43f549a5a49e27ec16c49a191ea03b4706835c933f12dc4ca4997890615fc234499584de240a4c6c38319ad12162bf848492d303bc4b449858ba6492a4c1c68923a925fe07690f292f31a2c8b0915912ef12ac439497181da03ac84347f381de1fca4b6c0eb217520ae078882a92d303c48e9481981e220624a7c0ef01da44524a6c94d01f603f488a494da3a603e4896494b929603ec07b9082929743e4079909e92930e8c13349458d0a2da24a1d09b01e643d24a0c0fb01e6432249fc0eb01e2432249ec0eb01e242ba495c0eb01da4212494d12301ee4222493c0ed22151d863458760924b03c45dc470182c61c0225fc4bf0f59247e8bb8691242524763468689118d244634488c8913f1a2444f490f8d1a234a486c0eb0d1a4272483c68d22ed2416076868d21f923f6076868d21ed23d6076913091e31a248de48d18d122342413c0f1104d23b607880eb21a52186076886091bf03ac86b489581d6225246dc0ed01d6422a469c0f101d6427a468c0f101d64372464c0f122f9231e07590a0918703c40769134917b03b487d48ad81da206a420c84101f603dc847489f8d1a46122fed2770bf92276344868d22e9226e344921e912b1a24872488d81d64272445c689225d2206344921290e7174c96588718a9e3352435c01500263eca433c80510a1218e078917290c303c4896485f802a215e3f387788f1307043f1808b106a0dfc0be82670b821e22426d17f0d22487a423c6891fdd20960788824908343740799134907f03bc8ca483d8d124792415c0eb01de42f2413c0ed01d64232412c0eb21bd20763458fdc90371a2489e481981de03b488b481581e203b481087452211204625b826f01091fde34691588fe703ac85c47ef81da444a3eec54f04a51f5e82a874523311f4e25b8b148f9b12dc57647c7962a1fac25188d50f8b2ef424f420d8542098c106822e8f7308d440547b78d123f1a3dad0110e8a42ca3d9c3130de51c6617e87188f5b0a842a98263045e0b1414747a981e203bc8e447a3830220dc43e479b81de1a348ae4795818e025a3c9c7e70bf91e2625087858522138c195476f8ede070427187df247a128441982690b8209941bf8180813f13245be81d3051220bc6178a3d0c821ba404f8c770bf11de617e87688d4f03bc25f86a703ee19dc0fa867d0f2d1dbe91e84a706551dae063806a8ed3214443e8a36898f4b1c16c409f800a131c24f861d013d1d8634492008ebb0c7c16c475b81de426225fc4bf05422c2a3acc38b19191ca634590cc84a703bc394421784a60c3410b475781d642623aac54f16290cde19b823282d74c5c09f814506b605aa3a8cab501691d2e07590a88e8b1f8411e474381d642c23a0c0eb217d1cfe3f6887f146d1cf62a781048e7703ac77e42c7800a08dc4dc82c700b11cce0758f0a8e5303ac86040d38a9e034a301c54f0c051c9e07590a28e3701a4033846d046a278a38cc851040d1c060028c9c8df31a2c8f946e7874e0992370c54f065f174c19746d98ba64992163c269018e026a082c4a1093a170425187d281cf0a1416340df81be135a031c06301ce0412367c64117f11b36495846a8c1f176445c890d199105de62f824f045e08c40bb860e81cf273c00286ab13ca039c127806c8d93176493b86bf97661112082c0630d120412357c58908d11a6601a92528cb306bc090410593a60412305c56b011d10c62558b748853) (ReplayFast.packedGroup 6 0x10c2121c4df17fe090c639823104360afc1fb8c7102912986007802f16e9296620e842b0699294e34a9192948b140462f49d9848a0e1a4decbad048a086c60c821892e3060409c82d8923b00b401a8f38922303b478c465f9c520d7210bcbeb05020f3a0c7c65f0956085a0a9c153031d243e84f803120652436343853b143923462558a82915b027c53b48958712466a129d093063e443a066c0330fa5027e04f80cd04a61d6e077897084a703bc066809f10561f743ad8015199e2254066809f10561f743ad801504a6333c27188ac912b13dc4b6482584d2155a3bcc59110b51d6e04f80cd0d1a1d6c07a8756819b00149368779013e03344138a0b0f6b03b484847ad806610c23bcc09f019a1a3439ec0ed2105112e225909c819b1cf43d68a0b013e23443d680150e7a033451787788f5b1cf4066809f0f5a25dc48e41cf8b22073a3d6c09f121d1cf6066809f0e7a00543d682ab11291eb604f88248e7b027c52942f98b0e11a2066c00524da0be439e8a0b0d0a033461687ad013e112a066c00524da1eb4066809f1bba0d723d6c2f90e7a033404f86850f5a30b4505888c8f5b001493690d48ed307dc33b842503ea10ac33e856913b11cf6066809f11290be6066809f11a1033635b890d019a00544c6809f019f0014936844a819b1eb448689c30d6e10dc52289bd000a49b439e809f0e4e42cc3da809f1bc637846f28911161e09cc01584e305221f7c3f389bb25861da42a58547016e02d417c82f5038e072406680cf1105291604f8005104a2914487893d10ae05dc015926d149703c478347ad921a1adc04f84371496296400a890f137a1eb252cca4b121a270c04f873d148a00cc346885711a5292e486809f14960054529c68d0e4d292e04f882509ee1284233846b093a1704236856b094614cc93e8442948b03c4075900c921b027c52281fb1219291604f88ed111a282c46f4a4381d642b2505c0151401054e28082a510b6054c0624921831e402a488c1771e15213601987ea8897370c1ae409f81e2027a0f1c31f1455027e225809f0d1a078c488479b80263ed20f1c09f08961a340f1803501da43e43cd889b0862003c79584ab063e04ac0478c5f0ad6138c0c78809892a40cc45981c114cd1e6e225809f0f3512fe18f8b72879711b42a28444873703bc828421789c62482106c00f005a10c20f1ca0b097e083404f812b042e410c0c7c18f03c5085e04f844b229e1a448da84ab1c961234095800501462f74009800f1f8a249479d8281182e11c413d80ed0382085c404814907360f2c08b91bb0bae1e445c9420d841a112c04f8e290a3512fe04f91b7041a027c225884d0d6e46dc71484be9417112c04f868d113738a41ae9172889703bc078889b006a027c2258015141641444e191d30d1210c48ee4a0b813e112c733868923ba282c1ae89689137027c2259195013e112c733851a90bf1fb443f8606902b08d466e444b91360054286889b102a217c00a8a3902e204ac52181e30895290e00a877914d228e43a2868902ee3bca40ac0151136143440a4a3d81da408242fc89b002a143400a889b0ef228e4078809f14d2217c82189c3145e46aa42fc74502ee3bc240ac09f102a217c44d4a398062215a42fc03110bd28de34490769467292c6644a2f8956183a513c4a319912896134807704c6286614880b08d4f08c411783130d4d226e078809f1136477a507c29104e5226e5078a19063e00d400a809f11362894218920c944b027c01a8015138641c40e087e3104605142b58a1d89ee11aa27fc58d09fe11aa50cca0f002a027c44d8a19241a12ac5ba802d236e05dc7b24a19813e270c838809f002a46dc7538784941f03c4076809f226d282e00a8a0389562f724f6c0310fcd027e344809e93cf11b449c498f81da43c23d1c37f105e3eb2380c61b0bed09de3d182d88327064c223409f8d1a1c040078015013e09dc45e8cbf1e591c06346809f04ee03b4380854f199e26dc27187eb006a00b4456910b02ee3c6a456c5d3154a21c240dc5d311591c060768701013e09dc095881b123e00d407681e31b5e12fc822491f8ba61fac456c8d51176263a380c09f00621fac46a88bb0e02174c4c7470180621fac4db854f01da09dc40d4635830a17ce2c6842989fa11aa04fc68d013d0b462f9849e813f09dc1688015013e22721eec2970c69027e4e18013002a027c0318f78813f003c0098015000209dc04f854f08520f746b3835c885322f479681c10e01027e13b8529115a027c7dc42d184ee0b444f68429123e40c44ebc54f13ad10a616889ed01de10a44f389d6885314a4827842920d226dc17e87ed10fe081416a83b7046a0c4c11890409403153c4db82fd0e7d27b61d880ef0a8a27b24fdc54f137527b61ae89e983ee10940fa842b13b30c4409142d193b20b444f3c2770a9e2202456ce2d06b90b461d880ef0a9e09dc16888ac907b1dbc3bc42d184ee227c168883c8c6b0a7431a473d89ee1cf24f1c035162927861ea878684ef1a3413b498d886e26f24bcc4ab087d1e560cf8794855712ac15547d78b7a413a13bc277131a12ac07780ed12f200543eb497992f243ca3ebc12b17ba278443982eb006a1f5a4f0c1e3203505de0bb808e931b09dc09589e301de03b44f08015001e10ec21e90f322b6387c7928b0f09de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbf40698ccf07b210042b591b308d213e4075846d209642dc22289a7114d2ba62488ad7013e1a1c3838529014a00544e68ae382e22b5604f8acf81d624824e6d1af11be486c3a285d507162b648344491813e1a1c38380a5002a2b3c24889cd0983153c17e80d30ad611a4236844500be130445349cd91ea270c4e680a5002a2b4e0198390892312ac2488bb715a92b3e04f86870e0e02945698491159e2b8c2a782fd0f221dbc48c8bca95c7029400a83b101d61ed44e180a5002a2b1c570c03107212b3e56788f515bf153c1ec4ad395aa153c1ec8ad2892317442484add81da42521ecc0a5002a0bf406985e50ad60f6256dc5d507162b660188905838224143f14ad78ba6124256ac0ed2289124625580a5002a29942718491116222dc923927308862ec42994a6588ce11ac236856b14ca3322569c0ed22212b3e0769106958f153c4e64ac381da4002560c0eb212d2af674c8beb1fd52aee07780eb21851d2e077874a956f004c3f34ab581d64362559c0eb21692aa607680eb2125268607680ef22391cce076902683df03b488740a5934202943998aa903dd2ac60779162955f208c0a24aad81d64292554c1710a52027c067812b12412686052873313412a860768f98931b36645f58f7a8e672634052430f84fe0c3a0aac245046213dc0aa89208e4f401451a8efe841b03ac1a640a5814a07bc393820d15521ccc07580ed1b7e146a49bc0eb126d1cce0f780a50e4e2a844c288b1248e25dc002809f1552090c106893908da27243994aa983de0294393820d125607bc0528727154208344bb80eb21652a864ec8aa0954b03ac6eb851a9543083452147d381da440a106c7d313b212ac550810101da0832551c57308052a8604f84ab000a25dc4c28939116211b492384430026085c7e4420d841a3c4a54fc0ed203d2a6e2ea838b0301198e2b98663163d1f4e4ec809f000a085c0a98fc32082004c01887d30a9e46ba54cc41d084a1e261d6803884871fa4121472783de1e24446873d12ee1c9a3c4c0a50d6e001421b8a990f12263a54cc09f03de2a64052852902e225dc4c288b724e623742b9897f022e454c28d86f30aa610747198039067e0eb254cc0a51c4e146c8a6420d801e2dfa052c20d131a0292549c0eb01de4312533c5c1093d263635b898c92db05c4490c4f706ba11ac343838d0cde19f464840a581d60294490820d11b612ac0808a61126f03b477d4921814a08340f78921095625dc53080eb02023c2a490c0eb1242153c46f4921813e0014490821700662a2c7c748b381de25b2196c50120d90ac6280906a814b03b419681ef041a029415884ab087e153c077911a90630404790432d841a07bc0958035014a0ac434a831f106203b416784ab043e14a435b809f000a10dc08b832d069e451c10b85d109b631ea196c529022e12ac35b809f000a10dc0a982170d0e136c45985d114ce31ec1bf874704ca0cb413f87a4916740a47d5801314f520c6076809f14ee38445f591431f52153c545479d81de03b488f46c58e0e1c2c8ed46c381da3c5a2e3c2f314550ac601a809f000a085c47a854f01da2a2c7d0429581da44ca052c20d03de0a5415884ab057e25dc4c2843f116622c445b9317246a4a6c43d854b0026027c00280ef014a39b45f58fd4814b0c7c16c838b01490ac601a809f0562153c545800501de085c7e78fed0baa171a158c035013e486c74a80ef17d6475c7f4831f0716004c5b9429583de083404f800501de2a4c25582bf12ee261421f88b3116222dc2a58695262e48d494d887b0ece029453b91ea814b00d418f82d905aa0e041c282f30436087411a826904521b0c36286c705621e7449b87fb1062029465b8294952b1a548ec4a93806a027c53b86951d3248645f5854f1fd62a2e00987d28e770a0410e420d841a26840b881ef041a14a439d84f7071a11aa39dc09f041a1a1c38386951c660d72106c1ef041a2234255873d12722984243873a841b07bc10689ad095603b453fcbb721f9299e16c926b10fa15ac45c8a4b983611aa33fc0ed21fd08360f7867f09be174c1068985116e49cc299856b01de023c792467f83de027c18f867f0ba608344bb8985116e1a5443d927305b214cc1c5856b12fe023c799497f94ee462a33fc31f0d2a45e453b917b0baa0e2c16c887909d219fc8bb473d81d61cf232fc0ef12fd137e077915a83df03c404f81ef0cbe137c0028a8a89bf197c26f81ef01e2027c002810114ce003c01683908cbf137c078865e89bf07bc078809f000a137c0f780f1013e00145258a7f151724f44de80eb1bb529fe04f8005041a04045334a4b83de03c404f88d3229e08347958c5f090e093c11786e90d6107be0f780f109ee0d7453f8c5f001e351a0f7c1ef01e22184255880902022984488480981da43e20f7c0f1101207bc47684ab14c2040452541ef813e2a2c009800f03dd2a3e2eb84968203095c089810100d907be0f78edb1a8e2faa0f7c257090e32540f74a8b806a027c2188969063e1a549078a7724222a0e1c58b72901303c44698ba722e600d418f84ab14c23cac62f808f09c614042b58808949703ac52544df89be45ca53fc4f706ba0e4462f802f1a8d29ee0198b7494e311b43e64a6d8d2a46021c8c4f708ce0e4424e4a679a8e26f479d44df9d1a26f48d542bf806a) (q (ReplayFast.packedGroup 6 0x12062f984850bca027c34387070bfa120427184f315ea37fc4d68185051a109a240c5f3090a001423384810512109c1e78184887f153c87e81011e3904a600286c31e223b3c21f828d0252072a0abc0ed013e0554095892101da027c34387070dfa00c40ab9029153e2b1c1d94157813e1a1c38380ed0dfa00d44eb80ed02ad1bf639e87eb0dfa45121d9c3b3199d1cf635f87eb11ea1bf62a789b68d9b12b421f46bf8ba213163f584c48bfb20c488045e5814a22f407681011e35131620188bb128d13062528882876b00b42018ba30ad61b3214ac54f0d7d05560aa8015001e0a5446980eb02023c1a14ac0eb05290b1e14686fd03950a56163815502e2027c4908295001e005400983b5020232fc44643b5813e3c147858efd1d9a21cc37f828d09461b7a163c155002a003c49b81010e790a560078015014a20ac463415581d60a540aa80a5013e437453b90e321be0bf416381710716495c43e887510f24964274820704d20d5c49090d286af175c307877509461e3c37142c7904e0a56075829502e2027c0aa83b50982248420290d7127211b42438f0b005e298400184a3095a0d5c92c82c71f2913061da8295013e1a1c383815521da153c66784c121b613bc27a84c489830bf43b68870876b0a5404f86870e0e05541da84052166378c28d44058a9e10121dad0b721da153c17e85e511aa229c438853118ea0ed486d4295813e1a1c383815501d617f456e84c111b60a542e8854f05fa14c43b6c73f11a917f62fe80ed052a24ac84a854f05fa1dbc2f2887d1232235416b8bcb0eda14c22fec0ed11b60a5449590950ba2153c17e85fd0a6105560758155213e027c05290dd1bb61c9e0028283154d05560aa809f115a1c9c0b8892111bd13164e180a521d237ac8769015132e153c426818511aa13143e248df91da175446f854f189a333c46788d509c64a0442685010932402a46fc09f11be428c6f181011e1600bc17584ad17d63e52476d0a721b643b4080854f1e1e00bc197444b93ce112a393c8ad02aa1c9c260c9c315a61302393c72715b920ae0808f088e4f1cf446d8295020217442a789370a6200bc1d7415581d60552301c5d50c0505560aa88ad212e42bc85b8101125642cc2a78c4d199e233c46a84e3250218ac52184f90e4d112e2a78c3910e1055645680eb105603ac0aa88ec880f107433b8425075a101a14ec18504e6131414b829d093e052430d82870dc505562468171013e055422548ed859e05c408b8a990a3520fe141821c9057027c41580ed1b7d20ae00289bd0e791d262e991b28d8b11b462946a78eea12b4166817e876717442718ae487371a5490c43918d2a46ba173c38b05cb2c7c0188b6e831f229c45d818e84a70c8c12941ef863e0c8c8dc41ed8de61a1c1728748814b03c40f6809f03de05c41738391105620fc09580a5124225a2052c3b301490e461c8809f03de29644a7439181de027c343894f03da0b9c0f78ad7073600d4052801502a60e444d381c10fb6235498b8a8523b21b14208cc4d0a9e475a1cdc0ef23250b9e0f781ed014a1d14173882b073623b4208896885cf027c0f7817103da2b5c4a7812b12420b9a208c015006207043ef87db00061a9c4199259046a493c134826304ca0a441bf84108f2b41647398a0f06550b9e3a2809f0d0e029400a8005072200c40e087df0fb6000c35392c324b208d4927826904de098c132829106fe0b9c058808b0f2a3f3a4a7c1ed03de2b5c57188b2898f0bcc920439181de413a0f7c1ed098e1f4c0f6875b006a029400a839103dd2436076911a83df07b43ad894f11da054c0f747d381de1f4a263c1ed0eb6029400a874503de00c44768391129d07be07780ed203507b6078890d03da07bc0b8809f0d0e04ac16780a5002a24840a98749134a419426391aa934b029400a82bf11da410a3a4c6f305420f043a48747045e1bbc3548468921b03c40f681ef014a0054486886113862b8451e490d83da07bc4768153147923b625580a5002a2f723dac345029114ee07880ed22710f6627c846a83db07bc1ec893d03da1a5439941ed83de14ec476809f0d0e1c2453b81ec87b307bc29d88ed013e0f62399c0f101d643821ecc90d07b114ee04f868703de029400a843111a228bc29d885110fa1ccc1ec893c8e67089c11189a487b303ac6ed851a83df07bc34a80a507b21ccc0f7857315ae034c09587250a520b3c04f8a590f692a9601881c1155e1f8a52cc12b12d91ed61e091ae8e6707bc34a83d915ae05c4286852915a914365528a4287b307bc34a83d8898303ac56141ed800a0d7427b866f094207b424e43d983de1c9416780a507b204ac2b980d307822eea1ecc92b15be0a521e0c51b14b21bca14ac0eb0f6907be0f781710a52027c56780a5002a0f040f78ad7052a2ad42869218852b07bc56b83c1052a07bc04f83d888230cac208818087b314a40b88ace852b46c474c851a83df0f0455480a5002a07bc01a83d907220a521ecc1ef0782029400a84ab14f6054c39941ef878207bc1ec8294892303b48a143d9814a005455489c315c21cca0f7c1ef1552029400a84ab0e8a2f7439943c1814a005404f86870e0e124456b83d90982029400a8aeb13862b4c1e04aeb91be2ba690d8a83806a0c7c54143d989222b5c04f86870e0e029400a8ae90a9e) (ReplayFast.packedGroup 6 0x29dc8f487e324e6141c626854f23c914ee01f80a51cd2146a05cc22f017201aa286c8151195141e0769118884f03ac6e743e3814a03bc3a0420d8dfe1ac20f7c7350eed074e251860e819f0a2441781d309921dfc371403f813e00fc067850707c605c4106801503de109c34a8153159e41cc9078a7b087e12b41bf882f1fe5141e0f780a5007e033c248c69524410f8e24881ee841b07bc04f80a5007e033c34a850683df143400a820d084e192c05280cf236a00fc0f781710256027c0a98921208646ac01881c116ea1f6c1f184ad052230bc7e2450d884e04ac1068171019e00fc16780a5013e0f0449091b509da453a283d1811d5a1c9c910420d807e033c167820d12491246067803f0d2a14ea213c0cf007e1ccc32586951279055e1b5834a819f143434a84270a1a00fc0ab867f019e00d400a891f007e055c286867f019e141c5059218884f00fc33f8a0b0921033e554821f019e2ad42e98427127119fe28686950a1a00fc0ab86a7006a04ac04f867f02e21bf449091788dfb24e448f84870d87003c79846a78d2a2ab2286c50d0c96055c01f86a7002a1b0c19185730bfa054c5dd8aa5208d1b0e50591c28d4f02944c7915522a20c8c2b991530a9e14bc46a887f163e1e8c0098aa5199e23a481584f9095a4532286c64b02ae054c3538ac1002a033c28680eb125624e448f802b090e3bfa353c0eb200919562b983230fc6100c411887b028a05e458f464b807e0b3c10645fd802a153c25f8a888a0f04ac04f80ed1241033e27b80cf094212742e084a314c913fe00a854f10be26da27ac6951ff113be01589ba82af055c04f80ed159d13b604f8687086e0014393828301da13ba209c1c107c5083607583c082af083401f815708261a5404f8e990e4d104e05283dd8d2a48520abc20d07ba00fc167809f086e00140ab8727050603b427a41578d2a03b40808156841b0834209809f1c8e029439391ac88270f74106803f059e029404f8437000a104c0b884ed0e4e0a0c27ac68709df19dc340866f079e099426c829d0efa1b8a276c5d3237e0c8c2b988dd24d6233c1bf9281182e17fc242c4ad1f8d104e04f89270e4e03b46fa43dd807e0834052841307ba2ad2209c0a50826174c49c842707bb1a543a186ff07b9109e5598427005e003c2624427890e03ac786441395521a544954157814a3db40ab913e87bb027c21b80050e4e0a0c1ee4157801e055a1eec6770d020f3c4f7420d807e0b3c04f8005137a091420e842b041a08c21abc4a316e9078e01a81e2865b08d410bc16300d905561448426807f0554095809f007e25b410b429d8e4e104c33b85f88487121458784f509de0a720a3c0ed1c0504a60078922807f04a404f8005042e00fc0098015001e051c53b82431f6a38a479580dd8512121421380dd0c69090e0b88117059e104a0f6c1c10301051e01f800f002a04a405288c902023d8a01fc2170252055404f81ed14ee051c121803f06fe0e2c8c191bb04ca0c7c13488fb244d00fe04f8a7702aa10fc8a791bb235646dc17e92570e7e21f443a893524b200fc1ab4243813e29dc10b824302e2045c1bf80390a35090e094821703da051c0aa8745065a090c8b99065241a00c422842438e8a027c53b812902aa13b41ee80310fce21f412143dd8e8a027c53b90751b5641c4139925710be0f7443e8935050e0d5a276c12b2306243c81985d712090cb60948155065a1f9c254c87d06071ecc16c4243a4ae489c75485d7014a1f9c3ef8b75126620cc3534147813e29dc0b8811702aa051c121843f06fe00e439342439c961c9a0a3c171013e29dc08b8155000a090c196830306fe00e40a3432d806200b43a28ef08607027c00287e710fa0b5c179883e85f712b45ba41ed82aa04ac10b8129014a027c53b9223071610fc0f691b4828f00144fa830f028d085e0948217002a003c40481011221085e094809f014a230c0aa80ed1c0644dc39388091c06054c28d9021124a00c4283412982aa04ac0948171013e248410b429d84e60a7421083dc842f04a410b809f0d0e1c1c0aa82cf02e2001408b82fb090a0c0c0098015065a153c65f86fd082645ec4358e270baa0a2498680dd084e07040c284ff2061104e393841d000a1c9c1878788865b005404f8cbf0c950c0e04f86870e0e0cb404f86870e0e195448f80350062054c209904685f7027c34387070d86004c00a800f0bfa1cf417d837f071620bc77142fb8ba621c446792810932235443f883310e61294254854f05ae4c340bf82fb03820714181883b118a13b239eced91e5235145f546c3813e1a1c38386c3065b153c66789b7134e112c19646fd86fe0e2c4178fec865b140404f832d1b4a101439390308d8719540ab891f1a9e00d428d8f3e8cab2ba44e6464b9d2a1c9c8bb45fd9e5e353c39344bf90fe26da10bc4bf0026005404f86870e0e055405281530bfa0e2c32a854f261e05c4002864b0382085c7c24655a30a3ad45f58ff68bfb3aec8c48beb1ff512fe04f86870e0e027c0aa812b014a054c0f684bf0bcb00d40189044897f055405287df0fd620cc4db854f0caa48b40e08a9a8903153c1d9443f806a12fa1dac02d17461f8c201883310f626ca0a3c147110a1ed20abc5d3076904a60ab800f002a004c04f8155025603b449085e5087e04a424081011541))) (q (ReplayFast.packedGroup 6 0xaac7b541c5838a024411e800f002a004c0678a770d1a1a240f589771f6e074479641eb8d1a27520e2c091047a0714225813b0fd622ec4c2889f14ed07162e981c50a9e21c417e832f119e232c46a9279253e20cc92c9247114a21fc1c28205040e31d439082d506ca0acc256813911ae05f20e2c13b123d06063448a76827700d447e4091847a033c04892c1017204ec49c881b090e1fac4d3802d1e663be412282148173005409d84ff019e273c7ff84ad01723dcc016856f17622bb209dc5d30716206c41c887f12e21faa048c23d055a07ac09d823d03d6003c00982ad0ba61c944bb8871119e2354940887f030207148ab8fcb238202447a141c5863e0b641bf800f002612642718c5f1dc620bc7b7418190e2235443f838b0eba071209dc013019e04ec4e78ffe8277004c2e9838b027610f42ff88b7106a21ec9398181075e0b6209dc13b08021ab407f82f309560c7c1f141eb855a112c0b8812b019e07ac14e8545238a463401a81e30d1a00942b782f3061e0494093856b043608741bb808f05020bd65a1867103790ab617a82ac86b3023c243856b0d66143446e42f5802a112a156c01503d6152c2a3829d1d8a3b0c8e28035063e10fc0f1856f0fce0e141c082f50ad615c4428885d011e3dcc11b89b904520ab426082ea853b174c1c5843f076a32fc79f41eb8ba614c419788cf11aa00d4419887f0a0e47120e2c5d30716153c43888730aee04ec200930d119610ec3e4871701fe07ac0e2812f0b561a5c62c423d853a0d6411e83eb14ee1a340bb89071e52153c007802d13750fae11e8a770d1a241c2a7889d229a00d45458fb307b3033c4e743b1964218d211ec0cf076213fc53b888102ee3a547ae823d20d2273c4cf8fe8876329dc00a8a01235e00d44408015019e273c7f48ab704de12dc3ef88511372493c57688031eba08d42368083071b00643b5437b8a9e0bf4390852f08360b52153c215053e0a9c4c9435994ee13dc955869b08cd0c0e00a883c853b1c94181838d0d1a1a2414e8e9d1d4245ec90d9217002a0bf42a7837b10a221f41038205076e0b54136826b06b21a5c18e865c871b0c0c14e921b0a9e0dec43e838d23660a843798bad0626291c8bd438d863e0b641db82d506fe45ec17980250226087465e825705020a0c8368f611fda485c00780cc86f749dc297856b011e04a47b0429d89ee317c27b852902e20f641bd854f20fe3dcc007849d071a128c14e846486f713dc0b88529094212741c685c109461194298846d13e6232a181c12b019e17541c583eb0d1a0ec4202817706060dec4cb8b210be615142a78b431d2a183c0c2801f0cf50ec634684f70762119c23586a30ad614ea1f5c5a10716175406783eb0606153c4e7860e86070e2c62688d510fe0c0a1f5c38b07d6153c8d7831f01fe0b642b5887d011e04a47ae43eb8716175462683eb11aa21fc16c831f235e4104280885b18be119c2b58f3908da003c4bd4405871610142a791af09f245da202c38b189a101446a850110b621fc233856b05b211b426f831f229916862948a588763317c294817107b20e2c2ea84050b4207043ac81810ad620cc1d888790eb916f60078f2e880b0e2c62683eb11aa21fc16c831f2056101482344f9802a10fa1ecc4f9071a0f622d0c54f0a52168400a85bc87d70e2c2ea83ea8c1f3fa400983b51eba02e662f8487049e006405c45bd871617541da8ef48763153c04783b11e7d04ee2ea838b189a235443f82d902764c3229dcbe101fd141e1c5897089db0bcc91e424d8fc20a7c032821504c60e8c12688e289bf005462344119e6216f481c4345805a1952153c345054e08ca1f1cfc922a6072c8de43c1802a1faa1d9c0130fd50ec600783b4875f04ec630429d88da276a121c3230ae62a920f7c1ef05b1041e37f86da8123095c04840cf8a52033a06ec69521e1036e2568a7a819f03bc06e803f0486004c00a800f053a041c7d78ab11e4a197c3ab8289105e11c42b9817106fe033c8b283ad191a195c0e080db2059033e417837f0eae197c04f80cf22c2137c2a785d3261a07040a9902c8487090c0b883b10256027c49083b1075e037401f91d923ae15cc2a7852f11aa269c0a9904e87630ebc01f842706ba22ca1d7c24301ba00fc1d7812b02a60f041d8857311ba23544d387eb006a40f21d8c89510350ebe55d84270d2a146c3a5424381ba00fc4d0875b02560f0434a87d281bb027c9538243001e0054009803f000a0a740838e1f1e4a03747d74107813e1c9c27681071add0a7600a8013014a027c7e9915f1cd22faa121c50702e2027c1f186870e1629dc01f84370766090c1d8860f053a1da41ae809f0d0e1c2c53b83af08210ec63ee83b11165090e0b8809f0d0e1c2c53b803f086e090c29d829d0ed20ebc13982910e8a00fc2088b0f09c61e5419586531899104620891da853b1c9c337829c84871d14075809f1526109c3ee88b3200e090c6268ad11e010ece283809f0d0e1c2c53b803f0c960ecc40d844b0fd600d48cc464b807e027c343870b0a0e29dc3a283b31036112c4d3905487672a4c3ee83b28c1f00d40189193138640f2143c2870732099229dc745006200b48278d9d04863baa283c03f013e1a1c3858a770f3a24342a78ccf076627921f1c09f254e00fc052853b232e0f8c01a80a5013e) (q (ReplayFast.packedGroup 6 0x4ac213804b015e37e42db8634815f02bc337867702e216dc2fb40af8096398c0fc81f303ee1ac46fc828b1c761f3c0ad8d9d0ad616dc73385d311ba233c94082a1015e138c278428b843e0a2a2cdcc7d1ad5122e00e848b0b351b4600c859a8d73005410246b386221842025c5b7009513560fc81f509aa2b9c4d4807718051ac60f981f5032d1a9e0fa81f70ac61cda34bc00d046e490233fd257001a2dba33dc1f503ee0bcc6129278880f29dc20346739bf6174c73b404b80960b3c0fa81f701d6197c01381210c22151417981f303ee05640ad83130ad62822331c47b260d198623d88928097012c73d803f059e197e33e86770ad207d40fb8121004a1da2025c65f00960b3c33e842b084a009c07586110eca0c44349847b10b1101e33784068cbf197c4228eac8cbf0b3c145803f1cf6197623d81a68cb7001433781f303ea19dc01c81950bed195e0f981f70ca9012e0f981f701d616440ad40479b4a35144818d76808b07e40fb8047130e01144fb404783f207dc025804712ad19561a081588ca701a4699464b81da065a321c70d25e118e634a8db68c6f07e40fa8990815f07e40f980af0d7118d633781f303ea19dc0cb8195075617d2307c42b085e2e92082c10501de033c2fe80f11ccd17f6078803e8a97033c002854b01e238a2082ca05020916ae01980311b9105060178140820b09a421b86810cee2f542fe85ab0b82126c4e58425085e0a3c36b86d1020a34e4251896b08ce11b4664846b114631142b592730a66351a082c4a3001e18d44ad81050c1e214492782350d6225ac2368aed005631146d5463588561094217841d1ad2240c314c8551b29041600781f503ee04142a2860f10a22b24103460f801e20142ec87e7199200ac01e80831ab517f621b85e18d0219dc63684d68b57272c2d545db8e0e18da2ddc3a71aad16ae21b86810cee2f54212842f051e1b5c0f981f5032e00e421b8425083a16ac1d686870cfa07d433b81f705be1c443cb45ab80720e9c343870d0ed1168601580331a75166e0fc81f700d115c633e81f50cee07dc2b481208acb17041bf80388a9707e40fb871a8a0749dc45c85028a8f14ec4f889c5030914ee2b28567030914ae25681928a1b16ec5924507867e044227fc29b045e0b2c37843f98dde13f43e141e18e161782044c68d011105761fc815d03c113e61cb866c89bf225c45a85da898318a43d5440980661f9a08fc16d023d0db616d80fd0706046c0cd415186da05421a1c3cf030a1024330433586d21b9c32d92ae85530cd418382ec837b0aa41a14125823e049431181bc897f054c00341518b660542239c6170c860612225cb310a6107ae15181ea887710ec21ec43d0ba617548fb443da3fe175c8f7443ba256448c2e891208837106c88090f90ba243da20dce250bae17548b9441185060a045ea8baf09b50fd601483f4880b46b48cf84b71f850fae1f591bb2212175c8d543eb87d617542e8910687d71d2488843838e2203f42a0430f87060c3a1f1c6910db90ed60b28cd902950ec62b983afa50605121c8c5930b5e119a1c2c7110b350d961ce83a70f850d6627e89fe868b1a2437f86df0db60f5431087a6866f1a2c53b430f8b5a18e2181c6170b5a18fc0c241918322117a17bc4ad092d064623081910a810b762a784de859b117c22e85ad0ce50ace2ea8ad8855b4b0c40b425784ae318a155c0cf250d0a9e0d783e8853f265c1d84299928224a2127c0f105b909363e482cc848b0094187423d8d221c9a098c6890261034600e80d083e3005c51d40d583e2035210ac1af0329062e1b983108173050c05c82d480cb20b410a806503160fbc50d41eb853205220e2c7010f0d06ae2368a2683170a7c3f08337054d05f61bf81ab247902e617981630249023606792c10119024634689bc811b02343a280910ae60c8c5528177068a033c77a84ff250e3b9a048c0cf012202343a280b902fa062c4d388bb136e153c90c89cf0ba615bc7fe856b095a292a0c5d06b0dc241f20bec0b9011a02440be89b50a9e3afc3c2417d938641f42a787c6817302340488031005a05f44e18215048a093c1268f3101723d7a0bed07d1dee13fc0c58410828348fc4dc413b894e26e2046c08d0012033c003408d8276153c167809102560d3c294817d0ae60c8c2fe86630a5e23a4552837f119a232c46a9317248e21fc11e844505aa142417b81c50caa11b40b8812b005a11a4233808d0c8e05042c981790ce216b42fb8c84838b270c132902b05061a344c684b7208905f62a780cf02fa07140f58035005a45540878f4083d70cbc8bc868d157a0ecc4db41c5936a270c82480350f8d05f62a782fd060605f48d8897710e20cbc8df88cb005a1a244528f4108e60d620bec54f097e0eda09dc091019e4b040e2817d027619548e1921923161fac34681e311760bcc4c2922b004a20fa0bec9c303d605f211ec0350ca905f606791c3231641f401a831f038226d455287e303c61514295883505e605f40cf8c3a838b00540e2823d0ae604ec2b78390827700d409d91ae847b00548e19219006a247a0e2c015138607140f5c57306462a9434a9046838b005406791c3006a1f9c21f885106fe28141328c811ee1024606792c1038a024411e81eb053b00b448f41eb8e0e4bc40bb81eb12ee13fc5fd8f2c83d7) (ReplayFast.packedGroup 6 0x474086805909c6013c179803b03ae05646ed87eb0fce235443e85310b8200e41bf82d71b9e1fe42508dbf065e375a08ec03b03f207dc08e415981e21a9a086c10d009e0bcc01d842b03f210940fb854502b2376c2a78dd303ae009c3958dcf062223cc251817900061f9c400887d143e020a0acc54500b2138c02782f3085607d421281f701e20484004802500320c443fc871102b20e0a0bac4ad093a375a0acc03b1a6600ac6e180710cde19dc91e82690dce17ec4b5849c823b004c00581751ba504260ca819706fe170433d4059823a01640278109250d0476027805908561094188804f023a4a9202cc10d009e0bcc01d842b084a01646e1831100221cac00c8d33005605643ef92c30ea1056601d8dc3002209a491e4059814601c4027803b03ea07dc02c82690412084c09080f10576376c69980cf1206374c25188f280b3043401d81f903ea07dc3ea80251b9e0484078803f1ba6075c06888930d2634cc2368219001608d402c410d809e00ec21581f9084a07dc0648d3300320564395810d062105660278109007603245028d32822b004491e405783e607d40d4404f82b2013c012804d8cfa07d433b81f7009a048a027c1590896113401d8dd3009e357c25b8ddd094619f40fa84250cee07dc091856900ae19d43d386890dc5015e01d8159089611342518dd3009e357c33e867703ee07d46e181230ad2329c6df84b3096a109c6c787991a3607e40f48269093e127427185350a6e184400c8d330192015c0e481a112ca25444b782ff0b3a284408a41a18056004c0f4923d05fe068202bc0c90056004c0fc81f303ee02cc4a9880724b2491c47b8057088906860d0802b0026071c0e483b30006229c92c844511ee11bc11c8882809f0564027444d894600ec6e981f903ea375c25684ab1abe3774144809c889700ec2138d8f0f3205646e9867d03ea19dc0fb8123009e15a46af80f1002618442238019114e28d469944278f320564213803b1ba607e40f980bf09c6112c25684fb1bad112e009803b088e22849408855092a375a213c03b02b2013c6af42f98132080608283ce83af00ec0fc81f7005605d20d4c5ef032d056601d81f503ee009c0918c490a8a158c6df8ddb02b207ec349821d04d205cc6af81a9040214c42e085d31bae127c3d081d71b1d080601d88d50fd60804171c7a11b1d080601d8a3503fb20842d541d7807607e40fb84a30892240c32941a9807607dc0ac81731abe07e40bcc00b02eb0344699417383f207d444841598076009c30880ef1b9e07dc0fa81230ac6376c6248dbf0a8a370c17e815902e60804102826900220f3c6af417383e607d4428884f24ee21ec298844b05ae05e45484159807610ac0fc841d03ee08d403387ff1b921a2c11884070699013e33e81f50cee07dc091801f009b15a40788610808301040268a1c808711a401d842b083a010c345868d009a013c1a685870ed1013e0268043009e0be4345868d0ed1013e02680430d1a00ec027820f13d102be01d8dfb1b3e2b646e9404f8cfa10ac3b280430d1a1a2433b894508ce10ac21786eb0dca098c35a88bf2589013633b842500861a14030803b0cfa19bc1d3804100721e1c2f681a8808700ec33e866f0085012e18f82fd0c11012601d867d0cde1a2c52e804394ee4a242c940418d0219dc3878a5f256e4bc426b868d03f207d4212842f0dce207c147403d8e1e0e9c178403b809603d40f981f70caa00f401d846d00821b446a940418d2a00f401d846d0096075c3688d3a807b00ec0fc81f7006e01240208043007a05644aa40498092012c0eb87f902ea37d402685b702e5013602581d7009205d407a84271c3601347208027098e1842026c04902ea012c0eb85b71c9603d40f981f702b6273c2b58d6b0766100c46a80ae809300dc01d804b03ae10ac0fc842f03ee0134024804f03fa25520bac17500961fe401d846d034e17120bac037007611b402580f503e607dc2db81a702b615ac0b9815905c61134029817513a10b8e0fc81f503ee258c02989be82b307cc0fb804b01ea05642db81d70ff219bc2158677085e096c34692b70bf200e41718686889b16dc0b981f303ee012c07a815b0ad600ec23681a7006e075c21581f9085e05d44b981fd8faa096a0bac1750d2a100c75641738076012c3fc866f03f207cc0fa867703ee015402b895112a605d40b9895f0fa2256201dc04b01ea273c02580f503ae195c2cd804b01ea195c0fe803b00561f540eb800b0192113472a8e33046e016663c8058889b07f401d800b03e607dc02580f502b615ac2db802b03ae1a5472587e3080649cc057c5c1089a02ba0fec1f903e607f402580f503ae366432b8638889b0e9c01c403b8076007c226403b8dc2012c07a81f303ee16dc0ad856b089a00ec37e8a050096075c3fc8d371a8e168420185c10baa16ec01c403b83e607dc02580f502b2056c2db81f90d0219dc4ad80bd08c600ec42a865b05c6097426a868708ae136237ec04b01ea281469746e18012113602580f5000d109e3ea804a815f012c0eb87f91bea392c6308e58809702bc27b804b0256109c02586e11cbe02bc24e8007089a119a370c04b0b6e399c05784a10b82281c69f88551b3a00ac0f981f7001e1b844d5815a8dc3012c07b86df819e399a145c1f903ea005c04c40af8096)))) (q (q (ReplayFast.packedGroup 6 0x49643d0808b01aa356c6cc809d112209a414580c281ab00e400192590fd6229c45d866f0cee05c42fb870d03f207d406a810d0c6e02741448269051604745f187f0823b352c71689b91c9d043606a80390cde19dc0b885f70e1a10942178d6b021a0a441098260821b1c3402786950656361c271858725561ef423286a50e9903560fc81f5112235ac34a8bfb1b0d02f65f18d7e81170dfc484407d8f42013c01880351b3200b469787e9084a006402686ab1409016602c807d017a022c06a810d02ea047209ac02d006234ba08ec04f03f207cc6c58d770bae04b456c8d5b0f9e35ac01a87eb1176298c315410d811602f402c810d023a04b600a8138823b043404580d5009e127c2e0807d15b230dc6ad410d80b202f406a8171009e127c2e0828f0e2203f403e81f903ea0274448811d021a002456c8629025a00b442a8d2e825b0024134923d00060bcc92c82ef0406097411a87531a5e26e41178d9881ab0f8404580bd00b2013c0fc81f50ff235846ff809d05120474086814f00122dfc69b408b80b201f405e83e105a61e8433786770bf6004c02780d5095a37fc6d28031038204d404580fd0e22150c03f856b154a1f541898e2705da0bcc08a40d58cde19dc2fd8013009e10ac212842f083a03540968dff1c2e364c5e785d1034104b60fb81351b4a36ec09685d714dd04d602781351d1a0b8c7584135809e2b6415985d31d3d04b60278da51b5623ac09a82ea81ab19bc33b85fb0026013c0fc81f303ee03f43888543070615ac2a2812d1a3e3a7c6ff8da503822b644d38aa513be25f42e785c9114e0d6c22085a701a904b633786770bf60e0c2a28013009e07cc0fb82ad0576364c2eb8b7b14de04b492a42bb80260aea171c5d715b10ab6009804f055a36ea169c7f900b10aee02782ad80622c52147c66f0cee17e424f4213a5e20a3a061cd95137234ba05ec07d00b21fe405e8d73026e030c24f85c10ff204dc10940c39bf6013c744866f03f207cc33b8e770bf6175c01c80af0f9e390401a87eb0fbe22ec4198499092e05fc271807f0186097438a40bd80b21fe46fd8e8900fa19bc0fc81f303ea19dc04e809900120ab473b85fb0bae00e4057825d01790ab60fc81f50132002424f85c10427215405742018ba22a8a0e4c1f903e607d45958a8d00f225d209bc011026d04e63ea8d66826f1f54711407d86fe01643378677007207cc0fa807d01fa06541f085fa826700c40e08bda80fb00e433781f303ea19dc2fc80f9032901660f981f5039201f402c837f032a03ec094c03f0351016603e81c9009e0164099813700ae398c0948e47087e0024009811d1aed04a60278a051a8a04a425441378cbe04ce07681c88153033c5e84059839201f410080590012003c08e86bd1a5501660e48201091a01f402781f903e602a4255805902f235bc21f82d91ad621f43e787e70062356a02cc1c9042601f402781f903ea0c4c02c809d05120aec734831f1c9d0166027842b03f207cc2128677085e10746b78d7f063e35ac3e78d5b0f4e360c01880590fce0f346b440a9891a084c02781f903e604cc3e78139055a0c4c19182bb1b0e356c246804f03e602a409b812f16f203b42c38634857707e40fa809d02e6043412e860e855b07e40f981330f9e013c16981f903e604cc3e781f51ab6027413482ac815307dc0fc895d03e6277c05482a1144108060e4848d042601f40fc81f303ea07dc00984ad0266080418982bb138e277c4ae80771426097415680a914410aee0fc81f3002612b409987cf009e0b8c09682ba85c707e40f98013095a04cc3e7804f03ea25f454b8077055a0b4e01882bb96e604e2156c1f903e61f3c02781f51b3a0b6443e88b90252125c69785c10fd2152c0cb420183f207cc0e4807d002612b4099848d0426013c0fa8201057604bc4be8a9700ee0ab459542bb83f207d40fb89c712ba01dc50982ad84ba08ca09cc04f0272367411cc9a7117504ce01d842b083a0d24099804f1c761a6409c4201809e07cc0fb8b49147e04b43ef9281040204e6739849703e607d42e085d1032e03ec7334133809e07cc0fb843f1cb2080411c849711761fac099813913bd08e60f981f50b8217440cb80fb1c95080602781f303ee0b645a48a3f10fa04b43f3407d8392013c01d842b03f207d420e8e5f07c208041a48e41063e084c1bf843f001202646b98075133601cc565407583f207d403e807512cd084e33781f303ea19dc01c857b0329080615083e11cee07e40f987cf1b3e3a240e48e5f007619bc2158677083a08cc189834d040217d473d80390ba20dfc2818c348403013c01880fb0b0e1ac4003846b0b8200240fec4e324c907a615687de83af21546cf41c9883a10941d6866f0cee00e42fd849d083a10941d6866f0cee00e427b85fa838f02246a041a98dbe397a0d0c9a705a505e60fc81f5103d015e07d805682eb007c08ec1f903ea0be2086c01704020a2a027c03b009e378a02cc1f903ea1a0433b889109b2296a027c03b085607e40fa8425009e01646af801f112202641e78311094604143fc872b1ba636fc2a281590986376c3568dd680b300ec171811d021a0164271804f05e600ec0bc8dd3034205d401d802b03f9068601d81f903ee06840158d330032019c034823508da017a0d0c03b02eb2c54251817482f3) (q (ReplayFast.packedGroup 6 0x5d400b4043826a013a00bc0410d0219dc02380430012005c03a84d8802f105400b4047809e07e40f98035006239043e78d9e8087005c2e0804309c6011c25080410cfa19bc0fc81f303ea1a0433b84d90bc209c40028096808f010c27180170b8200e41bf80410cde1a0433b8dfb0fce21f40238e7709ae19cc2eb8e7b1d121c3461686871d06388c369863324ae176c1b28e5e808f010c2718095002d010e00b85c103e607d4021864b00f237ec020804f0d0219dc195829117aa098a021c6770d02010402184d9002e170402881df008d014600b804d8b82022a023cd9f1c46010c3ef92c3000649646b9804f1bf601540e080b300ee03246a08019040e0bcc0264043808639dc00b85c103e607d442a80470c9637ea023c7db262e1f7c961800324b2010402781f903ea07dc6cf832b03820a44059807d04d2024c4488e23040608d402380671a81011e11a804f13720144720822d0279010e02084a31451005e02780471ae6010c6cf804100b217841e780171a8200b44ad84e31cee014c251807e80b3075c021c0471ae607e40fa88911c46011c6b9805900e20f3c13480431cf6015c6fd804f0062028c02980af247a0dfc1798039029617b472f838b1d1101c6023801f1ae50166027803100a6010425192551ced014e02180531cf5011e0218e7b008e014e00492b8808f010c73d86770d02010403884d9009e015c6fd88551b3e070401884a30fb601546dc8a25120603c45028d4080870104340867700a601c426c88550132010c00480588087010c0238d9e813303b4021c0410cee1a0402980710132010c27086d70a5219bc2fc809d256e1da204ec0410d0219dc5ea40998086014c0208677013200442088e22813300e41bf808b015d010e33b86810082014c03884d910aa010c02980990022002c0e38e228133367c04c804780a619dc340804100e21364023808b83e607d432540438cee1a04020805300e2136402781f303ea0024002809d032e126c04580431b3d0276004808b01332774057408b8cee1a04020805300e2215426c407fa4a6124a03ec01f079d014e0298d730082007c03ac5e1079d0166294857080a735cc02c8d41002e001c6b980591a82005c0298041099207e40f981f5084a19dc0fb806900ce1aa403a8981153a2e3c28982bd01b2204c47c84b9118101d642a8d9f009e07040768dfa80b32154029867d0cde07cc340805901da09c202ccd9f00720dfc02781f903e637ec05781c103062602029c05300120f3c02089cb0a5207e40fa889101de1da2029c0410936014c4ad8d9e80a70104023c49b009e010e018929308050106020804302f235ca021c05314ce013c020805900a60b446fd807d1b3e070401d842b03e610740218e5f008e00440058e231a821fa47208349063e01d45a44047808201f46cf805900a60b446fd804f093a138c0234043809e010403e8d9f0062016402982d1008609a409b80af06fe03bc3ea866d09da388a03ecc3700a501e63d08d9e80a70164029804100861e846cf826902f235cc02781f31bf6070403c89031a8201f45bd867300f639ea03ec04100861e846cf807902f235cc13489031a8219bc33b85f700f703c45024079809e010402c80430f42367c6fd81c1006239dc0bc8d730cde07e40f98677096239fc1418e2300221f6c6dc805500f202c4059829109c6123c4c085f70de21c34365868680ab013c01887e3106a0152021c04102f235cc03d804100b2013c3d085571b3e07046fd404180b2013c01d842b03e610740208009002a004c007804300de04b46bb8d671a5635bc3f48d6b06920c7c04482830f4235fc6ad84ab169207040298d6080df07e40fa80988087016433a8041002600242158425085e10740bc80a90ae1010602c804305a2013c24f849d0f4217042f684e300de36ac6c9808d00823672037c04f008e1074212842b085e2f3c06780410cbd011e56c92c70655010e02781f903ea011c021806f1ac237fc04e87a10512364c0a78bdc80df0164029c0ed03e607d4029404380b207cc0fa804301da014e21986348087013c02387a11b2600c46ff84ad00a6013c02c87a11b2600c43f588a7095a01ec037812f00fa37bc664846d008501f63ea80251bf2171c026407b80f60722037c1f503ee271c0fc81f7142601dc4ae4055838205ec2b28132808f01643d0807d0116011c256805300aa2c542a286e713d1015603e808b0f42011c2568053156e21f40fa81f7004a015458d812080ab009402682f30faa03c413289890351014e001880103ea07dc1348083162a151409182f315da48f4236806f1206014c02a8d95041227f2037c06f1a7227a400c872a80df07dc0fa812303f20094104812100de03c40678d46808f016403e808b0f4201c4027867d03ea19dc0fb8e951b4a070403d81c9008e12dc74882831c4e48f417982fd0246398c2888568808f369402781f903ee011c4ed8b15003211b42a2804d0e56223c037407b83f207cc0fa807b152e01dc4be407b83f207cc0fa807f00f6258205ec4ad1629022e045807d009e01640fc81f50f42030c4488d771ab61fac56c88bb114e174c6bd870d25e21a1c04f80bc818701643d0808b00fa013c2158425085e10740ba8d5b1ad22b643f385c110fa00e41d38d6f24ae360a045c07d00b207e40fa837f0006) (ReplayFast.packedGroup 6 0x15a10ec54f002a0b7417e8445136e228c43f88af05aa1cc439040b9904621ec05c408b87de087410d836b01150af62568a3285770e9c15ac2ef056a0bc206cca5d14ea11ec32380d8856b0da41338265176a016a156c3690696105c188429f81ea0cec1ce82e8851f0094122821b043a0b14028428b88ce11ac23c858f00ad09f652b810904c50366013845d08be145406c427590a21ae2139c4b704de1992065c1970196066a0fcc6f103f21bb2138c6891ff109765f785f1075604640cd424b8daa1e1a068c6850bde03442a14247852e014211fc5870b124362068c6850bde03442a040458d0a01142a1423d80161f8a116c0f905de294402d42198e1e1464061847484270b0c611420f85960dac028420d8f7a1bba105c505179908261cf878d07f60bc20ffc7a507aa2d3a0fcc3ff0f8507de1908a2a83eb1a2c937899906f2293c52e41f386f201420f5ccd3184d032e1f981e680c301843bd80ca83bf108c1e883d5101e096a0eec3c507e2014203cc2a104ce1bcc1f7807883af1bfc37641d59642183402b85830851072600780131da102ee0ee81d90176099c50a83ac838f1a2410641a99e56033c79341a5a1ae427417e90ba8343430c85282fd21d506462418056830b13cc02b415d82ba07920bdc015173505e68f985d3224d05d624381a682e7472c25691d4802f03c40138563002d05662f8851906da23ba0a7c64108d505261aa823f0b1201dc2758641026a32e42ef8056828f0e9417840ab8156001a09ec0eb02da056a09cc2470496014209bc51509121172082c64708ba145408241358a7e1b3c2a1406b890e01aa099c42106e20492097c695226504b68828695225104a68c08695229d005e00b853e823b0bc417692e9078a0142086c685047e1624022410b8dd616c200bc0170321042600b81ea820b005c16640d9802e14ea06ac0170a8d034600b830e8187005c19a40b3802e0c0a057c017053d024600b8090815b005c28d40ab802e08f2054c01717d5028e00b86508143005c296409d802e028204cc01706b9025600b82b48127005c62e408b802e238a044c017060901fe00b8b0e80fb005c1394079802e042a02dc01700b501de00b827c80eb005c13a4073802e082a02cc01703fd015e00b818480a3005c0a4404f8a9e064a026c54f2599012600b8617030a11cc320874d0d3e1192022c01708d6190465c853f0c76103a020c1db17d900e643382ae802f005c026803880771c34967401780761ec400b403b808a0104201803b0072015c0b8801703ea07dc0a38027189222240904045802e07e40fb80d100a100ee02c8039802e00ec0148023083a013c33784250cee01141d680390bf6099c1328cd309ee142a022c049002d00ee0278017084a107401d803900920eb201dc045002e00ec52e820f0cc5013e022866f007619f40398593009d01ce38892cf002d014e38592ce808b011402992a680df174424b40538d16005a022c0170d160112027ca5d002d011620387090d0d010e18c81448083107401d804f085601141a680430012010400b806f02b2014c076840708a627a2022c6f30089014e0278043001210ac21286b2809f011402080090ff2013c01c83cf04ba08cc3fc804f0072002403b404f8082005c0fa81f9098619bc33b81590bed01160208009079e01cc00b81f503f2130c337867702b201642fb803904ba011403a804e808b00243378677002e07d40fc8041098601640ac85f7007201e4021842b085e00dc12d8053008901e601d842b083a0d2403bc2db01de1842027c66f0cee005c0fa81f90082130c2fb803906fe013c0f98d451a8e34dc0e085d3166a260405687e480a701e402080090cde19dc00b81f503f2130c02c81590bee00e4037804f063e01dc077872b0c22114c02940798086386c0068d3a80ef010c70f800d1a7d01d6245801680e71e8400b804303ee07e46ca800d01a234ba02cc01702b203b431a405385be1a1a023c58714b9010e0b98041802e010402180110016122c69c40438082005c6b3800d091634aa020c0170d16002421581f303ea1094217841d03ee05643ea80411ade2f440218047080e03b40848c48808f19f42158d870eca1a540ea8d6a808711ec00b4041834a1f5400b81590012002c021847b0081010e0058d471a7e013c01d867d0cde10ac20e834d0b26354c2b983230085010600b88930a8a1f540ac81a50d1607cc0fa81f7080e03b462482f3032e06542e0837f0081010e0fc81f5159a01cc4ce40419a8e49e469f4017808e010400b81050cfa19bc340805303e607d402c8043071e010400b8105084a1a0433b84e10d121e9c033c6ff0db9010e0238059008207cc0fa8067032e126c233846d008e215402081f303ea01640cb849b18be010c00b84a3000e00245764067808e016402b8129002d01660238041084a107403a84c900b225ac033870d0e220eb401c849b0a721192033c05900ea00ec33e866f00ce164c2344059808e010403a84c900b2215400b84a308da121c0218aec80eb011c0208017020a19f433786810cee014c2704071804a086200dc01b0111019e0238689254e0104264896b0e12101a02cc041002e041400480150026003c6b380891a55015605586dc80a7007c1a14051809e07e40f98035005a010c3e78d3a808f19dc340804109b2))) (q (ReplayFast.packedGroup 6 0xdac1154317896e09bc01c898a85f31a2420f4139827208ba16bc5c103d9047619f811182220194342811d18e20bb2119c3ed04650ae638782f10f160bbc1e8836900a108ee23681f189c611920e2c00d00223b520b5c16b02a700d40a9416b82d640140178ee482d700cc018816a831300d4019900a82f305e48f185d723a505e62e985d523b505ae0158efe82a700c40168ee8816f0f5c26040658d16019204fc3231549019604f8065031224fa032c1c502a605ac346809f01d603bc05b8065015a426c39481f1215600cc49c8179090e3c0a0e2c09f0389085e89280f3219508360e082dc83e3027c04c90c6838b03ac07780ed016e0194844418980ca03bc05b417d801a3c0a0b5c0ef013e02dc03280eb201102de04f87a9013e473404f8153209a05ac27180ed22261fcc0e080b70522099c1bf8099238e174c3f240b7813e1fcc07691130312054c8268031038205ac271832b016e00344068f4524e605f42e9814282fb182c299416b813e1fbc0b5809f00fe471c235856b126105ae04f8153209a01fc8e3846b0ad606247308e5d09ca139c0be854d0a921fcc44c80ed0062221c88985d311ba070420188cd001a05aa0bec0ed013e01fc8e3846b0ad614bc46a817d0a52444c2e9809f2226119c23585af02a64134002926d0fe60e4434181c10cce18fc2b48b8a82fb027c0a9904d08ce062425790b9006205f43f54189813e1fda0c1c695239d05f600684871e89050e04c91c682170e9c34281c481471a7c0e6406581e20192036c69522dd019604f806d0d1a0194189831f229608cc11886a308ce1a14191810b22dd01b60a1806506460c7c18e831706261a2404f806d006e18f48d191a51c8638fc8d38c5f090e023c17e899709c615ac05188cd119623546dc925910fe1cfc16b800100220dfc7e080ed04ce0994882829104d20e044058235047607c415c80b5207d028e04f85330b8203b488288dd233e270c051903f1f8200c408ac26f022901b60328323063e01b404f817d015a3cda0bec02d02f3003417e817d0cfd01b6189809f0d0a4694036920482870194191831f0626027c34291a123fa01b611882330d421a8c3a786eb08cd019609582cf0d12027c002818302f247e48fd82fd148e21dc43a925900da3d4400688fb040a09a41378237103a4684131826500ca0a5c148905d07d2104c0c4912280db027c8fd8a4710ea496443b9235262e05dc04791a10ad600d40a1816300da08d440584a7045105e6076818305f2027c0a98179052201f4131826704d20dfc16c887710fa21d498b883724b2085c19683190ad615cc234808f1eae1a6c776820d03da026421e4319828a0c640e08eec865b000401a803111f6411a18cc143028a058c0e0806d0f72418210bd1271e2a4414405808f006a08d42b58217028505e604f831902ee023c2b58179224e4414523803510ee4c5c91a832c82f3023c2b58177013e03fc0bc9317246a104c81f8035065b08a4196814282f31a2404f868510ee233416c8a470a660dfc90385c102f209943c583b1093d0c6604f8f551e2a3bb418c8a46882300c451542f9830600340168411123e003404f82f9224d1046016809f08220bf404c91f28823003451541838d1a027c8b480ed21ea1044346809f084e3c9c016809f000a206c3fa887f0fd60b6425f837f205e099c0e081831431109e04f868d090e03b487a80991272459a208c09922cd0fc625186ac838b17cc3de81c50d750c6620988768583033c420413d8b2212bc09e816d0c9e0572149c31905e1096e48b829284570b04115825a8787009c2b1930680c3186c03040498d0a0122129c253082109ce009827283bf10840ef40418cd6010206ac01f01a9094e0958252813b09ec04e40a78786029a1cac0ed07290826387820880f3154c03c414981ee05221e6c0ed07e10ba600f83cc85b703e417440f581ea0b6a0e4c0150391051e07c8146884b005422242a981de0aa203bc0f700ed0d36077834c85ab1c2416a40d181f60342086c0f70219028623f80a0883b0014082441584de26e2164c4b10127174492a4069812601a2072c57f00ad024e02b85b301ca038c1648092814f029c30a85cc882342141909092881f410c80c903d200a023481f44078b0e11921ffc5e900ad0fce0848266845b0e9460f822d04c90fc62ef85610a790e560d8839503290fbe2ec927705290226348882f011230ba00dc015212e003c77f801b002a425c00982811f150f86255804c879f03e438583a505690ba61d282e8879b06bc04b43b18c4a244a082c47b02090e760068a3084bb0974003438f9002491c0428447033e2afa1bcc26f055f12c4157435b86b60bb21b6c68d25110d761c2835b82ca0c661e292e902220c6200bc68b002d0d3618484f886931a34012808a8687150c2a0833b8b060cd62af8056866712ac6358496863331c4028430f8a2e149405f430586262a92082c68b08d20414233430381ee0bfe50e814881b31a2c06c42f985fa28aa0c2c4fd03090b7e00789fa8353003c00a82df001210dc00380f103510b7e004809085bb0c8c1d842bb8e1e0aea16dc333060e0ba20f0c70b0552078419f850705e2077411942d5800a0b4e2c382d18a8614fc166c46b1972190430b85b500ad0b2e3458137803a023c535859518be16b430f8647026e) (q (ReplayFast.packedGroup 6 0x21f43039114830f43dc0c383e3053e06ec0bb8f168377041c067829f0e8a273c0dd43e3846a0e1c14f4187a1ee041c898854f07c644bc899801511161bfc1f788511232493c13482f90dba128c3c781870e5a1c7222cc26905f109d62a7801505fa1b2413a43e3a25e0a7c11a83e288af071c286813087c7071c098850d04610ce617e814a853f036419c428f86160a7c14743398672448408380cf14090ce6890910722623c5c007802f13f6041a18bc283164230341f182ff8c4a1362045c0250616022a0ddcfa1062e407a0a8c0fd0e22162417f412f8e22005a083d12d020e44544a6812f220e0d6c19883390856160c3068249164201440bb805702a206ea1adc71106b504be8968107222a04bc229c5870855112e0148104820f041c87b844b13b2441a225d12d0896041c95d90f688971c240974107a25a041c2259121078711ec1e1444b8b0e44cc34a9107226205dc17e84531e2d041e896810722662184226414b801a08dc18f8608820f44b4898808f1e2e0bf452e9121001a075442d901f0056041c516908a820f011434380f7085e1584220844b0c36041c897408b870a022c0a54453801e1624845802d1459112e3868117014a11342259132889b1c24169444b8d2a02b488344498a8a111e2e08440888b015c0c285a28883162407b853c840308048cf415d8ba2175c88b415b82ba056a1c7c003247a0bcc1c743ed8c9a0fb221ec0cf014a00fc8ee44338ba211ec013845d0847198c2518545092e35c4108434394ba29d42b584e3142d05862c881608243009c2b1843308b611f401384230ac603c42c1858908b6118423b84630d0a0d0c02b861d024110ce013856301e21184342853e88571c4407e82d0818b140437a81c30189108e2ad8479084618ec22c43ff81f610bc28e844908f20ffc29e43018856158c07886190c820c02217c6190c3e14f2215c56301e214f219ac5ad0669109e23b84590a2a29e2072c58d01c9108e002806508bd107e344870514a90b0e45485a5017e0b0c615432d91760cb20c8ccb9032211a20a0c00d0281104e009800f1d99102e00a800f1df9100e34a90ce87f31a547ab43ed8e8e2c9a162c69520c5048609382c502410f7e009800f1d950f5e018803520310efe00a879a873f1a5483943978d1a02a21c0c69523c10dce34a91fc86cb0ca455243618d2a3ff21a6c34d0022002c793434d9f62003476b433d8d2a4412178c69522110b5e00a800f1e550b161b983de852f08dc35c427189561b1a0f9c2c503e5091e387839f02ca052c1fd8b3e840346a42e891a0827712ac926858a82230444116813a829f01943428b2706ca0bc209dc09918be121c100813b0a0204340a7868d0d1604741238695006a3eec7f583711fc1091e08e8fad1f863f047bd803106e1080610086951f3624e47e142019f5224e47f5414f9f161a547cb413b9f8a1a547f94111941a0444198833900ca1a1409d82ef052e0e4c028413b82220cc419c8309048d047602f838081af2ecc21240d18b1e053a022c0650089017e344805f1f2608047f389c31f0a00c41f6801506c204ec03f806501ae3f1c08e811104e20c4c107884701a201147d2856b1549035e34483ed002a08047f383bf1dba017c7c989c31f0a00c41b0813b00ca1a1406b8237108e03447d28ba3248220cc179869505de3fe41bf82d70a4d080634483ed04020cf47fc83d7072d0cf634a820186c204ec34483ed002a3f1c0bb811106720cc4100834d04920142107c54f0ae62a1a100c05f1f263b74016836102763f1c0888331067204741388ffb041e0cf41008846867b0444198860d03aa2d0c0ddc3090ac206ea02fc3ed06c204ec095833d00be1eda1f6c68907f10d86344838107da3b7420583611f8e3fdc17e82370c120c7c20143619fee0e0417e8793043e0fb476e802b06c10ef62a783bc88170fb476e800d07010fb61f681771f8d0fb61c0868b1fbe00541f681e302ee3f1c201c05f07f31a2c7ef43ed87020bf403f439781ae211c02f8035070200543f588bb114e111423686951ff2019420388e10a4d035e02f8035070200544fd8ff680bf3e4c1f6805f140e3b7202fcff7072e3fbc2a78f93070208dc234846d00be0bcc17e8fd301ae13d21f6cf930b2213d21ebcff700ca1a142a2854f09763fba1cbc10d1f250ae607e841708460e5c15c43d18ada0f42107c05109fe0a6c117820f07f10f46596846a877b14c446586c512590ec6032858700890e0634686891f6d0d867e387451f0904ee3448fd2816b02d42528c59112e21b43fd813b0ebe102c1b0879f0e4504ee390871d077a1e7a05ac7c90f961c7203fc06500fa273c1e8407d8ec201f444084ad113e1d8400a807d110201fc51b8065140a2f4c1eb407f80fe1d14478407f80ca01fc0178a0507ad01fe03e888100ca001c00f83d10ec212b444f801516e901f61c083ed07ae0ec43b0889f002a0194003801907ae273c1e880c90fb636e4001925900fe01f427188f1027602d203ec745146e0ec4032807f00fa138c14889cf016a03241e843ed80ca28121ebc6891ed50f463448ff6854f007c153433d867a04421d8c02b0703270c51b422d80ca1a141e3822c86e30194342801506d71f7c3f59281065b229c5f1429385260bb218ec37103b90a16142826486330dac1b883848457) (ReplayFast.packedGroup 6 0x449401a82a901de4a9c0738f9f00220b2209dd27702ae3c52027c0b5021600f4129804f04b2041c2e8801504e604ec113854f06be084493482f0827700542578591034e138c047846d027644f488c826d1e3509ce08380150ba209cc13a854f0422232c9238cc508da24b213ac1072236424401a87df087e4a041bf82f7105e3e9a139c4eb095e16440d384e3011e11b415e818502aa3e747d3826d1d9d09668a2911f05fa0594017803504b23c82136c23704e909660ba9094809f094c08383b9002a09642e8870b019e093c343826d0956013c848803505520b240738fa684db1c2c34383bd00fd09668a091450956153c12789e32129094e2948107083643f402684a3095612b487d8f9903770a2417c410b816a00f4085912321ea06ec88987090292161c844808f1e2a052c17e9126825b0294226410b820e02d4085812d21f244ec89a80a5226e1e4451788ff139e0f0413840e784f6039c1e38050849f1c2c1a08591034e16a4953412d821602d401e812d0e1205242c3808f0376030c88c908f1e36052c17e913c8377161c38480fd02df05bc0b3813517f22fc433580490d0d04b687d80c38e12161c05280c2821700f43448687254e1c2488b90f9226e0bf4086902100660592061c135134502d601e810b025a02d438380c322261a1c032912705fa06ec01780351e2a05d484441bb8d2e3c5404785912112078c00881ba81871c1c34383e300ca030a111c8af06f502d601e810b025a00f40c087070ece041c1118a770146089c2a780150e4a02d4255817b114e228c43f9273115e0dec4f19086844f041c00a913d057e4242111c03d03bb0604067870703b902d62a78e07211e00d41de89e300061fac2e585c3248e229446a80b5198a166429741dd874e133460241878446089c3044165802a49041108a2a825b43d4083870725e243ec2558a7e821700f4096912321f244dc00a8a770216445c17e80a303c64232051c5910146069a096c03d01bb0ec4944403d81b200f2062c1210b120c041aa40bb838e096422a403d825a00f408380bb018a43fc00a91470ba2443c06781651e3e00bc06e913f0592273c7d44165811e317c2b584e313f1037600a85d1005e05043f5826911764a6417c40c5807a02ec294810701ba1a541f59111002a059480c82a501890596262802b1e26023c243856b125a30a20abc08f0ad630a2086c501054a113a05dc03d017643fc89c8015020e451c8878e1302ae44fc255810d223a450c3c882fd04e61994134826b04da11c40ff8265075a10841e283c9158a05941a58c3c82cb0c5418d84bc821b44fc3888687021a0dc20abd10f02ae4bc43889143223a0bf40f18187212502ee34a9109007a02ec18190f1020e055c88584ab02ca0d3c88184eb06aa16245928185221a0ab421782fd189e1cb46254165a1e2055c8858303002a041c3888151210a44340b28f13090e245c1eb836a82cb44443c8810721e2059445088ab04e209bc4e78f9a82cb00dc3888107095600540bd8cc90a8a11b40ee838302ce245c458863f203220042fd8379049e3e6a05dc6952212041c01e90f107ce442c2559111002a02ec0b29103221a1e4417e866504d211c40ff8265187a0f141d641dd814a2f8c083416587ce442c05281070956444400a838502ca1c4417983930f4a44343c8866504e631fc1348f9b086a09ec26b826303ba0c741ba85e6817743c41f3910b014a041c255911107ee440c1298355250a162432780bb03ca44340c8841708321e4417e842f0f4a0c4462843f7870a0594179837f0e6a1cbc88687910e3e1dcc274891487cf4bc4388910d2206061c17e8015210a094c544887d0c1223ec2ec81c3846a09a40d5c1c703560be20c3d2f10e220d5494281870c9e2fcc0e143c184de3e8a19ec37f04d209820e1d285038615e20c3c35501764a120abd2f1030e1c441fb815708ad0c0e07e80f7069d0bc689e908f076e4462104c02f15d9043601a810d212507861d3928900ca1c34069863b076a0a8c104861300b100f601e82f1025a0c4c08381e121fe005419e913f2286153c5cd88a710fe0c0c523911c867b443c19e914283c30c4c08380dd002a078434a910d0a9e2e6c453887f0606291c8814303819e1c3c06141e181ba0784978870f0d2a443488183c104e90bc601e82f12272190c03b830285e30bc401e40c3874e030c17743c1846a115a178c3c1069e01dc17843c18e1e4bc434a910900ee091a181c34f048f0e9c12383b48377273c7cf40d38b120c0a01ec1070376034c87f910f2252450c00a80cf0a9e0cf489f84ab1736229c43f803d223a0bf45238221187d0cf62a780150d124adc88e823184ea26dc11183c081a70cf408381bb0462037406786952216443401e84ab0a9e440c63a80d3114e1ce41f34231a5e21c3c06e86952206443410ec21d04ea08d411843ed8dfe1a243c0877d0cd215e21f1c03d067f019495b41bb820e06ec87f910f225244e400a870d0c8601dc89f9093053f029401a836a83770cf40dd810701ba00540f080a5007a1a548849103221a1c3403b8253148e21fc19641e18d2a442a0ddc64305e1061e2bc83ed089d02e62a280b8820f041c4ec829e820f036487b9121030e44c40dd8235053e041c067827503c24452118c46d038d06ee083829f002a08c41f7833f10a2))))) (q (q (q (ReplayFast.packedGroup 6 0x3d1c123c6430292037606e8246870715ac16843418746027218ec85721ad084602f81c798be023c2be8185027b1c34108405f80be003409e81c71de20054165905c838f04f402f800d01320c747778015001a071c776431d80be04f404c8015059632fc82d413d80be003400a813d063a3d443458340863b04f402f82cb002200540e88fdc827b017c15d813d063a071e00481c6863b0034008801506561a541b08a770ba606040518cbf1dae3c0c20681c1063e0c7410243619fc207447ab432b9e8a07447e642078212252402842058f7a1c1c35d87870c361eaa0e3c849040e198a09ec05f001a004400a80090132041406dcfdb03a23d3a05ac69523e9017e06d80b500be0aec0e8907120a20bc477840db816a017c15d81d100661f9c42e80db046e050434a826904c60994148837f04520c4c09e843f0656478427187bd0e0e10b4343413d827a215c86f81cf244904f685e81cf23c1036e7a488571ec902d606d80b500be026409e82bb03a2071c10282eb1dda41341789060840b018c53b89770d2a41f20e3d0771de6414c0178856834b32fc776413d8576074482790691dde0bf411b8695040a41ac4288707259e0fbc82d40db80be1a2406d8686816b017c0e380b5023f008c08240b580661f8c9398003248e1f9c42880990576074405a885723e63d74046829705c2069206dc3ed105d02d68e3806b852a475a02fc05f023e01ac06d906f016a0b2c77840b5816a3e0a06dc06b023e017c04c868b05964adc06d813d1fa23b6c11382fd1fe104f6019826f027a12c41ba8f49247a0c2617e8f64827b05047ad40db94ee1242035c11f00be04f404c82cb08f6297c035802f12723bba035c7e324e601ac06d8f8080d71f8c93987e710fa2144035413d823e017c04c80330fc649cc3f3887d10a21a2c52f806b01b629dc09e406b85961a2c06d8a7700d610541ee42eb88f624e2103c54507e1047e041805e81b71ec446e40c78e0e4b22041c68f14ee09d2035cf471eba15d47af405f8132017c06d811f1fba47bc82e91f909620dd47a8826f0066102400188511002262c0418235018e01aa08fc11f1fb63dfc0e3c033123d047e0e3905b20be12c413781f30bfe050401a88b11dda40244009259010a081c0cf82f30032047a0e3c0330fc649cc0e385d303e60c248e582eb05fa4802184c7e324e61c3c1d382ef05e60bae299856b011e089c7a941f389620baa0e3c03323e209bc91e82f323e60bf41c191c681b7017c06d905d006647ec11191c905fa28ac190818123f9036e02f80db0d1229dc16240db80be0264019891f0066088c8e3885723e5035e0e381f308a9017e04c80d700be036c7c18fe50f5a3fba06dc09901b63e047c289771f0d036e01987e30fd649cc45d80db10e226147fb413d8d2a3faa02fc6b700be3e0c01983851fa2215c7f8405f81320e4c35b805f02e2174c1b092b71efa0c241cd832f0a6200bc46a8ecb10fe04f47c485751f0d0e6e2a78f8686c31adc02f80330fc649cc4388a7706c10e4e7f28f8101b700cc00187e3248e49cc14a8fe881af036c06b438d82820e4a06dc4ad071a036c5ba802f07272814778438d8ba62f5c1c682eb005e281477a438d80660baa06bc09902e2035c8328033081221f41c6920b0446474c9068a4705fa0edc190869721a6483c09e8f5a871b00cc0018801081221441378415096e1f344c580831eb611b411a838c81af05c404c80d7006600bc0c48eef027a049e34a906a81af026400187e3248e49cc06b829520d1035e00188010fce214406b826f082a0334408923d0a8a153c0cf82f3024e00647ae40d78fc649cc001924707721f8c9398003248e035c2a7839b0e0e0e4a1dcc29524250e4e35b88810d0d0e1602f92b684e71fac1394383874e19b21bdc31f15490dd6137803908290d9e032928886bf033c4a1434b8d7a0d321a3d16f00263eea1a0c69514ee3d9a18ec37f04ed0c6e0778a04862b1ff44258296862300bc0198eec86133df40468f76860720cc467853280d700640354301806a00cc80442f185fa089a164c367040d0afe03282ba857300543d442ad8eca2c941ba82ec82c301940e8410382060d1c07584af02c2193c5fb42758dfe07d2139c8bb05ed096601584c484a709a448142238e1e4bc20dbc0fd003e0c240db8631088a0f6a108c5dd16250776018836a82f70c8c208415789460be209dc4250892126201ec0ad007901ce9448b2103aa01942b0807280b3183407e931306b60cc4590824900b2030e15c8050807b041c027813b018600f41a19110807b030c027803d008e4422061c04f21e24414083813b0186444400a84812219030e0279105027600f488485970186442a09dc03d009e04ec19b91048277013c01e870721e2041c09d910d0a9e07748818181221605ec45388a310fe49cc111413b809e00f406e9108816b09bc0a0404f809e00f408380b502ae0cdc108813a844f00bc34b42118cba0b2c108868b0866041a108d11f212a3c8419c914482771a2c09d4157809e1a2c953803c827710cc880410b81d6155205ac04f0d1600f402390f90cba0b2c8468f19226e4a9c19c9116809f02d4085803d020e013c87a912b02ae444c89382fd042242241db814b027621f2108c5910ef2023c80e8f1500661a5a0abd12b21ea1c2c12792f12112) (q (ReplayFast.packedGroup 6 0x6d600192470a8a2c545cd84a3036907762c181b30bbe077212fc47f09060a920eec57d03b906ce07d857d0b06032c0d981dd830a015c38181f8832f02941b5416f87160b8a088c0fb000e0b242c185e908d6193c29e8119032d005e3888017045e1c4407e848d061e077419581110b0e05ba0eec71125e212340a480fd2056425c0ee915082230c3c38892f1045e12340a480fd065600f412f904b208a0cb425587eb0d0e2a3c0b5904700c622c43c88111253609bc138425f8e224bc4246814901fa064c018836b056a47020c9cdcb216e371c85a90b12166175c25587910666125c0c9859f116222dc2a8929b0fb209c4360877104d6143c12f87af11b10cae388831d845a1a1a187c711045e12340a480fd215646a481f8687045a00f415ac2e306fe0ad2117c0fd089a0d6c1e8842b0afa1c44156830f08c608bc3748b52845f08bc377869d0d0d0c3e23386ed0d361a1a090c58907fe0482164c0fb00ae177c0d980ca854b015c07d85df0a7a188c065426386aa162430683cd030906d61a2919681d340f401890a8818303ec33381b50bbe032a043c3bf03a20b5a02ec4bf0a02245c15286f10182098c291805d010e03a212ec0fb04b90886187822085870eac01e426d8d2a430a123c69521cd089e53b91ce844307641614211895a0e3a0e1c7eb114e48f40e19240841b1fac45d84ad163a0bda0c3c2fd030d043617e82c8814f029c28082a5021a12fc1318a150c920302093c4590281029e04c805f024e029a0e7c01500223f72093c0ed0079029e053807d016f002408240a780fa026402f803d002a0024108834a80fb01f405380b70d2a0b2c3458a771dee0bc483e40a780fa02dc34580330132017c01e86950596215c09380a6839b088492041a5805e3bc203ec1a500fa02dc04c805f007a07342ab826920c223ec189831f064240240e79062839b026402f803d039a155c12e82690719073605b809900be00f40e6820c842322a406bc3ab01ae309a106c20d005e155c50282691dea3b2c2a784ad05fa1eea106c21105fa0832108ca05024e3bd2106c8252479069603e809900be00f482d825d20ca155c1348da71b461d9c5028eef20d226e42a781a510a101f603e809900be00f40e6c3ab184e007c47382150bd622a41fe41c5803e0c9a0d2c5d924ee31d4212852f0a6218b430285990a12137a03ec0b70132017c01e807d0aae09a401988570282281476f408584da3b6203ec033016e026402f803d0ece06940428557024e09a4019885700fa1a540e28a051ea90716256838f0032029e53b8f70810b000c40087eb120212c413786c7247a021417e80a6834b00cc0938857140a3d7201cc4ad0072493a093c55704d2050205bc0b7024e069493182cb0389035e47380d7042906960068011002a0caa06bc5eb07f903362f589ea816f026402f803d019a049c06b80b70aae0eac0d28183070102de1d5870d0be202da0d2c55704d20eac0d281830d2a47ac0e691cf059605047a641cd8a9e2e6c50288a71e9a1fb44dc41a58aae0eac1d181838e0e1ef44f0820481af026402f803d0dfe0eac6138557050e0a8c06b835908fe120c02b85e30366066a093c05f0132086401e40cd8132017c01e80cd0be205642938a94819b026402f803d019a413c38788ef0752088c59f87bd024d033604c805f007a060c066821923a50336344868b0132017c01e81a51306471c8eb854f07561a5406691d91f9e103410241a58d121a1410f88ef0a320ea41b48b3f07f61efc3de835109d62c8402b85e3016f1e2c05b819a8307026402f803d043229dc54a414580ca29da02fc05f06ce017c04c8183039a0514106800d034908360e6820d005e1fac20e881b20b908360e681a5883a069482e41fd83fa317a0a2c05f0132060c0e68065006608440a2800d083a083434a822708d6138c1238a7723f9091e01986d8841b01948e485d314ee473c55187f2828b0844019805f0132060c0e6841d048e08347a8893f011e070418f856b028a4c5c8fd8877076d083620e803300ca174c65f80eb14ee3c0c1068f56848f3d1465f91c8844f00cc2b5837b0ade43242c8837284230cfc02f41cd819e019419f803f14ee0e020c1c183000a04140328a770169060e067803f014a474c111920a827b1a5477b405f80be026409e8183001a00bc386803b0c86052412381cd04221fac534885110fa089c82683b720c1089e006870d065a0a5c82982fd20ed0846804836b201d073604c805f027a060c123904f044e0bf48344183a58204f402f8099140a087c777870d0076190c0a48eed1de605ac1b5413d827a084402f8015001a1c3400b834d0c86103434a8f570b0e0d0410240a18142101a09ec1830066084402f870d0132005c09e8695039a4a2411382fd00fe0dac1d89204839b00cc04c86950fc621ec386814925120c741db83b1243104f6386801700661f8c43d813d070a190c94486950726161c0e687630d3e061420343939eda0dac7ab438582923c141db8f5c8307017c108809900661c3400b838507360e4c321928907620e8c1b5818287471a548f3439b8e1a005c1c28033048e3d14321836b1e95091e386821f048d0e1601987e710a20e1411b839b238e190c92791d504d2105434a8fcf23b211c42c3809c87370e141c9c22705e614421c2c70d043e) (ReplayFast.packedGroup 6 0x52400b8033032e091a027c057002e10ac06286950ad61c4424680fd043e4824086831d009d04362eb8ad914822a92062c0fd0e2215f415680330fb607940cb93170d2a15ac38892f1091a0524019821f1ff21c440a3803d0d0e0704552813f01ce0c4c0b1830706320df203ac1972141015e02b859700e9015e03a805700c30d5427580f70b121a2437f8185085e0be41a286db07aa0184220405780ae005c06286952025031603a8057002e00cc34a86ff019642940d081c3219d015e0628017006a01d437f80cb0d2a473c8b187eb03860bcc086857d0b0604cc02b863105f63f5a086c08f02a63d342518126818b01d400b843f06fe00d43f586ff01964bc410f848d0d2a04348c7916f0716013c41780c51f75043600b8695087e0dfc0f180350fd61bfc06592f1043e123417e9231240a0e2c417804f1ffa031625681b302a502863578121018901d603a848d014204343848047029242e409690be821b028403a801704da1624357835514ba11b4271869523ce05bc8e740a180ea005c10f848d0142161c3848047011e05240b5844d08d603ec271803d031a1fac874818f21a1028603a801701420c8408681112071043600b80a1064201d4086801701420c4c0af8355250a138c0df8033044a0c920afc01700660284190807503420732050c0750142005c21c80170d2a0446809907d20f2162435782fd011e29742368ef720c6272430082968143005c03a80a10d2a043685291870b121abc1aa8a5d08da138c0b7916e8143005c34a8017006601d40508589034228aa050c03314ba28ac3f581a105fa22ec453810d240901d6124807480f7019429387090b0e14fc30b80a080eb01ec00b803502220c7c19491ed23ce01d400b80350862473a088c25f0c1a2c840958017091a09ac088803d154a27b42b5887d02be48c48c783b723d9057e3068b210256005c246846b0852138c152803d0712057a0dac1f50cc6297438181b480eb01d40fa426ba0ae41f477b83392071097e34a80168273014414d813883c3078406e420d82ce0f2c23241e581fa1c4410641478e220e940a38bb5076906f632781bd03c902f65f788690a8a02f408e42498e120ec4343418d8bae18ac1c588b710f61f640c6423b8d2604da09dc79109621b02086c58908d20d5423684e30275005e00b89d90219054e45d88a7092a08ec221410d802e1a34944810d021e005a086c01702a60434225919082a7005c0a9810f002e0434080903d1e6a4674854802b06aa098c3f584e32206057e45d862a82a7005c08081530862005c346808b021a465c08680170d1a1bfc0af82c71f7d057e00b810102a60bea087c68d0115043600b89d9002e1a349448017021e0434080844b149a40fa086c017021a043c3f588bb02bd085637b882882bf057c357835504c611ec27191050c5646a20afc44b2155043e00b810102be05ac357835508da138c087816f895629f2087c0170202057c0b5835509c61abc23684eb01ee1624131810f005641148259019011218ac7bd88b1095a2c22087c1011e7a0a0c087415f88621fac45d810d002e09240af87eb114e22ec0448283042a05bc85b8fcb0d5e12b448d416f82ae2a3a0afd0b12382442c1aa84e30c55043e17c842f0309043608780170d1a123408686b704be05bc023847b02be19840fa861f0a3e02a426e425f802e092607d928682df46a481f816f220908460108326821f043425580170202054c5ba41018202043a086c2110219085e2568a8e842b0bec7cd4211802e07c601280aa821b4704822810d02de442a086c5e50fce21f400b810d237e0c8c58f8a2b03ab0dfc179868d048a044c12a83f2802f01cc00b40c3a6260cc40ea82490bba030a0eec42b06ba15ac18241d7a512019438682d081af03b406b413388fe107a059c37702650126059804883a70d7c4a540e780ca039a0e4c0ed0cb106d62ad833a835b0b0410b419d83920d320c9c0ed04290466032863a81d31c2c15440a783f6029a00bc3c3002d032e02381f480eb11ec357841d091a1bfc3818a5d0afa160c19a807500ae29cc5a38627019629d401e84e30bae499200bc0e90b1211a4236846b09c603dc0568017207e40ac15e89cf1ef5005e074858908d6138c0478017015a04648c88f35005649940da8446823303a42c4846b09c6023c056848d04c600f408c91a922ae47147a188d105fa00ac0e191c08233175c1c5862b24ca22dc015887b1e46495c79f40e9815a03a481f902b0232161c38486870b2e023c822816b06e1046600b80ad207a40ac82382fd200a41241918a8911f6182443e8269046a17640d58a2f208903a600b80ad01d2467485b91570062215c8e240e9815a12340748587011e05ac086803d0bae161c49d9264821b1c2407d82d281d302b424680e9023200f41c582e3212e42ac0c990b3021a495c134887d03a60be208cc25f0232425c8aa80310fc621ec58f837f04ca099c0ee81f1079a03ec29e819d0336239c2ae81ad036206140eb8cd282330774047816b0fc6215c43d90b323862c7c1bf826504d207c407d853d0336239c08c82111f91097e8a590ab147246920d9c539036503a600b80ad091a42a48c880e9007a175c4d382e311760dfc54782f709563efc417919681d3464407480fb03ba06d429e81f18b8217a4932825f03e1))) (q (ReplayFast.packedGroup 6 0xc4c11a860902760bf41ce814b02bf026490d414b813201dc0e38f048277214443e8203067a0b6202bc099002e005400690c7140e3d3a022c099002e011416a805722f202b409e4057802e02b416a8099027646c400c80568277026434a80310012215c8d7405781323d7c0a582fd243101161938099002e14a401e813b22ce01148a6805722f62a0c0a9800f10c601ce0e88f2880af005c04c813b007a01148a691670e1a4a24032844d00ae054c00780731e51011604c9167006201148bd838b00ea1f9c173887d22f20b642c38709062608ca03ac09900ea459a022c099251201141d8856b22f20c8c55281c7035104ee04c803d002e04ec0af8a83002a003400880f101b5057e05380310132005c0af87e710fa0edc90d413b81e2026401e8161002e04ea0b0c0f102c504ee226838b006204ec3f38161186904ee04c813b002a00340bb8f4e82c7005c0af844d02c200c43f3887d01322a94523856b008a4a2490d416181320c4c19186f32361057e04c8015001a47dc0e38f4e82a721ac7ed801122cd052682080a72061051e84e80a7215904fe8bc813d8d2a453203ed04100fa40c209dd14d002a467a01dd05b002a40c200bc0170012068c01d40df801a0fe205ec0df017901ce0b08686807701cc01d413582fa270201dc249007504b68b8800d1eb1034e089800b1f3d02de0698f3700163f0201dc017001200ec07b80068143028400a800f1e4902868ac800d1e89025e52480a0807702dc01d81010076025c00b89d9025a0b14007813c82670f7c7bf800b1dd904b6774800f207d049e0938ee7002a3bb2093c00d001e40ba04bc03b0202025c00b8009024e041434a90cf001e3c32093c0970076005c0048105002e276400dc01b2155043e2098f8d00163c0a065ceff00163e2a04bc03b0202005c00481050196025c00b8695239e003c7a640df801e004c76a40cb812e00ec00b80090196041400b852901be06a43d489ce81bf3cd400791908197005c4ec8f3500163efa05ecf4500163f3204bc03b0202032c00b8009012e041406f800f0179037e34a8f74818303047ac80131dc50306005800f1fc5025e065831f0076005c004804f021e0414004848d024e1a5478f80c1035e022414083e9012e037c1204127801e1a54894808905020304120852105d1043e00b80cb0012041434a810e82273c540098ece821f043c7ab80131dc1043e005800f1fc103767a1800b1f95032e06580b7816e005a065c03b0196040400b80dd13b246a206ec00f03523d0a069c00f01a5032e01d81010076005c06580dd1eae06a47a040dd802e002c00789d31fc1032e191804f0196037408782111e29043e00b81a9038a3c4a06ec01701a6276479b40d3802606a476940cb802e003c06581c513b24412065c017001e002c4ec8fc081571b0c8b740a19752452a01dc017001206d400b803b014202aa05ec695241102ae036800d00221a540788360814300ec00b80150d2a274c1a3404f83820e2c027403b807602b405040a580223f82050c017229603c40088a4903a23f0201dc03b002d01d60bb81a8809f175c13b403b815a004c00a89d31f59005e05080a5009e00ec00b870906da034c803804700ea402200bc0a5009e00ec00b80ab0d224a2434a8061202502ae01d80ab014a013c01d80170d2a404c83c90630202162423484ab1dee11b410440a5849200ec1b680a50076123437f80cb01120c5a052c017006a013c01d8695210241e483e8791072e3e2425887eb1176240424a849702761b1c31782b70415013e01d836d009e0286087803a809f092402740758e12034c01d8c2d0b0e113421b80a5035a11ac87484e30319013e03a80170076013c05080610179028600b803b00ea013c00b80330fd622ec01d848d0d2a02f41aa84e30142499424a92092406175c258912911ca3f8205ec6950156433a027c04f00661bfc1ab8c0c809f00cc3f588bb0fce23fc34a804f095612540a984e30b06162487790eb042a07e2027c69500661fac8738589072e013c0a94075807601d438492ba80eb01d401d8017017a1a5405591ce818b07fc63f40bd887e0dfc05e828304c902f601981e305e61a5421f87df100602f41bf8101182e0994133826904fe042412a83f51fc20abc7ab40bda40602ae01481b480eb092403a8017006600ec05586850d221a540cb91e6815700ec03a8017015202ac4d388bb0d2a47b410b8fd6815700ec0548075002e10dc246869523da3f5c8f5911d095a03ec1228025140a02ac13e8f4d23ce136c0ff827901921e4407089b080f70c340894075802e00ec0198695087e0dfc60b826505062dd4255804f895a3fe201dc04f002e029c01d92890d2a0ec481c4057814e097401e81d70ad60dec1b291628077013c03b8017043e190c06e803a80934a2403285870a4e01ec0b384f30aba012201dc04f00764a2400b80a7076201b40278643002e00cc03b80a70e1a01d400b804f2512190c246803300ca029c38681d70ad6015c01e80c50179015e4d3837b065a457a027c05701fa113402741218b0e03f438892a7063a04d403d404f802e1a5402b8711259e4bc40a8804f002e404c83c829f20c5044609a820c821b03f4388831d007a0e0c55240c58066065a027c0570e224b3c02b8711091a052400b804f0806015c38892f1091a) (q (ReplayFast.packedGroup 6 0x5c05c8ef105e241c205cc48d059e00a400b80330172214405f800d046e0bc4061924f04d2005c5ba84a309560be490f40c590ba08a4148813a8187005c8fd40bf806612341678029002e3d441848164817310241ce80151ea1023e00b80b9015a0174821890b011e00ac05c868b08f600343f588bb092a128c64740b9811e005c02e80ad2342410c01580b5017102ee37f80c305f102e60068b74816b128c25684ab1f8a06ec8da409f81da1552047c017091a0b3c01480ad1e75022e04581a6811b3cec0538f6881172a0425740438ba2010a018c3230ae600c43f180b9150d01f61f7871880ef00cc01a900c806f004c13940198032005c047848718be281c32383530cf200da014c6bd0052040401e40758ba212b40248bb1182501ae00b886508d602fc0ed839080d3005c02fc0ad229d00de2d9867100d100a6165802900be00dc8e380cf00ea464c0e88fcf00d60174827406b802600cc1d9806a80eb00a401b87d7005200dc8e3805f019e07447e7801300ea05c408190bb134e01ae46a88a700d501d6014803723b205dc5294037806e005c01f8a04806f01d401b805f005201f453b91f700ee0c7c30580fe80fb00a405a8074806f01f4014805f00ea00dc0468a070202427203ec02900be01d401b801500fa017c0468029140e435a03ec54f046100de01b810122cd00de0328037014e47dc1c580db00ba004482d840910fa495c37c407782ea431a03ac02900be05dc8cf808d140e42b202fc2cb002e00a48e991ef02ee46ac02f810122e5017e00b8015014e484434a920f150605d48694029859600a2021c22723a100a65228101002e010c02f802902f205dc65f801722ba4654828801500f900a602f804302ee32fc00b8029229e40cc8c1804f140e427a014c01500ea01dc2eb838b011612bc0d3859109c611b44688499005222dc41a887b0fb205fc92b824d0ee9022e1c58015002e022c821843f2019022e2eb8015002e0b8c857807d806607f203bc015002e41d48dd840910fa489c1db8a0721c501d600b807500ee0e7c82140778716175c00a801718be138c24c9265116e00cc43d87d903de46e203ac01723761a54914405f808605dc65f801723fe41748e491a1009e281c864404f863e013a021ccbf00ee1c1c00b808f18be4bc42b5859109c605dc03a805f22ba40cc8be909f229e12ac0e08031063e010c24a405f802e01d40b8805f002a46d48578a03081d01de65f801700ee05dc0944077890e01dc275801700be05dc03a9195236e00fc17e80bb236a28bc42881d110a609bc7e24077802e05dc047856b18be138c65f807702e204a402f8015215e46e4207809f232901de4988075a342029c8b44073802a004c7d64061801e044a02ccbc5090901260098028802f017400b402180421cea023c0f1250d00ee009852a805312b492682f6802f026400b802900760924835403b8052005c01d89d9009100a601d80590052011c0da405981160184019807300760404346801700ea1a1c05480f70e12016426d80fb00fa08fc0628feb242a3d7c90c84eb19720d5406484b70f22038c03b818481f7436c7f6921714e21aba062c017028d022e01d868d011604ac030807300762764346801700ea09241a780a901ee136c03e921d23b23fac90c9215063e1e4425b80c481ef1a3405486ff0506303459080c385fe1b7203ec69500c101d6030803b0d1a005c343870901690186039803b13b2040434680171e7246cc03a90ad0b1203dc2758cb906aa46bc0548fc301c603240c28061085e46b4202879100ef26c42df8621088101d601d868d0116005c01d89d9233e040479c800f0d1a464c343870923620b940ea817a80e70db401d4059801e004c76c40498d2a410201dc0d9013200ea022d17100263ef201dc045002e00ec818804908a645e2024c049045e04f202bc00f00e501268b38151213a015c024813e80af056401e92b702a203f4388842b05264c4c0ee81190b060cc40a981a9036e04e201dc045002e015c01d822f20821a54090906a8077005c02b803b008a03f4388807500f9015e00b804500b201dc02b80c301f600cc00a871102a203f409090d9021a0c4c17682f3039903ee00b81212361030e09091f480af01dc00b804500b21c44061831d002e161434a8015007a1c44392815101fa42b40e089a7114e015c343857d0b060434156814f0e6a1cbc5cf40c38d2a467a03bc017008a08bc02cc0a700b201dc02491b080ef054439281e080eb030c149405781fa1c440884045808a02b404c801723261a5412491d8808b011402b80ad0132005c82080fb0d2a11348354057802e0264022803b007a02b40a4904120da0e2c02b80f706aa113434a82b080af005c04c843f2015011604c8017008a015c84e8263002e026407b844d22f204f404c801700ee45ec01e838b0b1210a407b815b06aa01d40de928506260b6443e87e7005605b47944057829616242148057079a06420a5c045015a005c04c90ad0d2a051e12490d880af011404c8017007a015c0a3838b015a052c07b844d02be46c490c803308a1057e0af91af24ae21f41ce8a071e71057e0198b6f24b9052e85680330fce21f492b90d6828f011402b8017029602640a390db02be46cc07b82fd006611340fb921c828f026403b81468297005c37982a1070e) (ReplayFast.packedGroup 6 0x9418680b30435014608483ad00a209e413040e98a9e0eea072c45902e500ee2e8803a815f00a405740db895a2f7a06bc2f507b5035601981a481a702648f740d1895612b408e40cd804a49b2063c68d048a008c03882068177042437a407184f2094403840af806600bc77740a38d2a420204dcc9500420a04128811b07d1021e084827d04ce09e41d0805080f71a4c0544073802e03ea02cc43700b101b600b808680c703cc07e4061802e036a029c05301a5015e205813480a710dc030403f83f600fa022c017087900c624680288047095403d401f803e008c00b90328047007c81b80ad2056008c04c8149006240bc022903507c204ac21c4045803e02b481580230d2a060481c4031804602b400f902b0d2a0cdc81c4023803e008c00f903b0ba240dc022902f07c240d42a780cf015a40ac01d8f7905c220bc502900300620dfc093843f2059011600f8343207500c600f902f00c602b481592a70871008e04c9030803f005c00f80230132048406d4023802e007c44d801f002e03648b480ad229e123406d80ef010e008c20d80311f6a0bdc45d869507120112011c48d0046036a022c0d1025100c60738a6c80470f3c536401f815a008c0368023015a454c029848d0062452c067854f00e604840148f2300560cbc58a90f1095a007c7d64031891a008c0568053004e297c8a480291e4600ac018803d008a3eb400581f3065e45442a280c70d1e015c4e2842722aa06141458243212d01162468023015a014c52f914900523c8c018803d0ba600ac206804505c2425c0e082dd22aa09ec103820508320dfc04e81ed0ad60c0a018c0ad0046014c0138557003e03b4134810b1f5a240c84b800b096200c48a880c722a901ce04b81d100e5014e056802300da008c056915322ae014c8a580cf0902281404b406d81324532029c027015a008c029915680470364011809900da459c8bb812100523ca4007803313f501b601180d9013602640908029033a00cc3f580f70756155c03687070f7a29dc12581828137008c04c80d90242007c01e85d3013200a4019891f0142026c206827b040e10640198a77014602744e0856b03820c7c1d7401f803e22a406b40ab803e22a41d48519157203340c9406d80da02ac34a918a8157153c58a86950175026e34a80aa808b1604014809a8047008c06c8695091a00cc057804501aa06741a380bf805232fc1e7803c808b46348b88fbd008a12b43aa40af8046036434a80bf01aa02bc055d16f0156033c0e840af8046036405f827b091a00cc05780e70052008c00b80d9017e03542e8848d01d22704050804f007a04e41538113051215140728af50f22138c2bb83e506fe185c47340e781ce4a9a057c24f091a00a42e8801f01d622a425784c5015e00f427180a103720e2c2789281163103968b5800f1e5903562e88033098902fe06c83d922e1015e267856710dd014e2e884231091008e01186950066014c04c917722f6459c8ad9179019e153c953889d045a00f454583bb00ae3eca029c6950132456c02991788047008c019809922ee459c167802905be3ca2011c695013245e432e909d0d1611ec1678029017e008c42484d10996039495484fd01a902fe7948fb3017e10fc1bf8c8f04ca128c129413987320a12095c5c10ba60b0c35d40e98b7a45b2073c0e901cd015637f8685105e0a240aa80548253005c84f4121857e4ada08cc64503cd02ee2568fba81030a4404040b980162b6a058cb21017502062e0802b000620043ed8db9019202e4058848f037e02040cf81988227007c0e4818b197504464e78f86821b153c2774103a0a2033c82640bf817e3ca207fc0990051029600a80a481fb07640ca40fba3de01a48e440f7903600f206fc015001a3d3a06dc0db22b9034612791808187034406140db80d245ca062c02f098902e601580b8818718742fa407380e6452a05fc00b1f65026e01184d302d20a246178213013502e600581e8811f0e94417407d8fd6235445d847b14ba29d42b584e30a5e12542a284a314e500fe06c807d014e01a434a808f002a00fc01786bf0d2a00bc00a80a702822dd413484a309560be4917403f802e00fc24682cf00523dd403a89cf1dc1023e03e8695014e01a424682cf0052037c7ab9209005e1afa03ec0db091a0b3c01480ad012e01f403480c3017e023c02e80c4811f023c05c82588187005c01f848d059e00a47a18075139e3b4a05cc4ad0ba23f2a03ec0db091a0b3c01480ad012e01a403e80bf00ba02e406180e31ef502e6015808f0fd612b446a88a7052a3f2203ec069091a0b3c0148f3f00fa02e413489770aae00f2071c54f0d99036e056848d059e00a479b809700ba40fc0158857234901ae280806a818b412c03a8f7a8187017482340bf802e00fc4e740b99e823cfc10e8f3c811f00545e9408d8ba20962034c0d9002e012c24682cf00523cac8b482d700d200bc01f8b75095a273c7da406980d2012e05c808f091a0b3c014801700ba0234778800d046e0e7c32e900d009641c2046c0b9011e005c019808d001a08dc1ce82f1017e197486f831f018902fe05c92cf011e029c16780170e25023610f848d059e00a400b808d0d2a3d9c7b2865d05fa3c1c1db81e310ea002400888a51092198c76d84d30a8a2c347b140b9811e017424682cf0052)))) (q (q (ReplayFast.packedGroup 6 0x26402a91d3042e3f4200dc0eb000a036400d802300c60244855401b80c2036404c801b0bfa431a00dc0d9013203bc017806300e600a405685d300ae3c0c062801a80c717f4030402f80c217f406c81d3013203bc14c8029015a015c781801b005e029c35f90d080c3036407790b9019e018200dc01b2151018600b90bc807f031c05b8258806f00fc24682cf005229240fd8017018e09640958200801f005425580928007000c10c803700f2003c4348fbe801f000c01b8219010601e48c88013001e012604c80e30049003e0568003043200dc06540038046029c04c821900c2029c01180990d12000c34a80a314ee3cc2001c00301061a2405380230d2a29dc8b74003801e00bc3f588d50006491c3448695014e008c14a897e808346540679190806f060404c886900f2020c10c86bd0026009401f8049006e07c403040378082153c05b803b021a00da024c079010607c48a540379e6e1b3476940318056002c511401d9f8a3f042408fca8027004c00b91b68027018c04c802500ba00ec00e803700261fac0188f3f00f64434024808d238901ee04c881b0049012602e803b013200941d58557182e09a41418fc9120612c48de4013806e01248d28013072e3f22024c037009208ec79f406380ba00ec00e8099004a00ac0604049801e002c8d2807b1f9100de01b9153003a017401d8099004a00c405e8f3e806f00dc7e48049238a035c20c91530132009446a80630256321c04e4037803a02640128037018300c479f4037a2a6004402491c50132009402e803b00561f7c4018379237a018c383812b259200dc8d24063803a466404c803f004901268a9801d0132009402e803b0ba200c479f800d04b1007604c8049221a08641d28017003a42cc060803b1086030c03140c1809244342dc80090432471400b91b7013200942e880f9045a03248d291c5002e46dc01285d104b203040e88f3e8193005c8db813704b23cfa00ec017236e01248868219238a026401285d10b72002406484c5005a3cfc00e80c123490326024910d01f2273a024c0e1234a02640128017236e174c06490b300920b847e44049895a01245d88aee8193005c8db8099004a174c07091a501923f2401b802d06363cfa064c017236e026401280e1234a033c0649153002a074414e8f3e81c304bc04c802505d646da064c0ef04ae0082038c9950075009603880e1004a46ba038c01723550096012854f00523ce400780cf136e273c7e180c90765009607780e9229a009418585b9020e01c4176834905dd03a606c919f002a03dc79c80c913f501c60748071236503a607b8f3901b246bc8cf800f0c0611b448b803b005603a2038c70f00e200a479c40718e1e464c07d90ad00e2453400680c901fa0b847e140fda35e03f411e4071a35e01c40648fc3047a002c07ed2730fd6229c14a80e081f703648cf82cf00523ce4007891d13f646ba07bc31b005103ce02e803a81c303648cf40df833604640ca40d7881a09ec10340aba0d601d47c4403b81b240fc1b1904101be036481f836320820334055803b209502ae06c903f002e410c066854f06c641043668f7b0156035c80c40df81c2037c06640e1819a00ec82580172086153c0c089792089037e82480311dd2005c821800f01be40140b5820e81bf005c821854f0d9a0b847bd40d7802e410c04c90410ba603341f08223208900ee00b90430ba2153c1f0804d007641142518f7b01ae007c0e5828d05e6005c821830b048240f4200901881af005400b84812085033606c80cc81ab026483440cda0c2005c83880cf022202b4823809920d2033483f801720e201d483040cd8046029c00f40cb802e4652064c02b00ba4102063c05d207d026e344809a8167036406f40a3844600a204dc0670df60be204ac05d006602640598029006a405412780a2811303648ff401b8136026400d90b7002e031c857401b819242ac00d8017215e0264856809501120a0c7c58557095a42142e980cc812b032485582cf004a0252064c0cb216e425c85580c921620264856803f0956006c00b90af025603365eb90b28197005c8578099018f42b406390b2819302648568181007d031e04d801b090242aa04dc05d08f60b2c00b90af02d60264856807d1dfe1a2c004800d0196117c04d9096818346bc8e280751f9102f60068a3481772adc25b826f11fe1b1a023c5d1008d02e69789220810f00c47a240718d0a02a2029c24f1f2101461d280f90335011e2ea81068083005c280891710b6011c0208c14808f076448b85010441008e023805104ae008a028c02301de0082011c68d00ba040402982450d2a031c01280d901aa01c48fe8f510046034c1cb8099010e01447ee843b0f82002c05c407180a6091434a80c7004a036405d8f4923c641448f083970132008c7e891d3010e04240288071019212b40ae81170f8203844d7857909b502ee2fe928680a703fc1228695018e009406c821f019a05ac1558053239e008c1cb80990286021c02880bd08761f0405cd26509c602ea029c0a9018e03642ac80990876087c0b580b900a6043c2624053843e05ac06380d9098a014c099804f018102e67a791f71fb6416c08380b9218d02ce019802f1df10256022800680431a34012830b0042025412280b3051e035a010c68d0041035e06b81248167) (q (ReplayFast.packedGroup 5 0x252012c69513f61fac40d9218803b01741d28c1f155603d4151810900b60e540d882db125e053402882cd02450006000801385fa0592005d167014e47da004c2870135001e3c880ba800702b404c8025005600bc001803d01b2002c00d801f00ba00ec49c8487002a174c3c18259095a3b4a001c099004a000c00f8007004e002c02c802b009600ac0178099004a17042e8802d0aae0eac01f81b1180d000e0098007000600b40048027003e026400580250056174403a8099005200ac01280551da5004e0038009002e02640128219005a027c005804d095a00dc047801d002500de04c8025013e002c10c802d009a12ac01585d1000e002402c80371e7a015612c80f2809b0264012802b0ba2012e026801280570364015404984722a3a015c05d002e0264012800b016a005c01d802f01320094005804917ba42bc00b803b01320094017800b00922dd40158a071e75001600280de809300140364045800a3012003c005000d00be0fd801a805b005c01691a92376007c017801280871a240334041802e034a01fc00303d500060008186806f00140e8402f80923f2a016c01723760264012802d05d64442016c099004a005c8dd82cb1e8600bc32e90b7005a007c06e807c805f09d408f809908f60b2c0fa825b004a3f2c8e084b11e86112c8ab806b00e1007e00289ce803701740029287003d002e01280172342002c7e0801b00523cdc05b802f0ba608048828c2707560204063402f802e468401f8f368037005c017801b004202da017c0252342174c10082192209006e01280211e6e005c00d91a080430014502400b80160b84855401b84b2031a005c005004a005c8d0801b001607440908f37040200b426280050042025a005c0051f82002c5028f36801700140128017234200b400582bb0402131200dc00500523cdc00b91a12322009401b928722950016002810501da010401780cf015a441400d80ef00ca026407f919f1e6e206c01687eb012e02a405b404181b2008c01780cf0d2a03b4021887f008243d404c881b22cd010604c80a7004600bc02080cf003603bc014803d103602cc54191f68087008c02180990079010e017804100360c7c16c8023019e0e2c02180a7076e481a021c02f019e45bc0a291708083011401780cf0a5203bc03280410d2a03640a180ff00ba021c050810300860962020c0ad005e14a4077800500810116056802f0a5203bc002802300830414020402f81e200bc05685fd008a012c02f844b2341012e01180d922d1011601785fd00960364069402f81de02b48ca802322ba029c8f180d923920ae400d803510321fac45d804525e2) (ReplayFast.packedGroup 4 0x2e491080390d0a09a40584005802e017404c801b00060014832920d000e434c12781a7140e474c2368f5b05fa08dc18a8030800f005c04c920d00ba41940018033014e484400a8023001200f454191d3254e1a24003920a8013005c00186bd079e3d6c17891d2800b005c02e80990036005400180a7004601a42568005005241447a491e301160dd411b90bd23ba00e40248269001200f2002c05d0006093c06d801700ed000600d800301b2026402e800500520004057800f003a009405780131e8d00962a78099002a0bc458a8141094612dc072401d805202147e7400f81323fa4001809900ba033400d8015014e1fac4538f5d0282267c134807f242606ac04d81df00850006002805d0006006c000800f019a000c01980da801f02640148015014e033401987df25023b7c7ff8141001e01bc13481571fed000600a8003014e038c00084811fb1001602e80030046007401286bd074a307c55582a3000a0f4c6698109060e0b6c1b7822b0261009600b80030036029c04c8117004600f402e801d002a036496e8025254e009c4fd87eb00fe206c35b84db01aa486c7f490d7008e12dc0e08b7a804f026401a8033012a062403a8f76804b1a5401280350066404a00ec05d0132006c00a8003014e1a54011824f003a00f401280330156))) (q (ReplayFast.packedGroup 3 0x8c06c805d000e00140068009001621a401e8021016604b40938f5700ae039c02780868017004400180231fb6067405f80a48013000c01182e1140e0672003c0030622281c18040058036000c34a80d9000a47d48f980070052471c1788f4e800f017482d80030046002c12783cf01ce4a9c863803d1fb61a2415991f106fe04541798044800b005c001801b014e1a5406c84c50876174490483cf23a2215c9034001803e005c00d80150006029c34a80230002026402e80051fe63fd47f28f8300d23f4402992a7079e0344024803c800b005c02e80990002000c00d869501b200149079073003212b47b38375046e) (q (ReplayFast.packedGroup 1 0xc01186950036029c0008005008247f4044848d00ba01cc82e824f079e039c95390c9007a3f740e78689009212c48fc40058132000c00d80a70d2a) (ReplayFast.packedGroup 0 0x56801701b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41990 : (runProg 6 (evenMask 217) (s41990,get4 s41990 0) p41990).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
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
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6281 := (m.poolC false [10, 57] [15] 0 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6283 := (m.poolC false [10, 57] [63] 0 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 60] [63] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h50 h51 h57 h67 h69 h74 h85 h99 h116 h119 h122
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u117 := (R u119 (R u113 (R u85 Z2720 85) 113) 119)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s41990 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3372,Z7053,(R u1 Z3 1)⟩,⟨(R (R Z905 u17 17) u50 50),Z4945,(R Z7760 u122 122),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1608 96),Z5459,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2348,Z6320,Z2348,Z2348⟩⟩,⟨⟨(R Z269 u5 5),Z3564,Z7172,(R Z269 u5 5)⟩,⟨(R u85 Z1127 85),Z5044,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u99 Z1851 99),Z5679,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u112 Z2485 112),Z6552,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u74 Z488 74),Z3817,Z7410,(R u74 Z488 74)⟩,⟨(R Z1328 u10 10),Z5178,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u119 (R u99 Z2022 99) 119),Z5857,(R u119 (R u99 Z2022 99) 119),(R u119 (R u99 Z2022 99) 119)⟩,⟨(R u119 Z2869 119),Z6768,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4779,Z7550,(R (R Z644 u5 5) u9 9)⟩,⟨Z1472,Z5287,Z1472,Z1472⟩,⟨(R u99 Z2224 99),Z6084,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3144,Z6893,Z3144,Z3144⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3425,Z7075,(R u65 Z67 65)⟩,⟨(R u51 Z945 51),Z4970,Z7825,(R u51 Z945 51)⟩,⟨(R u96 Z1648 96),Z5537,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2386 112),Z6359,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨Z299,Z3635,Z7315,Z299⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5070,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5718,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u116 Z2669 116),Z6627,(R u116 Z2669 116),(R u116 Z2669 116)⟩⟩,⟨⟨(R u74 Z507 74),Z3860,Z7445,(R u74 Z507 74)⟩,⟨Z1375,Z5202,Z1375,Z1375⟩,⟨(R u112 Z2071 112),Z5926,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6792,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z679,Z4848,Z7590,Z679⟩,⟨(R u85 Z1506 85),Z5312,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2254 48),Z6132,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3184,Z6938,Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z150,Z3455,Z7099,Z150⟩,⟨Z1017,Z4994,Z1017,Z1017⟩,⟨(R Z1734 u33 33),Z5603,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2429 112),Z6410,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z3675,(R Z7350 u122 122),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1232 96),Z5110,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1956,Z5771,Z1956,Z1956⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6704 u122 122),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R Z535 u9 9),Z3878,Z7482,(R Z535 u9 9)⟩,⟨Z1402,Z5242,Z1402,Z1402⟩,⟨(R Z2134 u97 97),Z5990,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z3031,Z6816,Z3031,Z3031⟩⟩,⟨⟨Z735,Z4907,Z7626,Z735⟩,⟨(R u32 Z1534 32),Z5350,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2295,Z6236,Z2295,Z2295⟩,⟨(R u119 Z3255 119),Z6961,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩,⟨⟨⟨Z185,Z3512,(R Z7134 u122 122),Z185⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5015,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R Z1763 u97 97),Z5652,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u48 Z2466 48),Z6495,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z400,Z3725,Z7381,Z400⟩,⟨Z1290,Z5145,Z1290,Z1290⟩,⟨Z1976,Z5810,Z1976,Z1976⟩,⟨(R Z2784 u117 117),Z6729,(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨(R Z564 u67 67),Z4751,(R Z7519 u122 122),(R Z564 u67 67)⟩,⟨(R u32 Z1426 32),Z5264,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2169 74),Z6042,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R Z3078 u52 52),Z6862,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z772,Z4929,Z7716,Z772⟩,⟨(R u32 Z1576 32),Z5376,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2329,(R Z6281 u122 122),Z2329,Z2329⟩,⟨Z3322,Z6999,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3384,Z7058,Z35⟩,⟨Z920,Z4949,Z7768,Z920⟩,⟨(R u32 Z1629 32),Z5470,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2352 48),Z6330,(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨Z287,Z3589,Z7297,Z287⟩,⟨(R u85 Z1131 85),Z5056,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u116 Z1856 116),Z5693,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 (R u113 Z2549 113) 116),Z6566,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩⟩,⟨⟨(R u74 Z495 74),Z3828,Z7416,(R u74 Z495 74)⟩,⟨(R u74 Z1339 74),Z5186,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u48 Z2041 48),Z5863,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u113 Z2933 113),Z6774,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z650,Z4789,Z7560,Z650⟩,⟨Z1482,Z5292,Z1482,Z1482⟩,⟨(R u99 Z2230 99),Z6096,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R Z3155 u117 117),Z6899,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3434,Z7081,(R u65 Z71 65)⟩,⟨(R Z957 u17 17),Z4974,Z7832,(R Z957 u17 17)⟩,⟨(R u96 Z1652 96),Z5543,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2390 112),Z6374,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z308,Z3653,Z7321,Z308⟩,⟨(R u119 Z1192 119),Z5077,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1929,Z5727,Z1929,Z1929⟩,⟨(R u116 Z2673 116),(R Z6643 u122 122),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨(R u74 Z511 74),Z3864,Z7451,(R u74 Z511 74)⟩,⟨Z1380,Z5212,Z1380,Z1380⟩,⟨Z2083,Z5951,Z2083,Z2083⟩,⟨Z3005,Z6798,Z3005,Z3005⟩⟩,⟨⟨(R Z694 u10 10),Z4859,Z7596,(R Z694 u10 10)⟩,⟨Z1511,Z5328,Z1511,Z1511⟩,⟨(R u48 Z2261 48),Z6140,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3208,Z6944,Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z154,Z3488,Z7105,Z154⟩,⟨(R u116 Z1022 116),Z4998,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1749,Z5612,Z1749,Z1749⟩,⟨(R u112 Z2433 112),Z6420,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z354,Z3688,Z7355,Z354⟩,⟨(R u96 Z1244 96),Z5128,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z1960,Z5788,Z1960,Z1960⟩,⟨Z2771,Z6712,Z2771,Z2771⟩⟩,⟨⟨Z541,Z3883,Z7490,Z541⟩,⟨Z1407,Z5249,Z1407,Z1407⟩,⟨Z2139,Z6004,Z2139,Z2139⟩,⟨Z3041,Z6832,Z3041,Z3041⟩⟩,⟨⟨Z739,Z4913,Z7690,Z739⟩,⟨(R u96 Z1548 96),Z5357,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2305,Z6242,Z2305,Z2305⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6968 u122 122),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3528,(R Z7149 u122 122),(R Z189 u67 67)⟩,⟨Z1095,Z5019,Z1095,Z1095⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),Z5661,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,⟨(R u112 Z2473 112),Z6514,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z405,Z3758,Z7391,Z405⟩,⟨(R Z1301 u81 81),Z5151,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R (R Z1998 u35 35) u55 55),Z5814,(R (R Z1998 u35 35) u55 55),(R (R Z1998 u35 35) u55 55)⟩,⟨(R u119 Z2823 119),Z6735,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z590,Z4757,Z7524,Z590⟩,⟨(R u96 Z1440 96),Z5268,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2183 u122 122),Z6048,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3108,Z6868,Z3108,Z3108⟩⟩,⟨⟨Z777,Z4933,Z7726,Z777⟩,⟨(R u32 Z1580 32),Z5388,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2334,Z6288,Z2334,Z2334⟩,⟨Z3326,(R Z7013 u122 122),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3392,(R Z7065 u122 122),(R u1 Z41 1)⟩,⟨Z924,Z4956,Z7802,Z924⟩,⟨(R u32 Z1636 32),Z5479,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2362 48),Z6342,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨Z291,Z3615,(R Z7304 u122 122),Z291⟩,⟨Z1148,Z5060,Z1148,Z1148⟩,⟨(R (R Z1892 u33 33) u53 53),Z5704,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u113 Z2555 113),Z6610,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u74 Z499 74),Z3832,Z7422,(R u74 Z499 74)⟩,⟨(R Z1355 u122 122),Z5194,(R Z1355 u122 122),(R Z1355 u122 122)⟩,⟨(R u48 Z2048 48),Z5870,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2939 113),Z6779,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z657,Z4828,Z7578,Z657⟩,⟨(R Z1490 u21 21),Z5304,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u99 Z2235 99),Z6108,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3163,Z6925,Z3163,Z3163⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3443,Z7087,(R u1 Z99 1)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4979,(R Z7852 u122 122),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1656 96),Z5548,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2404 48),(R Z6392 u122 122),(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨(R Z321 u5 5),Z3661,Z7327,(R Z321 u5 5)⟩,⟨(R u32 Z1210 32),Z5091,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1934,Z5743,Z1934,Z1934⟩,⟨(R u116 (R Z2677 u115 115) 116),Z6650,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨Z519,Z3870,(R Z7465 u122 122),Z519⟩,⟨Z1388,Z5225,Z1388,Z1388⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5960,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3009,Z6804,Z3009,Z3009⟩⟩,⟨⟨(R u74 Z703 74),Z4874,Z7610,(R u74 Z703 74)⟩,⟨(R u32 Z1520 32),Z5337,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2274 112),Z6152,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3224,Z6949,Z3224,Z3224⟩⟩⟩,⟨⟨⟨Z158,Z3495,Z7121,Z158⟩,⟨(R u116 Z1028 116),Z5002,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1753,Z5623,Z1753,Z1753⟩,⟨(R u112 Z2437 112),Z6432,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z366,Z3703,Z7361,Z366⟩,⟨Z1255,Z5137,Z1255,Z1255⟩,⟨Z1968,Z5799,Z1968,Z1968⟩,⟨Z2776,Z6717,Z2776,Z2776⟩⟩,⟨⟨Z548,Z4733,Z7496,Z548⟩,⟨Z1411,Z5256,Z1411,Z1411⟩,⟨Z2153,(R Z6020 u122 122),Z2153,Z2153⟩,⟨(R Z3049 u115 115),Z6841,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z743,Z4921,Z7696,Z743⟩,⟨(R u96 Z1558 96),Z5363,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2312,Z6252,Z2312,Z2312⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6985,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z247,Z3534,(R Z7155 u122 122),Z247⟩,⟨(R Z1116 u21 21),Z5027,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R (R Z1839 u35 35) u52 52),Z5667,(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨(R u112 Z2477 112),Z6528,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3762,Z7398,(R u74 (R u65 Z441 65) 74)⟩,⟨(R Z1306 u81 81),Z5158,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u119 Z2006 119),Z5837,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),Z6741,(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨Z618,Z4763,Z7530,Z618⟩,⟨(R u96 Z1450 96),Z5272,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2202,Z6060,Z2202,Z2202⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z6881 u122 122),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4937,Z7743,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1600 96),Z5397,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2340,Z6295,Z2340,Z2340⟩,⟨Z3333,(R Z7019 u122 122),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3397,Z7069,(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z932 u81 81),Z4966,(R Z7815 u122 122),(R Z932 u81 81)⟩,⟨(R u96 Z1644 96),Z5501,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2376 112),Z6348,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨(R Z295 u69 69),Z3619,Z7309,(R Z295 u69 69)⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5065,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5711,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2665 116),Z6622,(R u116 Z2665 116),(R u116 Z2665 116)⟩⟩,⟨⟨(R u74 Z503 74),Z3848,Z7439,(R u74 Z503 74)⟩,⟨Z1368,Z5198,Z1368,Z1368⟩,⟨(R u112 Z2064 112),Z5883,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2962,Z6786,Z2962,Z2962⟩⟩,⟨⟨(R Z668 u69 69),Z4839,(R Z7585 u122 122),(R Z668 u69 69)⟩,⟨(R u85 Z1500 85),Z5308,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2247 48),Z6118,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3175,Z6932,Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z146,Z3449,Z7093,Z146⟩,⟨Z1001,Z4989,Z1001,Z1001⟩,⟨Z1723,Z5589,Z1723,Z1723⟩,⟨(R u48 Z2409 48),Z6400,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z336,Z3668,Z7343,Z336⟩,⟨(R u32 Z1218 32),Z5100,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1946,Z5748,Z1946,Z1946⟩,⟨Z2748,Z6684,Z2748,Z2748⟩⟩,⟨⟨Z529,Z3874,Z7472,Z529⟩,⟨Z1397,Z5232,Z1397,Z1397⟩,⟨Z2121,Z5974,Z2121,Z2121⟩,⟨(R u51 Z3019 51),Z6810,(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨(R u74 Z715 74),Z4900,Z7616,(R u74 Z715 74)⟩,⟨(R u32 Z1530 32),Z5345,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2281 112),Z6164,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3235 u55 55),(R Z6956 u122 122),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨Z164,Z3501,Z7127,Z164⟩,⟨(R u116 Z1035 116),Z5007,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R Z1759 u97 97),Z5643,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2461 48),Z6446,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z379,Z3710,Z7375,Z379⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5141,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z1972,Z5806,Z1972,Z1972⟩,⟨Z2780,Z6723,Z2780,Z2780⟩⟩,⟨⟨(R Z559 u67 67),Z4740,Z7512,(R Z559 u67 67)⟩,⟨(R u32 Z1418 32),Z5260,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R Z2162 u10 10),Z6028,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3055,Z6847,Z3055,Z3055⟩⟩,⟨⟨Z761,Z4925,Z7710,Z761⟩,⟨Z1572,Z5368,Z1572,Z1572⟩,⟨Z2318,Z6264,Z2318,Z2318⟩,⟨Z3318,Z6991,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z262,Z3557,Z7165,Z262⟩,⟨(R u85 Z1122 85),Z5033,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u99 Z1846 99),Z5674,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u112 Z2481 112),Z6540,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u65 Z449 65),Z3810,Z7404,(R u65 Z449 65)⟩,⟨Z1312,Z5164,Z1312,Z1312⟩,⟨(R u99 Z2016 99),Z5843,(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨(R Z2864 u55 55),Z6747,(R Z2864 u55 55),(R Z2864 u55 55)⟩⟩,⟨⟨Z634,Z4773,Z7544,Z634⟩,⟨(R u96 Z1457 96),Z5279,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2212,Z6072,Z2212,Z2212⟩,⟨Z3132,Z6887,Z3132,Z3132⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4941,Z7749,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1604 96),Z5417,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2344,Z6306,Z2344,Z2344⟩,⟨Z3341,Z7029,Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3375,Z7054,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R (R Z906 u17 17) u50 50),Z4946,Z7761,(R (R Z906 u17 17) u50 50)⟩,⟨Z1624,Z5464,Z1624,Z1624⟩,⟨(R u48 Z2349 48),Z6322,(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨(R Z270 u5 5),Z3566,Z7293,(R Z270 u5 5)⟩,⟨(R u85 Z1128 85),Z5046,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u116 (R u99 Z1852 99) 116),Z5682,(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,⟨(R u112 Z2487 112),(R Z6558 u122 122),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R u74 Z489 74),Z3823,Z7412,(R u74 Z489 74)⟩,⟨(R Z1330 u10 10),Z5183,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2035 48),Z5859,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u119 (R u116 Z2872 116) 119),Z6769,(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨Z645,Z4780,Z7551,Z645⟩,⟨Z1476,Z5288,Z1476,Z1476⟩,⟨(R u99 Z2226 99),(R Z6090 u122 122),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3150,Z6894,Z3150,Z3150⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3427,Z7077,(R u65 Z68 65)⟩,⟨(R u51 Z946 51),Z4971,Z7826,(R u51 Z946 51)⟩,⟨(R u96 Z1649 96),Z5540,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2387 112),Z6362,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨Z300,Z3637,(R Z7317 u122 122),Z300⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5071,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨Z1924,Z5720,Z1924,Z1924⟩,⟨(R u116 Z2670 116),Z6628,(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨(R u74 Z508 74),Z3861,Z7446,(R u74 Z508 74)⟩,⟨Z1376,Z5203,Z1376,Z1376⟩,⟨(R u112 Z2073 112),(R Z5942 u122 122),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z2971 u50 50) u57 57),Z6793,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z681,Z4849,Z7592,Z681⟩,⟨(R u85 Z1507 85),Z5317,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u48 Z2255 48),Z6137,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3205 u122 122),Z6939,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩⟩,⟨⟨⟨Z151,Z3456,Z7100,Z151⟩,⟨Z1018,Z4995,Z1018,Z1018⟩,⟨(R (R Z1735 u33 33) u50 50),Z5606,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2430 112),Z6411,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨(R Z351 u67 67),Z3677,Z7351,(R Z351 u67 67)⟩,⟨(R u96 Z1235 96),Z5122,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1957,Z5776,Z1957,Z1957⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6705 u122 122),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R Z536 u9 9),Z3879,(R Z7486 u122 122),(R Z536 u9 9)⟩,⟨Z1403,Z5245,Z1403,Z1403⟩,⟨(R Z2135 u97 97),Z5992,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3032,Z6817,Z3032,Z3032⟩⟩,⟨⟨Z736,Z4910,(R Z7630 u122 122),Z736⟩,⟨(R u32 Z1535 32),Z5353,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2300,Z6238,Z2300,Z2300⟩,⟨Z3260,Z6963,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z186,Z3514,Z7135,Z186⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5016,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u99 Z1796 99),Z5653,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u48 Z2468 48),Z6502,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z401,Z3733,Z7382,Z401⟩,⟨Z1293,Z5146,Z1293,Z1293⟩,⟨Z1977,Z5811,Z1977,Z1977⟩,⟨(R Z2785 u117 117),Z6730,(R Z2785 u117 117),(R Z2785 u117 117)⟩⟩,⟨⟨Z565,Z4752,Z7520,Z565⟩,⟨(R u32 Z1430 32),Z5265,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u74 Z2171 74),Z6043,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u116 Z3086 116),Z6864,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z773,Z4930,Z7717,Z773⟩,⟨(R u32 Z1577 32),Z5377,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2331,(R Z6282 u122 122),Z2331,Z2331⟩,⟨Z3323,Z7000,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3385,Z7060,(R u1 Z36 1)⟩,⟨Z921,Z4950,Z7798,Z921⟩,⟨(R u32 Z1632 32),Z5474,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2359 48),Z6332,(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨Z288,Z3595,Z7299,Z288⟩,⟨Z1138,Z5057,Z1138,Z1138⟩,⟨(R u116 Z1860 116),Z5695,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 (R u113 Z2551 113) 116),Z6568,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨(R u74 Z496 74),Z3829,Z7418,(R u74 Z496 74)⟩,⟨(R u74 Z1341 74),Z5189,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u48 Z2044 48),Z5864,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u113 Z2934 113),(R Z6776 u122 122),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z651,Z4803,(R Z7564 u122 122),Z651⟩,⟨Z1485,Z5293,Z1485,Z1485⟩,⟨Z2231,Z6098,Z2231,Z2231⟩,⟨(R Z3156 u117 117),Z6919,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3436,Z7082,(R u1 Z89 1)⟩,⟨Z967,Z4976,(R Z7846 u122 122),Z967⟩,⟨(R u96 Z1653 96),Z5544,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2401,Z6376,Z2401,Z2401⟩⟩,⟨⟨Z309,Z3656,Z7322,Z309⟩,⟨(R u119 Z1193 119),Z5078,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1930,Z5732,Z1930,Z1930⟩,⟨(R u116 Z2674 116),(R Z6644 u122 122),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z512,Z3866,Z7452,Z512⟩,⟨Z1381,Z5213,Z1381,Z1381⟩,⟨Z2084,Z5954,Z2084,Z2084⟩,⟨Z3006,Z6799,Z3006,Z3006⟩⟩,⟨⟨Z695,Z4869,Z7605,Z695⟩,⟨(R u85 Z1512 85),Z5330,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2266,Z6142,Z2266,Z2266⟩,⟨(R Z3210 u122 122),Z6945,(R Z3210 u122 122),(R Z3210 u122 122)⟩⟩⟩,⟨⟨⟨Z155,Z3489,Z7106,Z155⟩,⟨Z1023,Z4999,Z1023,Z1023⟩,⟨Z1750,Z5619,Z1750,Z1750⟩,⟨(R u112 Z2434 112),Z6422,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z357,Z3697,Z7357,Z357⟩,⟨(R u96 Z1245 96),Z5129,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1963,Z5796,Z1963,Z1963⟩,⟨Z2773,Z6713,Z2773,Z2773⟩⟩,⟨⟨Z542,Z3884,Z7491,Z542⟩,⟨Z1408,Z5253,Z1408,Z1408⟩,⟨Z2141,Z6010,Z2141,Z2141⟩,⟨Z3044,Z6834,Z3044,Z3044⟩⟩,⟨⟨Z740,Z4915,Z7692,Z740⟩,⟨(R u96 Z1549 96),Z5358,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2306,Z6243,Z2306,Z2306⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6970,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3530,Z7150,(R Z190 u67 67)⟩,⟨Z1108,Z5020,Z1108,Z1108⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),Z5662,(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,⟨(R u112 Z2474 112),Z6516,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3759,(R Z7395 u122 122),(R u74 (R u65 Z434 65) 74)⟩,⟨(R Z1302 u81 81),Z5152,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R Z1999 u35 35),Z5815,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨(R u119 Z2833 119),Z6737,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨(R Z591 u10 10),Z4758,Z7526,(R Z591 u10 10)⟩,⟨(R u96 Z1444 96),Z5269,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2189,Z6050,Z2189,Z2189⟩,⟨Z3109,(R Z6875 u122 122),Z3109,Z3109⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4934,(R Z7730 u122 122),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1581 32),Z5389,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2337,Z6290,Z2337,Z2337⟩,⟨Z3327,Z7014,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3393,Z7066,(R u1 Z42 1)⟩,⟨Z926,Z4957,(R Z7809 u122 122),Z926⟩,⟨(R u32 Z1640 32),Z5480,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2363 48),Z6343,(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨Z292,Z3616,Z7305,Z292⟩,⟨(R Z1169 u21 21),Z5062,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R (R Z1893 u5 5) u33 33),Z5706,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u113 Z2558 113),Z6612,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u74 Z500 74),Z3842,Z7434,(R u74 Z500 74)⟩,⟨Z1360,Z5195,Z1360,Z1360⟩,⟨(R u48 Z2050 48),Z5871,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z2942 u122 122),Z6780,(R Z2942 u122 122),(R Z2942 u122 122)⟩⟩,⟨⟨Z663,Z4829,Z7580,Z663⟩,⟨(R u85 Z1497 85),Z5305,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨Z2238,Z6110,Z2238,Z2238⟩,⟨Z3164,Z6927,Z3164,Z3164⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3445,Z7088,(R u1 Z100 1)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4981,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1657 96),Z5561,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2405 48),Z6394,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨(R Z322 u5 5),Z3663,(R Z7329 u122 122),(R Z322 u5 5)⟩,⟨(R u32 Z1212 32),Z5092,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1937,Z5744,Z1937,Z1937⟩,⟨(R u116 (R Z2678 u115 115) 116),Z6652,(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨Z520,Z3871,Z7466,Z520⟩,⟨Z1389,Z5227,Z1389,Z1389⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5966,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u51 Z3016 51),Z6805,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨(R u74 Z704 74),Z4875,Z7611,(R u74 Z704 74)⟩,⟨(R u32 Z1521 32),Z5340,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2275 112),(R Z6158 u122 122),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3232 u55 55),Z6951,(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩⟩,⟨⟨⟨Z159,Z3496,Z7123,Z159⟩,⟨Z1029,Z5003,Z1029,Z1029⟩,⟨Z1755,Z5624,Z1755,Z1755⟩,⟨(R u48 Z2456 48),(R Z6440 u122 122),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z372,Z3704,Z7370,Z372⟩,⟨(R (R Z1275 u9 9) u17 17),Z5138,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z1969,Z5800,Z1969,Z1969⟩,⟨Z2777,Z6718,Z2777,Z2777⟩⟩,⟨⟨Z551,Z4734,(R Z7498 u122 122),Z551⟩,⟨Z1412,Z5257,Z1412,Z1412⟩,⟨(R Z2158 u10 10),Z6022,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R Z3050 u115 115),Z6843,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z747,Z4922,Z7705,Z747⟩,⟨(R u96 Z1559 96),Z5365,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2313,Z6254,Z2313,Z2313⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6987,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z258,Z3536,Z7156,Z258⟩,⟨(R Z1119 u21 21),Z5029,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R (R Z1843 u35 35) u52 52),Z5669,(R (R Z1843 u35 35) u52 52),(R (R Z1843 u35 35) u52 52)⟩,⟨(R u112 Z2478 112),Z6530,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R u65 Z443 65),Z3763,Z7400,(R u65 Z443 65)⟩,⟨Z1307,Z5160,Z1307,Z1307⟩,⟨(R u119 (R u99 Z2009 99) 119),Z5838,(R u119 (R u99 Z2009 99) 119),(R u119 (R u99 Z2009 99) 119)⟩,⟨(R u119 (R Z2838 u115 115) 119),Z6743,(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z621,Z4768,Z7539,Z621⟩,⟨(R u96 Z1451 96),Z5274,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2205,Z6062,Z2205,Z2205⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z6882 u122 122),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4938,(R Z7745 u122 122),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1601 96),Z5403,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2341,Z6296,Z2341,Z2341⟩,⟨Z3335,Z7020,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3399,Z7071,(R u65 Z64 65)⟩,⟨(R Z933 u81 81),Z4967,(R Z7816 u122 122),(R Z933 u81 81)⟩,⟨(R u96 Z1645 96),Z5505,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2377 112),Z6350,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨(R Z296 u69 69),Z3620,Z7310,(R Z296 u69 69)⟩,⟨(R u119 Z1181 119),Z5067,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1899,Z5712,Z1899,Z1899⟩,⟨(R u116 Z2666 116),Z6624,(R u116 Z2666 116),(R u116 Z2666 116)⟩⟩,⟨⟨(R u74 Z504 74),Z3854,(R Z7441 u122 122),(R u74 Z504 74)⟩,⟨Z1371,Z5199,Z1371,Z1371⟩,⟨(R u112 Z2065 112),Z5891,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2965,Z6788,Z2965,Z2965⟩⟩,⟨⟨(R Z669 u69 69),Z4840,Z7586,(R Z669 u69 69)⟩,⟨(R u85 Z1501 85),Z5309,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u48 Z2248 48),Z6120,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3176,Z6933,Z3176,Z3176⟩⟩⟩,⟨⟨⟨Z147,Z3451,Z7094,Z147⟩,⟨(R Z1014 u52 52),Z4991,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1725,Z5594,Z1725,Z1725⟩,⟨(R u48 Z2410 48),Z6406,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z346,Z3670,Z7345,Z346⟩,⟨(R u32 Z1219 32),Z5103,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1948,Z5749,Z1948,Z1948⟩,⟨Z2749,Z6686,Z2749,Z2749⟩⟩,⟨⟨Z531,Z3875,Z7473,Z531⟩,⟨Z1398,Z5233,Z1398,Z1398⟩,⟨Z2125,Z5978,Z2125,Z2125⟩,⟨Z3026,Z6811,Z3026,Z3026⟩⟩,⟨⟨(R u74 Z716 74),Z4903,Z7617,(R u74 Z716 74)⟩,⟨(R u32 Z1531 32),Z5346,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2285 112),Z6166,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3236 u55 55),Z6957,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨Z165,Z3503,Z7129,Z165⟩,⟨Z1036,Z5010,Z1036,Z1036⟩,⟨(R Z1760 u97 97),Z5645,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u48 Z2462 48),Z6448,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z380,Z3716,Z7376,Z380⟩,⟨Z1281,Z5142,Z1281,Z1281⟩,⟨Z1973,Z5807,Z1973,Z1973⟩,⟨(R Z2781 u117 117),Z6724,(R Z2781 u117 117),(R Z2781 u117 117)⟩⟩,⟨⟨(R Z560 u67 67),Z4741,Z7514,(R Z560 u67 67)⟩,⟨(R u32 Z1419 32),Z5261,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2164,Z6030,Z2164,Z2164⟩,⟨Z3056,Z6856,Z3056,Z3056⟩⟩,⟨⟨Z765,Z4926,Z7711,Z765⟩,⟨(R u32 Z1573 32),Z5373,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2319,Z6266,Z2319,Z2319⟩,⟨Z3319,Z6993,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z263,Z3559,Z7166,Z263⟩,⟨(R u85 Z1124 85),Z5034,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u116 (R u99 Z1847 99) 116),Z5675,(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨(R u112 Z2482 112),Z6542,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u65 Z450 65),Z3813,Z7406,(R u65 Z450 65)⟩,⟨Z1314,Z5167,Z1314,Z1314⟩,⟨(R u119 Z2019 119),Z5845,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R (R Z2865 u52 52) u55 55),Z6764,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4774,Z7545,(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1458 96),Z5280,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2214 u35 35),Z6074,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3137,Z6888,Z3137,Z3137⟩⟩,⟨⟨Z883,Z4942,(R Z7751 u122 122),Z883⟩,⟨(R u96 Z1605 96),Z5434,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2345,Z6310,Z2345,Z2345⟩,⟨Z3351,Z7030,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3378,Z7055,(R u65 Z21 65)⟩,⟨(R (R Z907 u17 17) u50 50),Z4947,(R Z7766 u122 122),(R (R Z907 u17 17) u50 50)⟩,⟨(R u32 Z1627 32),Z5466,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2350 48),Z6324,(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨(R Z272 u5 5),Z3572,Z7294,(R Z272 u5 5)⟩,⟨(R u85 Z1129 85),Z5049,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u99 Z1853 99),Z5688,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u113 Z2508 113),(R Z6560 u122 122),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u74 Z491 74),Z3826,Z7413,(R u74 Z491 74)⟩,⟨(R Z1333 u10 10),Z5184,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2038 48),Z5860,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u116 Z2878 116),Z6771,(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨Z647,Z4782,(R Z7558 u122 122),Z647⟩,⟨Z1478,Z5289,Z1478,Z1478⟩,⟨Z2228,(R Z6092 u122 122),Z2228,Z2228⟩,⟨(R Z3152 u117 117),Z6896,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3432,(R Z7079 u122 122),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u51 Z954 51),Z4972,(R Z7830 u122 122),(R u51 Z954 51)⟩,⟨(R u96 Z1650 96),Z5541,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2388 112),Z6364,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨Z305,Z3639,Z7318,Z305⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5072,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨Z1925,Z5723,Z1925,Z1925⟩,⟨(R u116 Z2671 116),Z6636,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨(R u74 Z509 74),Z3862,Z7448,(R u74 Z509 74)⟩,⟨Z1377,Z5205,Z1377,Z1377⟩,⟨(R u112 Z2074 112),Z5946,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2999,Z6795,Z2999,Z2999⟩⟩,⟨⟨(R Z692 u10 10),Z4850,(R Z7594 u122 122),(R Z692 u10 10)⟩,⟨(R u85 Z1509 85),Z5319,(R u85 Z1509 85),(R u85 Z1509 85)⟩,⟨(R u48 Z2259 48),Z6138,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3206 u122 122),Z6941,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩⟩,⟨⟨⟨Z152,Z3460,Z7102,Z152⟩,⟨(R u116 Z1019 116),Z4996,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5610,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2431 112),Z6412,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3680,Z7352,(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1238 96),Z5125,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z1958,Z5785,Z1958,Z1958⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6707 u122 122),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R Z538 u9 9),Z3880,(R Z7487 u122 122),(R Z538 u9 9)⟩,⟨Z1404,Z5247,Z1404,Z1404⟩,⟨Z2136,Z5998,Z2136,Z2136⟩,⟨Z3035,Z6829,Z3035,Z3035⟩⟩,⟨⟨Z737,Z4911,(R Z7631 u122 122),Z737⟩,⟨(R u96 Z1546 96),Z5355,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2301,Z6240,Z2301,Z2301⟩,⟨Z3264,Z6964,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z187,Z3515,Z7145,Z187⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5017,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),Z5657,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨(R u48 Z2471 48),Z6504,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z403,Z3735,(R Z7389 u122 122),Z403⟩,⟨Z1296,Z5147,Z1296,Z1296⟩,⟨Z1981,Z5812,Z1981,Z1981⟩,⟨(R u119 Z2821 119),Z6732,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R Z586 u10 10),Z4755,Z7521,(R Z586 u10 10)⟩,⟨(R u32 Z1431 32),Z5266,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2177 74),Z6044,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R Z3101 u122 122),(R Z6866 u122 122),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨Z774,Z4931,(R Z7724 u122 122),Z774⟩,⟨(R u32 Z1578 32),Z5379,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2332,(R Z6283 u122 122),Z2332,Z2332⟩,⟨Z3324,Z7009,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3386,Z7061,(R u1 Z38 1)⟩,⟨Z922,Z4951,(R Z7800 u122 122),Z922⟩,⟨(R u32 Z1633 32),Z5476,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2360 48),(R Z6338 u122 122),(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨Z289,Z3613,Z7300,Z289⟩,⟨Z1140,Z5058,Z1140,Z1140⟩,⟨Z1871,Z5700,Z1871,Z1871⟩,⟨(R u116 (R u113 Z2552 113) 116),Z6602,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨(R u74 Z497 74),Z3830,(R Z7420 u122 122),(R u74 Z497 74)⟩,⟨(R u74 Z1347 74),Z5192,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u48 Z2045 48),Z5865,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2936 113),Z6777,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z654,Z4808,(R Z7565 u122 122),Z654⟩,⟨(R Z1488 u21 21),Z5298,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u99 Z2232 99),Z6100,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R Z3157 u117 117),Z6922,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3437,Z7084,(R u1 Z90 1)⟩,⟨(R (R Z984 u81 81) u115 115),Z4977,(R Z7847 u122 122),(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1654 96),Z5545,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2402 48),Z6382,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z310,Z3658,Z7324,Z310⟩,⟨(R u32 Z1203 32),Z5080,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1931,Z5733,Z1931,Z1931⟩,⟨(R u116 (R Z2675 u115 115) 116),Z6646,(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨Z517,Z3868,Z7461,Z517⟩,⟨Z1383,Z5217,Z1383,Z1383⟩,⟨(R (R Z2105 u9 9) u33 33),Z5956,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u51 Z3007 51),Z6801,(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨(R Z697 u10 10),Z4870,Z7607,(R Z697 u10 10)⟩,⟨Z1515,Z5332,Z1515,Z1515⟩,⟨(R u112 Z2269 112),Z6144,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3211,Z6946,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z156,Z3491,Z7118,Z156⟩,⟨(R u116 Z1024 116),Z5000,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1751,Z5621,Z1751,Z1751⟩,⟨(R u112 Z2435 112),Z6424,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z359,Z3699,(R Z7359 u122 122),Z359⟩,⟨(R u96 Z1247 96),Z5132,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1966,Z5797,Z1966,Z1966⟩,⟨Z2774,Z6715,Z2774,Z2774⟩⟩,⟨⟨Z544,Z3885,Z7493,Z544⟩,⟨Z1409,Z5254,Z1409,Z1409⟩,⟨Z2142,Z6012,Z2142,Z2142⟩,⟨(R Z3046 u115 115),Z6837,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z741,Z4916,(R Z7694 u122 122),Z741⟩,⟨(R u96 Z1556 96),Z5360,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2307,Z6244,Z2307,Z2307⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6982,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3531,Z7151,(R Z191 u67 67)⟩,⟨Z1113,Z5022,Z1113,Z1113⟩,⟨Z1818,Z5665,Z1818,Z1818⟩,⟨(R u112 Z2475 112),(R Z6522 u122 122),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3760,(R Z7396 u122 122),(R u74 (R u65 Z437 65) 74)⟩,⟨(R Z1304 u81 81),Z5154,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R (R Z2002 u35 35) u55 55),Z5816,(R (R Z2002 u35 35) u55 55),(R (R Z2002 u35 35) u55 55)⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),Z6738,(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩⟩,⟨⟨(R u74 Z593 74),Z4759,(R Z7528 u122 122),(R u74 Z593 74)⟩,⟨(R u96 Z1445 96),Z5270,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2193,Z6052,Z2193,Z2193⟩,⟨Z3115,Z6876,Z3115,Z3115⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4935,Z7732,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1582 32),Z5390,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2338,Z6292,Z2338,Z2338⟩,⟨Z3328,Z7015,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3394,Z7067,(R u1 Z45 1)⟩,⟨Z927,Z4958,Z7810,Z927⟩,⟨(R u32 Z1642 32),Z5489,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2364 48),Z6344,(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨Z293,Z3617,Z7306,Z293⟩,⟨(R (R Z1172 u21 21) u55 55),Z5063,(R (R Z1172 u21 21) u55 55),(R (R Z1172 u21 21) u55 55)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5707,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z6618 u122 122),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨(R u74 Z501 74),Z3845,Z7436,(R u74 Z501 74)⟩,⟨Z1362,Z5196,Z1362,Z1362⟩,⟨(R u112 Z2058 112),Z5872,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2958,Z6783,Z2958,Z2958⟩⟩,⟨⟨(R Z665 u69 69),Z4833,Z7581,(R Z665 u69 69)⟩,⟨Z1498,Z5306,Z1498,Z1498⟩,⟨Z2242,Z6114,Z2242,Z2242⟩,⟨Z3166,(R Z6929 u122 122),Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3446,Z7090,(R u1 Z102 1)⟩,⟨Z989,Z4983,Z989,Z989⟩,⟨(R u96 Z1658 96),Z5586,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2407 48),Z6396,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨(R Z323 u5 5),Z3665,Z7330,(R Z323 u5 5)⟩,⟨(R u32 Z1215 32),Z5093,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1942,Z5745,Z1942,Z1942⟩,⟨(R u116 (R Z2679 u115 115) 116),(R Z6678 u122 122),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨Z521,Z3872,Z7469,Z521⟩,⟨Z1390,Z5230,Z1390,Z1390⟩,⟨Z2110,Z5968,Z2110,Z2110⟩,⟨(R u51 Z3017 51),Z6807,(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z706,Z4878,Z7613,Z706⟩,⟨(R u32 Z1522 32),Z5342,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2279 112),(R Z6160 u122 122),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3233 u55 55),Z6952,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩⟩,⟨⟨⟨Z160,Z3498,(R Z7125 u122 122),Z160⟩,⟨(R u116 Z1030 116),Z5004,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1756,Z5632,Z1756,Z1756⟩,⟨(R u48 Z2457 48),Z6442,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z377,Z3706,Z7372,Z377⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5139,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z1970,Z5801,Z1970,Z1970⟩,⟨Z2778,Z6720,Z2778,Z2778⟩⟩,⟨⟨Z554,Z4735,Z7499,Z554⟩,⟨Z1413,Z5258,Z1413,Z1413⟩,⟨(R Z2159 u10 10),Z6024,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z3051 u115 115),(R Z6845 u122 122),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z748,Z4923,Z7707,Z748⟩,⟨(R u96 Z1560 96),Z5366,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2314,Z6256,Z2314,Z2314⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z6989 u122 122),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z260,Z3553,Z7157,Z260⟩,⟨(R Z1120 u21 21),Z5030,(R Z1120 u21 21),(R Z1120 u21 21)⟩,⟨(R Z1844 u52 52),Z5671,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2479 112),Z6532,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨(R u65 Z446 65),Z3764,Z7401,(R u65 Z446 65)⟩,⟨Z1309,Z5161,Z1309,Z1309⟩,⟨(R u99 Z2014 99),Z5840,(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),(R Z6745 u122 122),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨Z622,Z4769,Z7541,Z622⟩,⟨(R u96 Z1452 96),Z5275,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2208,Z6064,Z2208,Z2208⟩,⟨(R (R Z3130 u53 53) u57 57),Z6883,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4939,Z7746,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1602 96),Z5405,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2342,Z6298,Z2342,Z2342⟩,⟨Z3337,Z7021,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3422,Z7072,(R u65 Z65 65)⟩,⟨(R Z934 u81 81),Z4968,Z7817,(R Z934 u81 81)⟩,⟨(R u96 Z1646 96),Z5508,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2378 112),Z6352,(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨(R Z297 u69 69),Z3632,Z7312,(R Z297 u69 69)⟩,⟨(R u85 Z1185 85),Z5068,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5714,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u116 Z2667 116),Z6625,(R u116 Z2667 116),(R u116 Z2667 116)⟩⟩,⟨⟨(R u74 Z505 74),Z3858,Z7442,(R u74 Z505 74)⟩,⟨Z1372,Z5200,Z1372,Z1372⟩,⟨(R u112 Z2067 112),Z5895,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6790 u122 122),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R Z670 u69 69),Z4843,Z7587,(R Z670 u69 69)⟩,⟨(R u85 Z1503 85),Z5310,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u48 Z2249 48),Z6126,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3181,Z6935,Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z148,Z3452,Z7096,Z148⟩,⟨(R Z1015 u52 52),Z4992,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1730,Z5596,Z1730,Z1730⟩,⟨(R u48 Z2411 48),Z6408,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z3671,Z7346,(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1221 32),Z5104,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1950,Z5750,Z1950,Z1950⟩,⟨Z2750,Z6688,Z2750,Z2750⟩⟩,⟨⟨(R Z533 u9 9),Z3876,(R Z7480 u122 122),(R Z533 u9 9)⟩,⟨Z1400,Z5236,Z1400,Z1400⟩,⟨(R Z2131 u97 97),Z5980,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z3028,Z6813,Z3028,Z3028⟩⟩,⟨⟨Z721,Z4904,(R Z7624 u122 122),Z721⟩,⟨(R u32 Z1532 32),Z5347,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2286 112),Z6168,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u119 Z3248 119),Z6958,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩⟩,⟨⟨⟨Z180,Z3505,Z7130,Z180⟩,⟨(R u85 Z1070 85),Z5013,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R Z1761 u97 97),Z5649,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u48 Z2463 48),Z6493,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z392,Z3719,Z7378,Z392⟩,⟨Z1284,Z5143,Z1284,Z1284⟩,⟨Z1974,Z5808,Z1974,Z1974⟩,⟨(R Z2782 u117 117),Z6726,(R Z2782 u117 117),(R Z2782 u117 117)⟩⟩,⟨⟨(R Z562 u67 67),Z4742,Z7515,(R Z562 u67 67)⟩,⟨(R u32 Z1420 32),Z5262,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u74 Z2166 74),Z6032,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3075,(R Z6860 u122 122),Z3075,Z3075⟩⟩,⟨⟨Z767,Z4927,Z7713,Z767⟩,⟨(R u32 Z1574 32),Z5374,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2327,Z6274,Z2327,Z2327⟩,⟨Z3320,Z6994,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z265,Z3560,(R Z7170 u122 122),Z265⟩,⟨(R u85 Z1125 85),Z5035,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u99 Z1848 99),Z5677,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u112 Z2483 112),Z6544,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R u65 Z452 65),Z3814,(R Z7408 u122 122),(R u65 Z452 65)⟩,⟨Z1316,Z5172,Z1316,Z1316⟩,⟨(R u119 (R u99 Z2020 99) 119),Z5849,(R u119 (R u99 Z2020 99) 119),(R u119 (R u99 Z2020 99) 119)⟩,⟨(R Z2866 u52 52),Z6765,(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4775,Z7547,(R (R Z640 u5 5) u9 9)⟩,⟨Z1463,Z5283,Z1463,Z1463⟩,⟨(R u99 Z2217 99),Z6076,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3138,Z6890,Z3138,Z3138⟩⟩,⟨⟨Z894,Z4943,Z7752,Z894⟩,⟨(R u96 Z1606 96),Z5453,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2346,Z6312,Z2346,Z2346⟩,⟨Z3352,(R Z7034 u122 122),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z3382,Z7057,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨(R (R Z908 u17 17) u50 50),Z4948,(R Z7767 u122 122),(R (R Z908 u17 17) u50 50)⟩,⟨(R u32 Z1628 32),Z5467,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2351 48),Z6329,(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨Z285,Z3579,Z7296,Z285⟩,⟨(R u85 Z1130 85),Z5053,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u116 (R u99 Z1854 99) 116),Z5692,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),Z6564,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u117 117)⟩⟩,⟨⟨(R u74 Z492 74),Z3827,Z7415,(R u74 Z492 74)⟩,⟨(R u74 Z1336 74),Z5185,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u48 Z2039 48),Z5862,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2930 113),Z6772,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z648,Z4787,Z7559,Z648⟩,⟨Z1479,Z5290,Z1479,Z1479⟩,⟨(R u99 Z2229 99),Z6094,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R Z3153 u117 117),(R Z6898 u122 122),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3433,Z7080,(R u74 (R u65 Z70 65) 74)⟩,⟨(R u51 Z956 51),Z4973,(R Z7831 u122 122),(R u51 Z956 51)⟩,⟨(R u96 Z1651 96),Z5542,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2389 112),Z6370,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z306,Z3641,Z7319,Z306⟩,⟨Z1191,Z5074,Z1191,Z1191⟩,⟨Z1927,Z5724,Z1927,Z1927⟩,⟨(R u116 Z2672 116),(R Z6642 u122 122),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨(R u74 Z510 74),Z3863,(R Z7450 u122 122),(R u74 Z510 74)⟩,⟨Z1379,Z5211,Z1379,Z1379⟩,⟨(R u112 Z2076 112),Z5950,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u51 Z3004 51),Z6796,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨(R Z693 u10 10),Z4854,Z7595,(R Z693 u10 10)⟩,⟨(R u85 Z1510 85),Z5327,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨(R u48 Z2260 48),Z6139,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3207 u122 122),(R Z6943 u122 122),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩⟩,⟨⟨⟨Z153,Z3465,(R Z7104 u122 122),Z153⟩,⟨Z1021,Z4997,Z1021,Z1021⟩,⟨(R (R Z1737 u33 33) u50 50),Z5611,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2432 112),Z6418,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z353,Z3684,Z7354,Z353⟩,⟨(R u96 Z1241 96),Z5127,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1959,Z5787,Z1959,Z1959⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z6708 u122 122),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z539,Z3881,Z7488,Z539⟩,⟨Z1406,Z5248,Z1406,Z1406⟩,⟨Z2138,Z6002,Z2138,Z2138⟩,⟨Z3038,Z6831,Z3038,Z3038⟩⟩,⟨⟨Z738,Z4912,Z7689,Z738⟩,⟨(R u96 Z1547 96),Z5356,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2302,Z6241,Z2302,Z2302⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6966,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3527,Z7147,(R Z188 u67 67)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5018,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z5658,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,⟨(R u112 Z2472 112),Z6506,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z404,Z3756,Z7390,Z404⟩,⟨Z1299,Z5148,Z1299,Z1299⟩,⟨Z1992,Z5813,Z1992,Z1992⟩,⟨(R u119 Z2822 119),Z6734,(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨(R Z588 u10 10),Z4756,Z7523,(R Z588 u10 10)⟩,⟨(R u32 Z1432 32),Z5267,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u74 Z2180 74),Z6046,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3105,Z6867,Z3105,Z3105⟩⟩,⟨⟨Z775,Z4932,Z7725,Z775⟩,⟨(R u32 Z1579 32),Z5380,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2333,(R Z6284 u122 122),Z2333,Z2333⟩,⟨Z3325,Z7011,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3390,Z7063,(R u1 Z39 1)⟩,⟨Z923,Z4952,Z7801,Z923⟩,⟨(R u32 Z1635 32),Z5478,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2361 48),(R Z6340 u122 122),(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨Z290,Z3614,Z7302,Z290⟩,⟨Z1147,Z5059,Z1147,Z1147⟩,⟨Z1873,Z5701,Z1873,Z1873⟩,⟨(R u113 Z2554 113),Z6604,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u74 Z498 74),Z3831,Z7421,(R u74 Z498 74)⟩,⟨(R u74 Z1350 74),Z5193,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u48 Z2047 48),Z5866,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2937 113),Z6778,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z656,Z4821,Z7566,Z656⟩,⟨Z1489,Z5303,Z1489,Z1489⟩,⟨(R u99 Z2233 99),Z6106,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3158,Z6924,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3439,Z7085,(R u1 Z91 1)⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4978,Z7848,(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1655 96),Z5546,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2403 48),Z6384,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z320,Z3660,Z7325,Z320⟩,⟨(R u32 Z1209 32),Z5083,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1932,Z5738,Z1932,Z1932⟩,⟨(R u116 (R Z2676 u115 115) 116),Z6648,(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨Z518,Z3869,Z7463,Z518⟩,⟨Z1385,Z5224,Z1385,Z1385⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5958,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u51 Z3008 51),(R Z6803 u122 122),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨(R u74 Z702 74),Z4871,(R Z7609 u122 122),(R u74 Z702 74)⟩,⟨Z1519,Z5334,Z1519,Z1519⟩,⟨(R u112 Z2273 112),Z6150,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3223,Z6948,Z3223,Z3223⟩⟩⟩,⟨⟨⟨Z157,Z3493,Z7120,Z157⟩,⟨(R u116 Z1025 116),Z5001,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1752,Z5622,Z1752,Z1752⟩,⟨(R u112 Z2436 112),Z6430,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z360,Z3701,Z7360,Z360⟩,⟨Z1254,Z5133,Z1254,Z1254⟩,⟨Z1967,Z5798,Z1967,Z1967⟩,⟨Z2775,Z6716,Z2775,Z2775⟩⟩,⟨⟨Z545,Z3886,Z7494,Z545⟩,⟨Z1410,Z5255,Z1410,Z1410⟩,⟨Z2144,(R Z6018 u122 122),Z2144,Z2144⟩,⟨(R Z3047 u115 115),Z6840,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z742,Z4920,Z7695,Z742⟩,⟨(R u96 Z1557 96),Z5362,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2311,Z6250,Z2311,Z2311⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6984,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3533,Z7153,(R Z192 u67 67)⟩,⟨Z1114,Z5024,Z1114,Z1114⟩,⟨Z1833,Z5666,Z1833,Z1833⟩,⟨(R u112 Z2476 112),(R Z6524 u122 122),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z3761,Z7397,(R u74 (R u65 Z440 65) 74)⟩,⟨(R Z1305 u81 81),Z5156,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨(R u99 Z2004 99),Z5834,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),Z6740,(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨Z616,Z4762,Z7529,Z616⟩,⟨(R u96 Z1446 96),Z5271,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2199,Z6058,Z2199,Z2199⟩,⟨Z3121,Z6877,Z3121,Z3121⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4936,Z7741,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1599 96),Z5394,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2339,Z6294,Z2339,Z2339⟩,⟨Z3331,Z7017,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3395,Z7068,(R u65 Z62 65)⟩,⟨(R Z930 u81 81),Z4960,Z7811,(R Z930 u81 81)⟩,⟨(R u96 Z1643 96),Z5499,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2375 112),Z6346,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨(R Z294 u69 69),Z3618,Z7307,(R Z294 u69 69)⟩,⟨(R u85 Z1175 85),Z5064,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5710,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R (R (R u51 (R Z2600 u35 35) 51) u52 52) u55 55),(R Z6620 u122 122),(R (R (R u51 (R Z2600 u35 35) 51) u52 52) u55 55),(R (R (R u51 (R Z2600 u35 35) 51) u52 52) u55 55)⟩⟩,⟨⟨(R u74 Z502 74),Z3847,Z7437,(R u74 Z502 74)⟩,⟨Z1363,Z5197,Z1363,Z1363⟩,⟨(R u112 Z2061 112),Z5879,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2959,Z6785,Z2959,Z2959⟩⟩,⟨⟨(R Z666 u69 69),Z4836,Z7583,(R Z666 u69 69)⟩,⟨Z1499,Z5307,Z1499,Z1499⟩,⟨(R u48 Z2243 48),Z6116,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3167,Z6930,Z3167,Z3167⟩⟩⟩,⟨⟨⟨Z141,Z3447,(R Z7092 u122 122),Z141⟩,⟨Z992,Z4985,Z992,Z992⟩,⟨Z1712,Z5588,Z1712,Z1712⟩,⟨(R u48 Z2408 48),Z6398,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨(R Z326 u5 5),Z3666,Z7331,(R Z326 u5 5)⟩,⟨(R u32 Z1216 32),Z5097,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1943,Z5746,Z1943,Z1943⟩,⟨Z2734,(R Z6680 u122 122),Z2734,Z2734⟩⟩,⟨⟨Z522,Z3873,(R Z7471 u122 122),Z522⟩,⟨Z1395,Z5231,Z1395,Z1395⟩,⟨Z2116,Z5970,Z2116,Z2116⟩,⟨Z3018,Z6808,Z3018,Z3018⟩⟩,⟨⟨(R u74 Z714 74),Z4883,(R Z7615 u122 122),(R u74 Z714 74)⟩,⟨(R u32 Z1523 32),Z5344,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2280 112),Z6162,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3234,Z6954,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z161,Z3500,Z7126,Z161⟩,⟨(R u116 Z1031 116),Z5006,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1757,Z5633,Z1757,Z1757⟩,⟨(R u48 Z2458 48),Z6444,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z378,Z3708,(R Z7374 u122 122),Z378⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5140,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z1971,Z5805,Z1971,Z1971⟩,⟨Z2779,Z6721,Z2779,Z2779⟩⟩,⟨⟨Z557,Z4739,Z7500,Z557⟩,⟨(R u32 Z1414 32),Z5259,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2161 u10 10),Z6026,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z3052,Z6846,Z3052,Z3052⟩⟩,⟨⟨Z749,Z4924,(R Z7709 u122 122),Z749⟩,⟨(R u96 Z1561 96),Z5367,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2315,Z6262,Z2315,Z2315⟩,⟨Z3317,Z6990,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z261,Z3555,(R Z7164 u122 122),Z261⟩,⟨Z1121,Z5031,Z1121,Z1121⟩,⟨(R u99 Z1845 99),Z5673,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u112 Z2480 112),Z6538,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨(R u65 Z447 65),Z3787,Z7403,(R u65 Z447 65)⟩,⟨Z1311,Z5163,Z1311,Z1311⟩,⟨(R u119 (R u99 Z2015 99) 119),Z5841,(R u119 (R u99 Z2015 99) 119),(R u119 (R u99 Z2015 99) 119)⟩,⟨Z2840,Z6746,Z2840,Z2840⟩⟩,⟨⟨Z628,Z4770,(R Z7543 u122 122),Z628⟩,⟨(R u96 Z1456 96),Z5278,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2210 u35 35),Z6070,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R (R Z3131 u53 53) u57 57),Z6885,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4940,Z7747,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1603 96),Z5414,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2343,Z6300,Z2343,Z2343⟩,⟨Z3339,(R Z7028 u122 122),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3424,Z7074,(R u74 (R u65 Z66 65) 74)⟩,⟨Z936,Z4969,(R Z7824 u122 122),Z936⟩,⟨(R u96 Z1647 96),Z5511,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2385 112),Z6358,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨(R Z298 u69 69),Z3633,Z7313,(R Z298 u69 69)⟩,⟨(R u85 Z1186 85),Z5069,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5715,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u116 Z2668 116),Z6626,(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨(R u74 Z506 74),Z3859,Z7443,(R u74 Z506 74)⟩,⟨Z1374,Z5201,Z1374,Z1374⟩,⟨(R u112 Z2070 112),Z5923,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z2968 u50 50) u57 57),Z6791,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z671,Z4844,Z7589,Z671⟩,⟨Z1505,Z5311,Z1505,Z1505⟩,⟨(R u48 Z2253 48),Z6130,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3182,Z6936,Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z149,Z3454,Z7097,Z149⟩,⟨Z1016,Z4993,Z1016,Z1016⟩,⟨(R (R Z1733 u33 33) u50 50),Z5597,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2428 112),Z6409,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z3672,Z7348,(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1229 96),Z5105,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1954,Z5752,Z1954,Z1954⟩,⟨Z2754,(R Z6702 u122 122),Z2754,Z2754⟩⟩,⟨⟨(R Z534 u9 9),Z3877,Z7481,(R Z534 u9 9)⟩,⟨Z1401,Z5237,Z1401,Z1401⟩,⟨(R Z2133 u97 97),Z5986,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z3029,(R Z6815 u122 122),Z3029,Z3029⟩⟩,⟨⟨Z724,Z4905,Z7625,Z724⟩,⟨(R u32 Z1533 32),Z5349,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2287 112),Z6234,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u119 Z3251 119),Z6960,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩,⟨⟨⟨Z184,Z3510,Z7132,Z184⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5014,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R Z1762 u97 97),Z5651,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u48 Z2465 48),Z6494,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z395,Z3724,(R Z7380 u122 122),Z395⟩,⟨Z1287,Z5144,Z1287,Z1287⟩,⟨Z1975,Z5809,Z1975,Z1975⟩,⟨(R Z2783 u117 117),(R Z6728 u122 122),(R Z2783 u117 117),(R Z2783 u117 117)⟩⟩,⟨⟨(R Z563 u67 67),Z4746,Z7517,(R Z563 u67 67)⟩,⟨(R u32 Z1425 32),Z5263,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2167,Z6038,Z2167,Z2167⟩,⟨(R Z3077 u52 52),Z6861,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z771,Z4928,(R Z7715 u122 122),Z771⟩,⟨(R u32 Z1575 32),Z5375,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2328,Z6276,Z2328,Z2328⟩,⟨Z3321,Z6996,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z267,Z3561,(R Z7171 u122 122),Z267⟩,⟨(R u85 Z1126 85),Z5036,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u116 (R u99 Z1850 99) 116),Z5678,(R u116 (R u99 Z1850 99) 116),(R u116 (R u99 Z1850 99) 116)⟩,⟨(R u112 Z2484 112),Z6550,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R u74 Z486 74),Z3816,Z7409,(R u74 Z486 74)⟩,⟨Z1322,Z5173,Z1322,Z1322⟩,⟨(R u99 Z2021 99),Z5852,(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨(R u119 (R u116 Z2867 116) 119),Z6766,(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4776,(R Z7549 u122 122),(R (R Z643 u5 5) u9 9)⟩,⟨Z1466,Z5284,Z1466,Z1466⟩,⟨(R u99 Z2223 99),Z6082,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3141,Z6891,Z3141,Z3141⟩⟩,⟨⟨Z897,Z4944,Z7753,Z897⟩,⟨(R u96 Z1607 96),Z5454,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2347,Z6318,Z2347,Z2347⟩,⟨Z3359,(R Z7035 u122 122),Z3359,Z3359⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41990 ok41990)
