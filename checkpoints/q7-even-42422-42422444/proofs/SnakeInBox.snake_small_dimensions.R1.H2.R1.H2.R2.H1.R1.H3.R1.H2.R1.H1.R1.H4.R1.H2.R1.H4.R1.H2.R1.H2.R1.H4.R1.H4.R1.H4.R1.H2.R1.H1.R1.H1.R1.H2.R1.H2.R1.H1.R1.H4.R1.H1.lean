import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s37128 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162407) (lf 1107970180795777046) (lf 90117)) (node (lf 130304007577765) (lf 6862891436130552741904) (lf 8781695121958818873412) (lf 130304007577765)) (node (lf 120410282221707) (lf 9372080991117006307372) (lf 120410282221707) (lf 120410282221707)) (node (lf 2900034) (lf 108862791532577) (lf 2900034) (lf 2900034))) (node (node (lf 96217938927759) (lf 3539277) (lf 801732003472228390) (lf 96217938927759)) (node (lf 11363716799950966136868) (lf 9372080975723843518480) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5436465169) (lf 9298086854736732602422) (lf 5436465169) (lf 5436465169)) (node (lf 140203773255855) (lf 135253218828406) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10330573028833030774792) (lf 3228023) (lf 7748380198661611896868) (lf 10330573028833030774792)) (node (lf 8254906427) (lf 7895990175650529263644) (lf 8254906427) (lf 8254906427)) (node (lf 135804250415315) (lf 9372026971011221946454) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775554793) (lf 8707601867903835865096) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1315079681447624741) (lf 1116987273641484332) (lf 8781559997477323096102) (lf 1315079681447624741)) (node (lf 1548473) (lf 8855392005370522796062) (lf 1548473) (lf 1548473)) (node (lf 8191345281055680184474) (lf 108862456905750) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056889) (lf 8560027918612425900046) (lf 1056889) (lf 1056889)))) (node (node (node (lf 40134926016521) (lf 3326251) (lf 8781397859094644441110) (lf 40134926016521)) (node (lf 7449468943) (lf 9297870661063897497616) (lf 1062964974068793426) (lf 7449468943)) (node (lf 12249124504285802504260) (lf 7896107279136445759534) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 66527500509225) (lf 1157555957258895398) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7674638256168252850312) (lf 3490133) (lf 1062947378929958962) (lf 7674638256168252850312)) (node (lf 65424767508531) (lf 8855193843688383250456) (lf 65424767508531) (lf 65424767508531)) (node (lf 1728595) (lf 9371846811632964010042) (lf 1728595) (lf 1728595)) (node (lf 132507057856689) (lf 1071984265468428392) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 120409073901723) (lf 3391869) (lf 8781532974780047196196) (lf 120409073901723)) (node (lf 4094124085) (lf 9371864809538799108124) (lf 4094124085) (lf 4094124085)) (node (lf 8191327264458147414166) (lf 747672307484598280) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204578660539) (lf 8781451894593591590920) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 11745435815) (lf 900819985864613942) (lf 8707746006181656166450) (lf 11745435815)) (node (lf 46734412128261) (lf 8855220874082240544808) (lf 46734412128261) (lf 46734412128261)) (node (lf 16980353243) (lf 97867340660786) (lf 16980353243) (lf 16980353243)) (node (lf 3350935) (lf 8560090969007209201678) (lf 3350935) (lf 3350935)))) (node (node (node (lf 614411) (lf 3391803) (lf 909835986446925846) (lf 614411)) (node (lf 7583703085) (lf 6862999522521609830416) (lf 1126034060549767284) (lf 7583703085)) (node (lf 8707854109071898132676) (lf 8855401021365870575662) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792233005) (lf 1071954575231434785) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14295670931) (lf 3514795) (lf 129755660894316) (lf 14295670931)) (node (lf 100617327796375) (lf 8855337958876459368472) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327135158341) (lf 9372062984415078187066) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905641074869) (lf 1157562559563251828) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1810589) (lf 783705504496336912) (lf 8560235096289913225252) (lf 1810589)) (node (lf 4228341791) (lf 7600815249972386922526) (lf 4228341791) (lf 4228341791)) (node (lf 14564384981) (lf 84671925854222) (lf 14564384981) (lf 14564384981)) (node (lf 114852675792886373586534460) (lf 8560235080896750436360) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 89464347826477860678565896) (lf 1080976068271767619) (lf 9002920932959310135346) (lf 89464347826477860678565896)) (node (lf 1646665) (lf 8855337967672552390696) (lf 1646665) (lf 1646665)) (node (lf 14967070935) (lf 141302814687336) (lf 14967070935) (lf 14967070935)) (node (lf 3375377) (lf 1071965572495687694) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13758734493) (lf 3342661) (lf 9076743922658138800150) (lf 13758734493)) (node (lf 1378133375436881971) (lf 9298059812248247402512) (lf 8781695129655400267858) (lf 1378133375436881971)) (node (lf 122609439695047) (lf 9372080995515052818484) (lf 122609439695047) (lf 122609439695047)) (node (lf 69826572574767) (lf 1157560357318737988) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1252047979033116695) (lf 3162479) (lf 1062977065743908968) (lf 1252047979033116695)) (node (lf 8120639529) (lf 6862900449926877265948) (lf 8120639529) (lf 8120639529)) (node (lf 16443449557) (lf 7896161339924160348238) (lf 16443449557) (lf 16443449557)) (node (lf 17114800375) (lf 747682209665957896) (lf 17114800375) (lf 17114800375))) (node (node (lf 8191210140627843104910) (lf 1144001175226966046) (lf 7453367402570055188518) (lf 8191210140627843104910)) (node (lf 17114325167) (lf 9150404802561591132190) (lf 17114325167) (lf 17114325167)) (node (lf 12765696389844770185290) (lf 1157554856136638478) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 115457138711704186097745982) (lf 747682210068611086) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 8560118009301034123400) (lf 1144050653250650179) (lf 1098987173883838532) (lf 8560118009301034123400)) (node (lf 114912455598217) (lf 9298239969427482083368) (lf 114912455598217) (lf 114912455598217)) (node (lf 106390194915959185433296928) (lf 882795697723179044) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3375389) (lf 9224416950041839468558) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204363) (lf 3309863) (lf 891802896239460374) (lf 1204363)) (node (lf 15906218149) (lf 7895909104260166680592) (lf 9224434994127162933316) (lf 15906218149)) (node (lf 113263389532298) (lf 7896026214343152943150) (lf 113263389532298) (lf 113263389532298)) (node (lf 1908903) (lf 909818394999078950) (lf 1908903) (lf 1908903))) (node (node (lf 927837191354318991) (lf 3490127) (lf 945847191548346406) (lf 927837191354318991)) (node (lf 12685058227) (lf 8855139800492854706200) (lf 12685058227) (lf 12685058227)) (node (lf 7583965257) (lf 9298113876334496874550) (lf 7583965257) (lf 7583965257)) (node (lf 62129856946257) (lf 1044946175029739594) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 119307280507017) (lf 3342711) (lf 891810593760493604) (lf 119307280507017)) (node (lf 138001394393267) (lf 7379517370382741323804) (lf 138001394393267) (lf 138001394393267)) (node (lf 135804250415255) (lf 9372026973210245202010) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445854497302812229816) (lf 7231871349203642138632) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 99517413531813) (lf 837765192699297838) (lf 8560235097389424853030) (lf 99517413531813)) (node (lf 1515697) (lf 8855419026968287068190) (lf 1515697) (lf 1515697)) (node (lf 6241869909) (lf 1157552657650221078) (lf 6241869909) (lf 6241869909)) (node (lf 2105593) (lf 7231871352502177021966) (lf 2105593) (lf 2105593)))) (node (node (node (lf 92919001391241) (lf 3162419) (lf 7748434234160559046678) (lf 92919001391241)) (node (lf 1071961176731410598) (lf 8855193839290336739344) (lf 1126015368852095058) (lf 1071961176731410598)) (node (lf 130305886871749) (lf 9371846805035894243374) (lf 130305886871749) (lf 130305886871749)) (node (lf 1621361843598065704) (lf 1125991177113255974) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 1728659) (lf 3473751) (lf 108864805748804) (lf 1728659)) (node (lf 30239992635415) (lf 7822203197156533583896) (lf 30239992635415) (lf 30239992635415)) (node (lf 1522266157846519874) (lf 8043708259921224646714) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 9445818464106941382832) (lf 1108013062487457896) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 8043618172539944263826) (lf 3506557) (lf 1044943976207810596) (lf 8043618172539944263826)) (node (lf 8389107765) (lf 7896161312436369653788) (lf 8389107765) (lf 8389107765)) (node (lf 9076798001593970114710) (lf 141300532838408) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 138555311210682) (lf 7748515291257270468616) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 1384489) (lf 954865381221621818) (lf 9224254840246463135794) (lf 1384489)) (node (lf 11953868503918561476612) (lf 6863008542915004121128) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16980353229) (lf 13288816673) (lf 16980353229) (lf 16980353229)) (node (lf 3457285) (lf 9224173755661961019406) (lf 3457285) (lf 3457285)))) (node (node (node (lf 10403045515) (lf 3350935) (lf 1071965573032558614) (lf 10403045515)) (node (lf 11879702701) (lf 9371765723749927010320) (lf 8781596046065551425610) (lf 11879702701)) (node (lf 61028331806735) (lf 8855419035764380090414) (lf 61028331806735) (lf 61028331806735)) (node (lf 1639378441399271468) (lf 1157562555134066738) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 14295670941) (lf 3228003) (lf 137452242288762) (lf 14295670941)) (node (lf 9076653869361651925158) (lf 9298086838244058185752) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12544308438262711230532) (lf 9371873840927309676616) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 136355885252788) (lf 6124958618387998687240) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 52231030431759) (lf 837753098071392280) (lf 8781695104366632828964) (lf 52231030431759)) (node (lf 8523341879) (lf 9297915704756752678942) (lf 8523341879) (lf 8523341879)) (node (lf 14564368585) (lf 747686058359308302) (lf 14564368585) (lf 14564368585)) (node (lf 9445872513900345000124) (lf 9076870015751124008968) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 128104447402149) (lf 1080977167783411779) (lf 8707809056576439468082) (lf 128104447402149)) (node (lf 12101532535098593321028) (lf 7822347321140702724136) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 14967038159) (lf 141303217340526) (lf 14967038159) (lf 14967038159)) (node (lf 3490065) (lf 7748542316153569624078) (lf 3490065) (lf 3490065)))) (node (node (node (lf 112161730035850) (lf 3457353) (lf 747687708432056356) (lf 112161730035850)) (node (lf 102816619602099) (lf 7822347307946563190800) (lf 9224435001823744327762) (lf 102816619602099)) (node (lf 131405532717199) (lf 8043618185729653817398) (lf 131405532717199) (lf 131405532717199)) (node (lf 1648386740367253550) (lf 111063963279434) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 118209782161559) (lf 3309935) (lf 1126027460527210600) (lf 118209782161559)) (node (lf 12416639129) (lf 8043492070646436053020) (lf 12416639129) (lf 12416639129)) (node (lf 16443416773) (lf 9298239990318203011150) (lf 16443416773) (lf 16443416773)) (node (lf 140204310192311) (lf 909811796251590664) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 270365) (lf 900812289283219496) (lf 9076680881059448520742) (lf 270365)) (node (lf 499769) (lf 8043618172535514284062) (lf 499769) (lf 499769)) (node (lf 121510733373595) (lf 1107974028549603342) (lf 121510733373595) (lf 121510733373595)) (node (lf 140204578889919) (lf 945840593673273358) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 3959808011) (lf 6346364587667236257808) (lf 8560199085085080240196) (lf 3959808011)) (node (lf 8560262142083443769540) (lf 7896026213243641315372) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 2105567) (lf 108862658060324) (lf 2105567) (lf 2105567)) (node (lf 3490077) (lf 9224470993237368012814) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 4630814725) (lf 3457321) (lf 8707601875600417259542) (lf 4630814725)) (node (lf 3288719399) (lf 9297861653864642740240) (lf 945866985710436426) (lf 3288719399)) (node (lf 44535388921925) (lf 7527109347266800336942) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023623) (lf 1044926379994693665) (lf 2023623) (lf 2023623))) (node (node (lf 44533509398537) (lf 3227987) (lf 1098969578879221798) (lf 44533509398537)) (node (lf 12416622757) (lf 7600770210677578252312) (lf 12416622757) (lf 12416622757)) (node (lf 14027448521) (lf 9298122883533751631926) (lf 14027448521) (lf 14027448521)) (node (lf 62129722695729) (lf 1107996569813041226) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 87421711769747) (lf 3506553) (lf 8707664933691781955620) (lf 87421711769747)) (node (lf 138001528610971) (lf 9297978754052024352796) (lf 138001528610971) (lf 138001528610971)) (node (lf 135804116164807) (lf 9372063014101892137072) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827377979483) (lf 8781397851398063046664) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 12081004709) (lf 954858784151855150) (lf 8781695105466144456742) (lf 12081004709)) (node (lf 2105521) (lf 9372026940224896368670) (lf 2105521) (lf 2105521)) (node (lf 6241820749) (lf 1157559254720086038) (lf 6241820749) (lf 6241820749)) (node (lf 3219847) (lf 8560036925811680657422) (lf 3219847) (lf 3219847)))) (node (node (node (lf 92369178460297) (lf 3309875) (lf 891820488425766934) (lf 92369178460297)) (node (lf 1071961176664227982) (lf 9297933711458680799248) (lf 1108013064970485864) (lf 1071961176664227982)) (node (lf 15906480331) (lf 8855364992568851546158) (lf 15906480331) (lf 15906480331)) (node (lf 15638012073) (lf 141300533182514) (lf 15638012073) (lf 15638012073))) (node (node (lf 12013756563) (lf 3490139) (lf 1062957274534608964) (lf 12013756563)) (node (lf 65425170161703) (lf 7896026202248525037592) (lf 65425170161703) (lf 65425170161703)) (node (lf 119861130461395) (lf 7896161328929044070458) (lf 119861130461395) (lf 119861130461395)) (node (lf 68727597867061) (lf 1157559260491448428) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1286173) (lf 3408255) (lf 1107994370991112228) (lf 1286173)) (node (lf 12685107381) (lf 9371927859933582409756) (lf 12685107381) (lf 12685107381)) (node (lf 8120901719) (lf 1157554855733985288) (lf 8120901719) (lf 8120901719)) (node (lf 68727732084829) (lf 945864782526431240) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 57727649128487) (lf 1116994970222878778) (lf 1062958375656849458) (lf 57727649128487)) (node (lf 13691846853) (lf 8855256902879259574312) (lf 13691846853) (lf 13691846853)) (node (lf 8523604059) (lf 111061009776673) (lf 8523604059) (lf 8523604059)) (node (lf 3383707) (lf 8560172033800502018062) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11611021451) (lf 3473729) (lf 7748542320551616135190) (lf 11611021451)) (node (lf 11879686313) (lf 8043618164838932889616) (lf 8707908148962381332554) (lf 11879686313)) (node (lf 12322848423588720623630) (lf 9298239972726016966702) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 139104127393965) (lf 141300533329988) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 116560313417874) (lf 3178857) (lf 1071967772324249674) (lf 116560313417874)) (node (lf 9076653868811560468630) (lf 8855401009271242670104) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510330785989) (lf 9372062992111659581512) (lf 121510330785989) (lf 121510330785989)) (node (lf 69827109511255) (lf 7748272096877392019464) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 87421577519247) (lf 837755297094647836) (lf 7231925408891845099558) (lf 87421577519247)) (node (lf 12819325111) (lf 7600842271570151194654) (lf 12819325111) (lf 12819325111)) (node (lf 14564270233) (lf 108862456840206) (lf 14564270233) (lf 14564270233)) (node (lf 69827243729007) (lf 6567716508253387145230) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 128104984289445) (lf 1080980466318344259) (lf 9224434984231558283314) (lf 128104984289445)) (node (lf 114912455614661) (lf 9371873823335123632168) (lf 114912455614661) (lf 114912455614661)) (node (lf 14966972575) (lf 141303754211446) (lf 14966972575) (lf 14966972575)) (node (lf 3293463) (lf 9076707889463073259534) (lf 3293463) (lf 3293463)))) (node (node (node (lf 25840603766799) (lf 3244363) (lf 909817295017689124) (lf 25840603766799)) (node (lf 102266662445202) (lf 8855391997673941401616) (lf 9224471044914414518380) (lf 102266662445202)) (node (lf 8781650092566125297862) (lf 9371783759039157452854) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194319) (lf 127556637696104) (lf 16175194319) (lf 16175194319))) (node (node (lf 963857191877664914) (lf 3441009) (lf 1108016360552579182) (lf 963857191877664914)) (node (lf 16711622837) (lf 6715371533333206204444) (lf 16711622837) (lf 16711622837)) (node (lf 65427317907539) (lf 8043744303011894837332) (lf 65427317907539) (lf 65427317907539)) (node (lf 66528440393833) (lf 1107970179856252936) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1319069) (lf 1080956277062393896) (lf 1044943976342028326) (lf 1319069)) (node (lf 401441) (lf 7600959365160463040542) (lf 401441) (lf 401441)) (node (lf 138003676356811) (lf 141297580163094) (lf 138003676356811) (lf 138003676356811)) (node (lf 140204310388927) (lf 1098962981004148750) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 163831125213194) (lf 7526956208386795044880) (lf 9076707919149887209540) (lf 163831125213194)) (node (lf 1663051) (lf 8043618180232095678508) (lf 1663051) (lf 1663051)) (node (lf 2105565) (lf 1157554857613033508) (lf 2105565) (lf 2105565)) (node (lf 3473695) (lf 882790199426842646) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 22541129293829) (lf 3195179) (lf 891803995751104534) (lf 22541129293829)) (node (lf 4228243495) (lf 7379409277394614468624) (lf 1098989373041311818) (lf 4228243495)) (node (lf 100344827939109294114947140) (lf 9150422825756193669166) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1908841) (lf 1157554857747251238) (lf 1908841) (lf 1908841))) (node (node (lf 9731956873) (lf 3375445) (lf 108863597789234) (lf 9731956873)) (node (lf 16443220149) (lf 9297870665461944008728) (lf 16443220149) (lf 16443220149)) (node (lf 14027432081) (lf 9150666024534118629430) (lf 14027432081) (lf 14027432081)) (node (lf 132507192107241) (lf 1062964971585765458) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 120409073885339) (lf 3244411) (lf 7453367401470543560740) (lf 120409073885339)) (node (lf 9224227824150620029082) (lf 9371783744745506291740) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122609976533143) (lf 141300398063649) (lf 122609976533143) (lf 122609976533143)) (node (lf 1702429936701104218) (lf 7453286321284087955464) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 161631296618535) (lf 1116988373153112110) (lf 891820490304815154) (lf 161631296618535)) (node (lf 614467) (lf 7379481348182792060968) (lf 614467) (lf 614467)) (node (lf 6241755165) (lf 90170288537633) (lf 6241755165) (lf 6241755165)) (node (lf 3285391) (lf 7231925395697705566222) (lf 3285391) (lf 3285391)))) (node (node (node (lf 900812294652559497) (lf 3424565) (lf 8707745990788493377558) (lf 900812294652559497)) (node (lf 3288719377) (lf 7895990169053459496976) (lf 1126029662503256172) (lf 3288719377)) (node (lf 130306960629957) (lf 7896161322331974303790) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941613) (lf 1157540564901183538) (lf 1941613) (lf 1941613))) (node (node (lf 12147957907) (lf 3408225) (lf 1126007669317910596) (lf 12147957907)) (node (lf 93696104730989123407757334) (lf 8043618169236979400728) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119861130453138) (lf 9371927876426256826426) (lf 119861130453138) (lf 119861130453138)) (node (lf 1675407239156768820) (lf 1108016361022341230) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 1279072875734892573) (lf 3539327) (lf 8707773020082839044132) (lf 1279072875734892573)) (node (lf 16980091061) (lf 9372080982320913285148) (lf 16980091061) (lf 16980091061)) (node (lf 5973385241) (lf 725162012908371982) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792889672658419804) (lf 1098987169857306632) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 57727112224777) (lf 1080973869248479299) (lf 7748542335944778924082) (lf 57727112224777)) (node (lf 13893181639) (lf 8043618178033072422952) (lf 13893181639) (lf 13893181639)) (node (lf 6376054815) (lf 115459056353313) (lf 6376054815) (lf 6376054815)) (node (lf 3326217) (lf 909835985910054926) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13758734475) (lf 3178821) (lf 8560235088593331830806) (lf 13758734475)) (node (lf 16174686377) (lf 7600959357463881646096) (lf 9076870052035007725642) (lf 16174686377)) (node (lf 114912858300615) (lf 9371765743541136310324) (lf 114912858300615) (lf 114912858300615)) (node (lf 138554371571884) (lf 1157552660737228868) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 47830836387863) (lf 3178861) (lf 1062964971116003410) (lf 47830836387863)) (node (lf 8120639543) (lf 9298239960631389061144) (lf 8120639543) (lf 8120639543)) (node (lf 14295916741) (lf 9371927886321861476428) (lf 14295916741) (lf 14295916741)) (node (lf 1684415537923154006) (lf 6567716504954852261896) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 122606218043535) (lf 927828389891956766) (lf 8560090982201348735014) (lf 122606218043535)) (node (lf 12819292335) (lf 9371729702649489375262) (lf 12819292335) (lf 12819292335)) (node (lf 52232909905995) (lf 945844441963970574) (lf 52232909905995) (lf 52232909905995)) (node (lf 69826975227999) (lf 7748308128972945932302) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 6789194545579406164104) (lf 1117024657037197379) (lf 945864786552963140) (lf 6789194545579406164104)) (node (lf 114912455614601) (lf 9371900844932887904296) (lf 114912455614601) (lf 114912455614601)) (node (lf 778273) (lf 747687706754334756) (lf 778273) (lf 778273)) (node (lf 3424537) (lf 8781596013080202592270) (lf 3424537) (lf 3424537)))) (node (node (node (lf 43433863667727) (lf 3375437) (lf 1071946881603321892) (lf 43433863667727)) (node (lf 64325524299827) (lf 9298140877041540218896) (lf 64325524299827) (lf 64325524299827)) (node (lf 1712209) (lf 9371846809433940754486) (lf 1712209) (lf 1712209)) (node (lf 132507191861423) (lf 141303217700974) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1253401) (lf 3539313) (lf 1126035157108605046) (lf 1253401)) (node (lf 1531963) (lf 9371702679952213475356) (lf 1531963) (lf 1531963)) (node (lf 103367511432038939215151126) (lf 9298239993616737894484) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528440295481) (lf 7231862342004387381256) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 29140078370853) (lf 900814488306475052) (lf 1107994371125329958) (lf 29140078370853)) (node (lf 1564857) (lf 8043708244528061857822) (lf 1564857) (lf 1564857)) (node (lf 120410684874907) (lf 801729254424723478) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445881518900173848766) (lf 7231862345302922264590) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 7315234853) (lf 5829873768000938803216) (lf 8781596042767016542276) (lf 7315234853)) (node (lf 12175256454401242972170) (lf 9371900847131911159852) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 1777825) (lf 801731996492808225) (lf 1777825) (lf 1777825)) (node (lf 3227941) (lf 1044919786012475414) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 548869) (lf 3211559) (lf 1125984579305291798) (lf 548869)) (node (lf 15906250925) (lf 7526974222785304559632) (lf 9076843027138708570180) (lf 15906250925)) (node (lf 120410416439435) (lf 6863008546213539004462) (lf 120410416439435) (lf 120410416439435)) (node (lf 1958121) (lf 108862792540198) (lf 1958121) (lf 1958121))) (node (node (lf 783713206245908618) (lf 3359055) (lf 882796796765044774) (lf 783713206245908618)) (node (lf 101716973740197) (lf 5829873772398985314328) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436448841) (lf 9371873831031705026614) (lf 5436448841) (lf 5436448841)) (node (lf 1144046262788145326) (lf 141303754571894) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 10268893321) (lf 3252619) (lf 8560036937906308562980) (lf 10268893321)) (node (lf 8254873651) (lf 8043564128240474112028) (lf 8254873651) (lf 8254873651)) (node (lf 119311441748119) (lf 9372081014206750490710) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775554777) (lf 8781388844198808289288) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1315075283132653572) (lf 1135001672419401772) (lf 9002920926362240368678) (lf 1315075283132653572)) (node (lf 1548465) (lf 9298113863140357341214) (lf 1548465) (lf 1548465)) (node (lf 9224371956933029675162) (lf 141300532953110) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056881) (lf 8707601871202370748430) (lf 1056881) (lf 1056881)))) (node (node (node (lf 40134926082057) (lf 3391789) (lf 7231925400095752077334) (lf 40134926082057)) (node (lf 61026049777679) (lf 6715371526736136437776) (lf 1071972173323550802) (lf 61026049777679)) (node (lf 114912724082885) (lf 8855337970971087274030) (lf 114912724082885) (lf 114912724082885)) (node (lf 1621361844068098120) (lf 1098969576328445985) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 1237139) (lf 3539285) (lf 1071954578184716338) (lf 1237139)) (node (lf 65424767508519) (lf 9297915701458217795608) (lf 65424767508519) (lf 65424767508519)) (node (lf 50033618231379) (lf 8043699252721969889338) (lf 50033618231379) (lf 50033618231379)) (node (lf 9445818464107210014928) (lf 1157555961688080488) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 120409073868947) (lf 3416479) (lf 9224254832549881741348) (lf 120409073868947)) (node (lf 4094124061) (lf 7822347314543632957468) (lf 4094124061) (lf 4094124061)) (node (lf 9076798002144061571222) (lf 747686057956655112) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139654890217690) (lf 9076599799773481287688) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 12282306727) (lf 1080963973643788342) (lf 8781532982476628590642) (lf 12282306727)) (node (lf 11953868503918762827842) (lf 9150368779262130241576) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 14832853149) (lf 141299190808626) (lf 14832853149) (lf 14832853149)) (node (lf 3375365) (lf 8707664921597154050062) (lf 3375365) (lf 3375365)))) (node (node (node (lf 1171595) (lf 3440955) (lf 945864783465955350) (lf 1171595)) (node (lf 3288670225) (lf 7822239221555506102288) (lf 1126035160061395062) (lf 3288670225)) (node (lf 1695823) (lf 9150548926545760272430) (lf 1695823) (lf 1695823)) (node (lf 1639378441600868428) (lf 1071954578654478386) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 12147990681) (lf 3539297) (lf 130855172522094) (lf 12147990681)) (node (lf 135801968418983) (lf 9298059816646293913624) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974726248130400632900) (lf 9372080998813587701818) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664330421) (lf 1126035154961088545) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1302559) (lf 927820693310562320) (lf 8707809048879858073636) (lf 1302559)) (node (lf 8523341883) (lf 7822176178857304195102) (lf 8523341883) (lf 8523341883)) (node (lf 14564384969) (lf 141297580097550) (lf 14564384969) (lf 14564384969)) (node (lf 139105067245805) (lf 8781596009781667708936) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 97318121824421) (lf 1144026463994478659) (lf 9076707909254282559538) (lf 97318121824421)) (node (lf 57730333745221) (lf 9298059825442386935848) (lf 57730333745221) (lf 57730333745221)) (node (lf 14967070927) (lf 129753177866348) (lf 14967070927) (lf 14967070927)) (node (lf 3408145) (lf 1098987170259959822) (lf 3408145) (lf 3408145)))) (node (node (node (lf 94568470151306) (lf 3375433) (lf 9224317875248083648534) (lf 94568470151306)) (node (lf 168228903354419) (lf 8043699229632225706000) (lf 9003056058540317540434) (lf 168228903354419)) (node (lf 113813078204559) (lf 7379535399074901999670) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129856700463) (lf 1126007667169984545) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 100615582834835) (lf 3211631) (lf 1071984264998666344) (lf 100615582834835)) (node (lf 8120639513) (lf 7600770212876601507868) (lf 8120639513) (lf 8120639513)) (node (lf 134705007206597) (lf 8855392031758801862734) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204444672183) (lf 801725405194502152) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 8191210140627843072142) (lf 774711499381112872) (lf 7748515307749944885286) (lf 8191210140627843072142)) (node (lf 17114325151) (lf 9297978755151535980574) (lf 17114325151) (lf 17114325151)) (node (lf 121510733439179) (lf 1071945231530573838) (lf 121510733439179) (lf 121510733439179)) (node (lf 115457138711701987074490430) (lf 801725405597155342) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 8560118009301034107016) (lf 1144052852273938499) (lf 1107994373138595908) (lf 8560118009301034107016)) (node (lf 119310502109321) (lf 9372026945722454507560) (lf 119310502109321) (lf 119310502109321)) (node (lf 1827037) (lf 882795695575695396) (lf 1827037) (lf 1827037)) (node (lf 3391773) (lf 9224434964440348983310) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1196170) (lf 3326247) (lf 7453223278585886048278) (lf 1196170)) (node (lf 15906349229) (lf 8043483056850111528976) (lf 9003083072441500418116) (lf 15906349229)) (node (lf 119860459298954) (lf 8855256906177794457646) (lf 119860459298954) (lf 119860459298954)) (node (lf 2023663) (lf 1157536166049300518) (lf 2023663) (lf 2023663))) (node (node (lf 927837191354310794) (lf 3539279) (lf 1044926383350677542) (lf 927837191354310794)) (node (lf 12148170917) (lf 9371648634557661675544) (lf 12148170917) (lf 12148170917)) (node (lf 5436416017) (lf 9371900852629469298742) (lf 5436416017) (lf 5436416017)) (node (lf 62129856946225) (lf 1157552661139882058) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12416393353) (lf 3408249) (lf 7453286336677250744356) (lf 12416393353)) (node (lf 138001394393243) (lf 7822239228152575868956) (lf 138001394393243) (lf 138001394393243)) (node (lf 122609976631495) (lf 9298276025712291807322) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445854497302006923448) (lf 891803994811580424) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 98967590600869) (lf 900815587818102830) (lf 8781596026274342125606) (lf 98967590600869)) (node (lf 1515681) (lf 9298140884738121613342) (lf 1515681) (lf 1515681)) (node (lf 6241869901) (lf 1157554856673509398) (lf 6241869901) (lf 6241869901)) (node (lf 2105585) (lf 891803995214233614) (lf 2105585) (lf 2105585)))) (node (node (node (lf 110511187435657) (lf 3195187) (lf 8560090973405255712790) (lf 110511187435657)) (node (lf 1071953480082833550) (lf 6862963493724590800912) (lf 1062977068696698984) (lf 1071953480082833550)) (node (lf 13758980293) (lf 9371864819434403758126) (lf 13758980293) (lf 13758980293)) (node (lf 16712081641) (lf 1157562554328760358) (lf 16712081641) (lf 16712081641))) (node (node (lf 10403111059) (lf 3539287) (lf 909834887203733572) (lf 10403111059)) (node (lf 65424633258023) (lf 7895990173451506008088) (lf 65424633258023) (lf 65424633258023)) (node (lf 120410953392339) (lf 8855364999165921312826) (lf 120410953392339) (lf 120410953392339)) (node (lf 9445818463007429755056) (lf 1157560359734657128) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 8043618172539944263818) (lf 3539325) (lf 1062958374717325348) (lf 8043618172539944263818)) (node (lf 4094009373) (lf 8855392004271011168284) (lf 4094009373) (lf 4094009373)) (node (lf 1777753) (lf 909815644542287880) (lf 1777753) (lf 1777753)) (node (lf 139654822838458) (lf 8560172030501967134728) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 22542605918217) (lf 963872580610580538) (lf 909835988325974066) (lf 22542605918217)) (node (lf 117111747322053) (lf 7379517376979811090472) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826911) (lf 13288874138) (lf 1826911) (lf 1826911)) (node (lf 3482023) (lf 891820487888896014) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13624270987) (lf 3375425) (lf 1098987170796830742) (lf 13624270987)) (node (lf 11879702697) (lf 7527109330774125920272) (lf 9002956974950468698186) (lf 11879702697)) (node (lf 61029271330891) (lf 9298140893534214635566) (lf 61029271330891) (lf 61029271330891)) (node (lf 139104396091597) (lf 108864805044257) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 98966516727954) (lf 3260771) (lf 945866982757646410) (lf 98966516727954)) (node (lf 9076653869361651925142) (lf 9371873814539030609944) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311307530437) (lf 9298113886230101524552) (lf 119311307530437) (lf 119311307530437)) (node (lf 138554908508340) (lf 6567680476157833232392) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 10551960982613844549654) (lf 927825091357073432) (lf 9224416962136467374116) (lf 10551960982613844549654)) (node (lf 4228243487) (lf 6715398556030482104350) (lf 4228243487) (lf 4228243487)) (node (lf 16711885013) (lf 1157516373229092878) (lf 16711885013) (lf 16711885013)) (node (lf 9445872513899808129212) (lf 9224470989938833129480) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 128104984289447) (lf 1117005965339246659) (lf 8781596032871411892274) (lf 128104984289447)) (node (lf 12101460473106039078920) (lf 7896134297435675148328) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 17114587351) (lf 134151224377460) (lf 17114587351) (lf 17114587351)) (node (lf 3522833) (lf 8707773007988211138574) (lf 3522833) (lf 3522833)))) (node (node (node (lf 112161730035856) (lf 3490121) (lf 801730903960600612) (lf 112161730035856)) (node (lf 837769598330101906) (lf 8043708236831480463376) (lf 9003083080138081812562) (lf 837769598330101906)) (node (lf 122609439662223) (lf 8855274924974350483510) (lf 122609439662223) (lf 122609439662223)) (node (lf 1648379043718479918) (lf 141300801781834) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 118209782145171) (lf 3342703) (lf 1071986464021921900) (lf 118209782145171)) (node (lf 16711622839) (lf 8855148809891132719132) (lf 16711622839) (lf 16711622839)) (node (lf 9003002018649834406084) (lf 9372026966613175435342) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577650871) (lf 945840593270620168) (lf 16577650871) (lf 16577650871))) (node (node (lf 270361) (lf 918826688061136936) (lf 9224254833649393369126) (lf 270361)) (node (lf 499761) (lf 8855274911780210950174) (lf 499761) (lf 499761)) (node (lf 138003542139035) (lf 1157560353694859278) (lf 138003542139035) (lf 138003542139035)) (node (lf 140204578824415) (lf 1044919785475604494) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1342104577880981514) (lf 6420151563962208682000) (lf 8707773037675025088580) (lf 1342104577880981514)) (node (lf 7969930299079227113608) (lf 8043600165833586163756) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1826977) (lf 909817295487451172) (lf 1826977) (lf 1826977)) (node (lf 3359007) (lf 738675011350724630) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1170973288927657989) (lf 3506473) (lf 8781388851895389683734) (lf 1170973288927657989)) (node (lf 3288719375) (lf 9371648630159615164432) (lf 1044946177512767562) (lf 3288719375)) (node (lf 59928820162635) (lf 7600896323561772761134) (lf 59928820162635) (lf 59928820162635)) (node (lf 2023591) (lf 1044926383820439590) (lf 2023591) (lf 2023591))) (node (node (lf 10035389090458612408334) (lf 3277139) (lf 1107976778133979174) (lf 10035389090458612408334)) (node (lf 134702591025317) (lf 7822131139562495524888) (lf 134702591025317) (lf 134702591025317)) (node (lf 16174948559) (lf 9371909859828724056118) (lf 16174948559) (lf 16174948559)) (node (lf 111225898279995991998988336) (lf 1157560357721391178) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 87421711769739) (lf 3187075) (lf 8781451909986754379812) (lf 87421711769739)) (node (lf 138001260109979) (lf 9371765730346996776988) (lf 138001260109979) (lf 138001260109979)) (node (lf 118211661586583) (lf 9372081028500401651824) (lf 118211661586583) (lf 118211661586583)) (node (lf 69827377979451) (lf 9076545756577952743432) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1368103) (lf 963865983540813870) (lf 8781713119864653971494) (lf 1368103)) (node (lf 2105505) (lf 9298275992726942973982) (lf 2105505) (lf 2105505)) (node (lf 8389369941) (lf 1107974029086474262) (lf 8389369941) (lf 8389369941)) (node (lf 3227907) (lf 8781397854696597929998) (lf 3227907) (lf 3227907)))) (node (node (node (lf 109961364504713) (lf 3326259) (lf 7453367393773962166294) (lf 109961364504713)) (node (lf 1450033) (lf 7379481334988652527632) (lf 1126027463480000616) (lf 1450033)) (node (lf 130306155323589) (lf 9150512897748741242926) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789159081) (lf 1157536166854606898) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 14161240211) (lf 3539291) (lf 1071964473789366340) (lf 14161240211)) (node (lf 65424633159703) (lf 8855256894083166552088) (lf 65424633159703) (lf 65424633159703)) (node (lf 981902380739747986) (lf 8855419042361449857082) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 66528305913909) (lf 1157560360003092588) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 156134677938205) (lf 3441023) (lf 1126008769500626980) (lf 156134677938205)) (node (lf 12685107373) (lf 9298239962830412316700) (lf 12685107373) (lf 12685107373)) (node (lf 5973401625) (lf 1071945231127920648) (lf 5973401625) (lf 5973401625)) (node (lf 68727732084797) (lf 1044943974328762376) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 31338833174537) (lf 1135009369000796218) (lf 1071965574911606834) (lf 31338833174537)) (node (lf 14228717765) (lf 9150404808059149271080) (lf 14228717765) (lf 14228717765)) (node (lf 6376087583) (lf 111061480194122) (lf 6376087583) (lf 6376087583)) (node (lf 3178761) (lf 8781532962685419290638) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13758505099) (lf 3506497) (lf 9002920917566147346454) (lf 13758505099)) (node (lf 11879686289) (lf 8855274904083629555728) (lf 9003056054142271029322) (lf 11879686289)) (node (lf 100949364644900102929465358) (lf 9372026949020989390894) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 138554573168844) (lf 909834887673495620) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 116560313417880) (lf 3211625) (lf 1098989370088521802) (lf 116560313417880)) (node (lf 3825655861) (lf 9371909843336049639448) (lf 3825655861) (lf 3825655861)) (node (lf 134705007206611) (lf 9372081006510169096264) (lf 134705007206611) (lf 134705007206611)) (node (lf 69827109511223) (lf 8559928836122088685576) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 105014032031895) (lf 927827290380328988) (lf 891810593894711334) (lf 105014032031895)) (node (lf 12819325103) (lf 7895990176750040891422) (lf 12819325103) (lf 12819325103)) (node (lf 16711884953) (lf 141300532887566) (lf 16711884953) (lf 16711884953)) (node (lf 69827243728991) (lf 7231799294908138962958) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 101716168319113) (lf 1144030862041055299) (lf 9003083062545895768114) (lf 101716168319113)) (node (lf 119310502125765) (lf 7896161319033439420456) (lf 119310502125765) (lf 119310502125765)) (node (lf 17114587295) (lf 137449759260794) (lf 17114587295) (lf 17114587295)) (node (lf 3326231) (lf 9224281842053018107918) (lf 3326231) (lf 3326231)))) (node (node (node (lf 43432789811215) (lf 3260747) (lf 945846092036718628) (lf 43432789811215)) (node (lf 102266796662930) (lf 9298113855443775946768) (lf 9224480052113669275756) (lf 102266796662930)) (node (lf 8191291231262545068174) (lf 7896107283534492270646) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194287) (lf 141302815047784) (lf 16175194287) (lf 16175194287))) (node (node (lf 963870386017198226) (lf 3457393) (lf 1126030759062093934) (lf 963870386017198226)) (node (lf 12416524441) (lf 7600815248872875294748) (lf 12416524441) (lf 12416524441)) (node (lf 52232641470487) (lf 8855401042256591503444) (lf 52232641470487) (lf 52232641470487)) (node (lf 66528440393817) (lf 1125984578365767688) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1319065) (lf 1116985074618228776) (lf 1062958374851543078) (lf 1319065)) (node (lf 1056817) (lf 7896107270340352737310) (lf 1056817) (lf 1056817)) (node (lf 122610245001371) (lf 1157515274254319638) (lf 122610245001371) (lf 122610245001371)) (node (lf 9445881521099734106334) (lf 1107970180258906126) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 163831125229578) (lf 7600743184681767469072) (lf 9224281871739832057924) (lf 163831125229578)) (node (lf 50033081294923) (lf 9371783753541599313964) (lf 50033081294923) (lf 50033081294923)) (node (lf 1810593) (lf 1071946882073083940) (lf 1810593) (lf 1810593)) (node (lf 3490079) (lf 108861987143702) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 22541666164741) (lf 3244331) (lf 7453232285785140805654) (lf 22541666164741)) (node (lf 3154436111) (lf 7822131135164449013776) (lf 1107996572296069194) (lf 3154436111)) (node (lf 12249052440094493458500) (lf 9297996778346138517550) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 66528037642313) (lf 1071947978161569825) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11879456911) (lf 3391829) (lf 909824991599083570) (lf 11879456911)) (node (lf 16443154597) (lf 9371657641756916432920) (lf 16443154597) (lf 16443154597)) (node (lf 16174948553) (lf 9372026953419035902006) (lf 16174948553) (lf 16174948553)) (node (lf 132507192107217) (lf 1157555960211685458) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 102815008776339) (lf 3277179) (lf 7748515306650433257508) (lf 102815008776339)) (node (lf 1126004373065261210) (lf 7896107269240841109532) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 135804653068439) (lf 141303082745889) (lf 135804653068439) (lf 135804653068439)) (node (lf 1702428837122097210) (lf 7748434226463977652232) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 161631833489447) (lf 1135002771931029550) (lf 7453367409167124955186) (lf 161631833489447)) (node (lf 680003) (lf 7600842277067709333544) (lf 680003) (lf 680003)) (node (lf 8389369885) (lf 90170759266340) (lf 8389369885) (lf 8389369885)) (node (lf 3293443) (lf 891810592284098574) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1138699) (lf 3359031) (lf 8781532967083465801750) (lf 1138699)) (node (lf 7583703087) (lf 8043564121643404345360) (lf 1099009164250611822) (lf 7583703087)) (node (lf 14832738501) (lf 8855392014166615818286) (lf 14832738501) (lf 14832738501)) (node (lf 68727060930637) (lf 1044932980890206258) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14295441555) (lf 3440993) (lf 111063963222090) (lf 14295441555)) (node (lf 101717107957911) (lf 9297996766251510611992) (lf 101717107957911) (lf 101717107957911)) (node (lf 1744981) (lf 9298239979323086733370) (lf 1744981) (lf 1744981)) (node (lf 1675405039931916340) (lf 1157560360137310318) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1286299) (lf 711647910458277904) (lf 8781559996377811468324) (lf 1286299)) (node (lf 16980091053) (lf 6420223629252828135454) (lf 16980091053) (lf 16980091053)) (node (lf 8120901705) (lf 1157507577135939598) (lf 8120901705) (lf 8120901705)) (node (lf 114852675792889672658419772) (lf 1107994369112064008) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 57728185999369) (lf 1117002666804314179) (lf 8560199075189475590194) (lf 57728185999369)) (node (lf 14430052551) (lf 9371783751342576058408) (lf 14430052551) (lf 14430052551)) (node (lf 8523604047) (lf 115459526705234) (lf 8523604047) (lf 8523604047)) (node (lf 3211535) (lf 945864782929084430) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11611119761) (lf 3227973) (lf 8707809041183276679190) (lf 11611119761)) (node (lf 16174686353) (lf 7822320286348798918672) (lf 9224471026222716846154) (lf 16174686353)) (node (lf 131405666967755) (lf 9371783757939645825076) (lf 131405666967755) (lf 131405666967755)) (node (lf 1135039063399170220) (lf 1157554859760517188) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 47832447000599) (lf 3244397) (lf 1071972170370760786) (lf 47832447000599)) (node (lf 3825639465) (lf 9372026936926361485336) (lf 3825639465) (lf 3825639465)) (node (lf 16443416787) (lf 9372026965513663807564) (lf 16443416787) (lf 16443416787)) (node (lf 1684415537923153974) (lf 891795198718427144) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 7010483411371519295630) (lf 963857187447791646) (lf 8781451911086266007590) (lf 7010483411371519295630)) (node (lf 12819292319) (lf 7379517371482252951582) (lf 12819292319) (lf 12819292319)) (node (lf 67626072694859) (lf 1044923633766301710) (lf 67626072694859) (lf 67626072694859)) (node (lf 69826975227967) (lf 9076473702282449567758) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 8560118009301034123428) (lf 1135039055815114819) (lf 1044943978355294276) (lf 8560118009301034123428)) (node (lf 128107668906183) (lf 8855401018067335692328) (lf 128107668906183) (lf 128107668906183)) (node (lf 761937) (lf 801730896981164065) (lf 761937) (lf 761937)) (node (lf 3473689) (lf 9002956941965119864846) (lf 3473689) (lf 3473689)))) (node (node (node (lf 9961593105863934074890) (lf 3391821) (lf 1098968479367594020) (lf 9961593105863934074890)) (node (lf 64324987412517) (lf 9371927853336512643088) (lf 64324987412517) (lf 64324987412517)) (node (lf 5436465229) (lf 9371864823832450269238) (lf 5436465229) (lf 5436465229)) (node (lf 17114718415) (lf 134153707462772) (lf 17114718415) (lf 17114718415))) (node (node (lf 48929945346057) (lf 3178869) (lf 7231871364596804927524) (lf 48929945346057)) (node (lf 4094124083) (lf 9371720694350722990108) (lf 4094124083) (lf 4094124083)) (node (lf 12618104422856315822102) (lf 9372026969911710318676) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 113643749955258445950812216) (lf 891802895299936264) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 24741763391493) (lf 927836086473351212) (lf 1126008769634844710) (lf 24741763391493)) (node (lf 1564849) (lf 8855364983772758523934) (lf 1564849) (lf 1564849)) (node (lf 138003407855771) (lf 1157522970835828758) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105473) (lf 891802895702589454) (lf 2105473) (lf 2105473))) (node (node (lf 7315365933) (lf 6346382602065745772560) (lf 9002956971651933814852) (lf 7315365933)) (node (lf 12175256455500754599946) (lf 9371927868729675431980) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2105553) (lf 801732001794506790) (lf 2105553) (lf 2105553)) (node (lf 3260709) (lf 1062934184521990166) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 548875) (lf 3227943) (lf 6125057705276382412822) (lf 548875)) (node (lf 12684992677) (lf 7600761199080276983824) (lf 9224416979728653418564) (lf 12684992677)) (node (lf 119860593524939) (lf 7600878309163263246382) (lf 119860593524939) (lf 119860593524939)) (node (lf 2023657) (lf 108862792278054) (lf 2023657) (lf 2023657))) (node (node (lf 927828394321764490) (lf 3440975) (lf 108862792482854) (lf 927828394321764490)) (node (lf 12416622771) (lf 6420169582758764707864) (lf 12416622771) (lf 12416622771)) (node (lf 7583965261) (lf 7896161326730020814902) (lf 7583965261) (lf 7583965261)) (node (lf 1974385) (lf 141304023007354) (lf 1974385) (lf 1974385))) (node (node (lf 12416393367) (lf 3277175) (lf 8781397866791225835556) (lf 12416393367)) (node (lf 11585104751533025091634) (lf 9297942725255005323292) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 135804250415303) (lf 9150666044325327929434) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905641238745) (lf 9224110701968642834440) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1315079681179164676) (lf 1144008871808360492) (lf 9076707902657212792870) (lf 1315079681179164676)) (node (lf 1548449) (lf 8855401012569777553438) (lf 1548449) (lf 1548449)) (node (lf 9224371956933029609626) (lf 909815645481811990) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105599) (lf 8781388847497343172622) (lf 2105599) (lf 2105599)))) (node (node (node (lf 9740205152083120300036) (lf 3457325) (lf 891810592820969494) (lf 9740205152083120300036)) (node (lf 131403384938639) (lf 7379454313390888255504) (lf 1098993771087822930) (lf 131403384938639)) (node (lf 130306155323595) (lf 9150485876150976970798) (lf 130306155323595) (lf 130306155323595)) (node (lf 1621361844068098088) (lf 1157559255793827878) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 1269907) (lf 3359063) (lf 1107983375203745842) (lf 1269907)) (node (lf 65424767508503) (lf 9371702677753190219800) (lf 65424767508503) (lf 65424767508503)) (node (lf 1522263958689046594) (lf 9298077849736501100602) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 9445818464107210014896) (lf 1157559260223012968) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 6862900449933387776138) (lf 3441021) (lf 909835987386449956) (lf 6862900449933387776138)) (node (lf 8389107771) (lf 7896134290838605381660) (lf 8389107771) (lf 8389107771)) (node (lf 9076770979996205891734) (lf 882794046778015752) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139654890217658) (lf 891820487486242824) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 12282355879) (lf 1144014369366499382) (lf 9002893911361545863218) (lf 12282355879)) (node (lf 11953832472922519257092) (lf 9297942731852075089960) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 14832804045) (lf 107762945310788) (lf 14832804045) (lf 14832804045)) (node (lf 3416479) (lf 8781451897892126474254) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1269899) (lf 3506491) (lf 1044943975268286486) (lf 1269899)) (node (lf 7583703081) (lf 7896026197850478526480) (lf 8560235117180634153034) (lf 7583703081)) (node (lf 61028331806795) (lf 9298122879135705120814) (lf 61028331806795) (lf 61028331806795)) (node (lf 1639378441600868396) (lf 1157555958064201778) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 14295474329) (lf 3162467) (lf 134153707405428) (lf 14295474329)) (node (lf 135801968320663) (lf 9371864807339775852568) (lf 135801968320663) (lf 135801968320663)) (node (lf 12544200349672429731908) (lf 9371864833728054919240) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 138555110105300) (lf 1157562559697469558) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 34636696838159) (lf 1143993478645571600) (lf 8781596025174830497828) (lf 34636696838159)) (node (lf 4228309039) (lf 7895963155152276619294) (lf 4228309039) (lf 4228309039)) (node (lf 16711885015) (lf 738678859104550926) (lf 16711885015) (lf 16711885015)) (node (lf 139105067245789) (lf 9076743914961557405704) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 101716168335525) (lf 963883575726948419) (lf 9224281861844227407922) (lf 101716168335525)) (node (lf 57729259970569) (lf 9371846801737359360040) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114587355) (lf 141303083122796) (lf 17114587355) (lf 17114587355)) (node (lf 3440913) (lf 1107994369514717198) (lf 3440913) (lf 3440913)))) (node (node (node (lf 112160656195722) (lf 3408201) (lf 9224434968838395494422) (lf 112160656195722)) (node (lf 168229171789875) (lf 9298077826646756917264) (lf 9076843034835289964626) (lf 168229171789875)) (node (lf 131406606491851) (lf 7600896327959819272246) (lf 131406606491851) (lf 131406606491851)) (node (lf 69826438094895) (lf 1126007667640188996) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 118207768879251) (lf 3244399) (lf 1099005862762938472) (lf 118207768879251)) (node (lf 12416639157) (lf 7822131141761518780444) (lf 12416639157) (lf 12416639157)) (node (lf 14832804037) (lf 9371909873022863589454) (lf 14832804037) (lf 14832804037)) (node (lf 16712130775) (lf 882790198487318536) (lf 16712130775) (lf 16712130775))) (node (node (lf 1318945) (lf 783718698635870248) (lf 8560172046994641551398) (lf 1318945)) (node (lf 516157) (lf 9371765731446508404766) (lf 516157) (lf 516157)) (node (lf 138003542139091) (lf 1157555955648282638) (lf 138003542139091) (lf 138003542139091)) (node (lf 140204578889967) (lf 882790198889971726) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 3959808045) (lf 5756068777307456864272) (lf 1126008771648110660) (lf 3959808045)) (node (lf 128106595131529) (lf 9372080988917983051816) (lf 128106595131529) (lf 128106595131529)) (node (lf 1827033) (lf 108862657298465) (lf 1827033) (lf 1827033)) (node (lf 3440925) (lf 9003083042754686468110) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 2483101701) (lf 3408169) (lf 7748371183765775745046) (lf 2483101701)) (node (lf 1062952877965025444) (lf 8855139796094808195088) (lf 9224444001326417690692) (lf 1062952877965025444)) (node (lf 119860593516682) (lf 9150404811357684154414) (lf 119860593516682) (lf 119860593516682)) (node (lf 1958087) (lf 945847192018108454) (lf 1958087) (lf 1958087))) (node (node (lf 1187857) (lf 3162451) (lf 1062940781860192294) (lf 1187857)) (node (lf 134702322573477) (lf 6198817661073102192664) (lf 134702322573477) (lf 134702322573477)) (node (lf 7583965201) (lf 8855401025763917086774) (lf 7583965201) (lf 7583965201)) (node (lf 62129856913489) (lf 1157555959674814538) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14563877001) (lf 3424633) (lf 7748434241857140441124) (lf 14563877001)) (node (lf 105015911276699) (lf 7896026204447548293148) (lf 105015911276699) (lf 105015911276699)) (node (lf 135804653068499) (lf 9372063002007264231514) (lf 135804653068499) (lf 135804653068499)) (node (lf 9445854496202495295672) (lf 7748380183268449107976) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 11544101029) (lf 918829986596020270) (lf 9002956955159259398182) (lf 11544101029)) (node (lf 2105529) (lf 9371927861033094037534) (lf 2105529) (lf 2105529)) (node (lf 8389369947) (lf 1071945232067444758) (lf 8389369947) (lf 8389369947)) (node (lf 3162371) (lf 7453232281387094294542) (lf 3162371) (lf 3162371)))) (node (node (node (lf 110512261177481) (lf 3227955) (lf 8707664925995200561174) (lf 110512261177481)) (node (lf 1071961176731410574) (lf 7895981161854204739600) (lf 1071984267951456360) (lf 1071961176731410574)) (node (lf 130306960629963) (lf 7896134300734210031662) (lf 130306960629963) (lf 130306960629963)) (node (lf 16712016073) (lf 882803394304573490) (lf 16712016073) (lf 16712016073))) (node (node (lf 12013723795) (lf 3359067) (lf 945863684222763076) (lf 12013723795)) (node (lf 65424633258007) (lf 8855220865286147522584) (lf 65424633258007) (lf 65424633258007)) (node (lf 118211795902611) (lf 9298086856935755857978) (lf 118211795902611) (lf 118211795902611)) (node (lf 2007157) (lf 1157562558757945448) (lf 2007157) (lf 2007157))) (node (node (lf 8043618171440365453450) (lf 3359103) (lf 1071965573972082724) (lf 8043618171440365453450)) (node (lf 8389107757) (lf 9371900838335818137628) (lf 8389107757) (lf 8389107757)) (node (lf 5973401685) (lf 1044923633363648520) (lf 5973401685) (lf 5973401685)) (node (lf 2072701) (lf 8781532959386884407304) (lf 2072701) (lf 2072701))) (node (node (lf 57727112241189) (lf 981886979388497978) (lf 945864785345003570) (lf 57727112241189)) (node (lf 116561924391109) (lf 7822239234749645635624) (lf 116561924391109) (lf 116561924391109)) (node (lf 6376087639) (lf 13288816769) (lf 6376087639) (lf 6376087639)) (node (lf 3514795) (lf 7453367389375915655182) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13624369291) (lf 3408193) (lf 1107994370051588118) (lf 13624369291)) (node (lf 11879702673) (lf 7600896307069098344464) (lf 9076743951245441122378) (lf 11879702673)) (node (lf 61028197556239) (lf 9371927869829187059758) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104396091565) (lf 108864805806148) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 116558702772370) (lf 3309923) (lf 1044946174559977546) (lf 116558702772370)) (node (lf 9076626847213796245654) (lf 7896161310237346398232) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134704738771155) (lf 9298239987019668127816) (lf 134704738771155) (lf 134704738771155)) (node (lf 1135043461982617780) (lf 891790800671850504) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 10551960982613844549646) (lf 1143997876692082712) (lf 9076870031144286797860) (lf 10551960982613844549646)) (node (lf 8523341871) (lf 6862972508620426952734) (lf 8523341871) (lf 8523341871)) (node (lf 14564368537) (lf 801729253887852558) (lf 14564368537) (lf 14564368537)) (node (lf 9445872510601273245884) (lf 693636815516778510) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 128104447402121) (lf 1135020364117164099) (lf 9224317890641246437426) (lf 128104447402121)) (node (lf 12101532530700077006856) (lf 8855364989270316662824) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 14967038111) (lf 141303619993716) (lf 14967038111) (lf 14967038111)) (node (lf 3211543) (lf 8781559984283183562766) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1171471) (lf 3539273) (lf 882795697253416996) (lf 1171471)) (node (lf 102266796671155) (lf 9298086833846011674640) (lf 9003074085033454960744) (lf 102266796671155)) (node (lf 131405532684431) (lf 9150422830154240180278) (lf 131405532684431) (lf 131405532684431)) (node (lf 1648386740299874350) (lf 115462009790546) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 118209782210711) (lf 3375473) (lf 1126029659550466156) (lf 118209782210711)) (node (lf 12416622761) (lf 9297870667660967264284) (lf 12416622761) (lf 12416622761)) (node (lf 1761367) (lf 9372062995410194464846) (lf 1761367) (lf 1761367)) (node (lf 1144050661371592886) (lf 1044919785072951304) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 270353) (lf 927833887450095656) (lf 909835987520667686) (lf 270353)) (node (lf 466993) (lf 9297996769550045495326) (lf 466993) (lf 466993)) (node (lf 122610245066955) (lf 1157562552718147598) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204578824383) (lf 1062934183985119246) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 163831125229612) (lf 6715299469142098378768) (lf 8781560013969997512772) (lf 163831125229612)) (node (lf 8560262142083443769480) (lf 9371765739143089799212) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1810649) (lf 1044925280483049505) (lf 1810649) (lf 1810649)) (node (lf 3408159) (lf 747682210605482006) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1122313) (lf 3522857) (lf 9224110709665224228886) (lf 1122313)) (node (lf 7449485359) (lf 6198817656675055681552) (lf 1062960576022282314) (lf 7449485359)) (node (lf 59928551710789) (lf 8043618181331607306286) (lf 59928551710789) (lf 59928551710789)) (node (lf 1630375) (lf 1044926381672955942) (lf 1630375) (lf 1630375))) (node (node (lf 82209907429036952849072136) (lf 3293523) (lf 1125991176643493926) (lf 82209907429036952849072136)) (node (lf 12685058213) (lf 7895918115857467949080) (lf 12685058213) (lf 12685058213)) (node (lf 14027432137) (lf 9298140897932261146678) (lf 14027432137) (lf 14027432137)) (node (lf 111225898279995991730552880) (lf 1157562556744679498) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 102814874558611) (lf 3195259) (lf 9224173767756588924964) (lf 102814874558611)) (node (lf 855787295844221082) (lf 8043618171436002656284) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 135804116164759) (lf 9372081032898448162936) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727731871803) (lf 7231925392399170682888) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 30239724216359) (lf 981880382318731310) (lf 9003083055948826001446) (lf 30239724216359)) (node (lf 9445588753034933305504) (lf 9372080983420424912926) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241820701) (lf 1157560354231730198) (lf 6241820701) (lf 6241820701)) (node (lf 3252619) (lf 9076545759876487626766) (lf 3252619) (lf 3252619)))) (node (node (node (lf 109962438246537) (lf 3375413) (lf 7748515298953851863062) (lf 109962438246537)) (node (lf 3288719405) (lf 7600842263873569800208) (lf 1071986466974711916) (lf 3288719405)) (node (lf 14027432133) (lf 9298086850338686091310) (lf 14027432133) (lf 14027432133)) (node (lf 136904835670185) (lf 945853783786012705) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 14161436819) (lf 3318163) (lf 1098986071553638468) (lf 14161436819)) (node (lf 93694038668630720082395158) (lf 9150404799263056248856) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 117661972979858) (lf 9150566947541339553850) (lf 117661972979858) (lf 117661972979858)) (node (lf 68727329169461) (lf 1157562559026380908) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 156136825421853) (lf 3473791) (lf 7748542328248197529636) (lf 156136825421853)) (node (lf 16980091067) (lf 9372026939125384740892) (lf 16980091067) (lf 16980091067)) (node (lf 5973385289) (lf 1157559253780561928) (lf 5973385289) (lf 5973385289)) (node (lf 68727732019293) (lf 1062958372838277128) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 57727112241161) (lf 1144016568389754938) (lf 1107994371930636338) (lf 57727112241161)) (node (lf 14228750533) (lf 9297978760649094119464) (lf 14228750533) (lf 14228750533)) (node (lf 6376054863) (lf 111061010227274) (lf 6376054863) (lf 6376054863)) (node (lf 3211529) (lf 9076680867865308987406) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11611119755) (lf 3522881) (lf 9076707893861119770646) (lf 11611119755)) (node (lf 16174686381) (lf 9297996761853464100880) (lf 9224416983027188301898) (lf 16174686381)) (node (lf 12322920488879407095822) (lf 9372062977818008420398) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 138554573168812) (lf 945863679390810145) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 1237015) (lf 3309929) (lf 1107996569343279178) (lf 1237015)) (node (lf 3825655849) (lf 9298140881439586730008) (lf 3825655849) (lf 3825655849)) (node (lf 14832804051) (lf 7896161338824648720460) (lf 14832804051) (lf 14832804051)) (node (lf 66528440148023) (lf 8707502788712033533960) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 105014032031887) (lf 783713201077731358) (lf 7453286337776762372134) (lf 105014032031887)) (node (lf 12819325087) (lf 8043564129339985739806) (lf 12819325087) (lf 12819325087)) (node (lf 1794139) (lf 909815644944941070) (lf 1794139) (lf 1794139)) (node (lf 69827243663455) (lf 891795199121080334) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 128105521160357) (lf 1080983764853276739) (lf 9224471013028577312818) (lf 128105521160357)) (node (lf 128106595147973) (lf 8855392010868080934952) (lf 128106595147973) (lf 128106595147973)) (node (lf 778333) (lf 141304022646906) (lf 778333) (lf 778333)) (node (lf 3375385) (lf 8560235084195285319694) (lf 3375385) (lf 3375385)))) (node (node (node (lf 43433863553039) (lf 3293515) (lf 1044925283839049764) (lf 43433863553039)) (node (lf 1482805) (lf 9371900831738748370960) (lf 1482805) (lf 1482805)) (node (lf 8781650092566125297806) (lf 8855337975369133785142) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203907735759) (lf 141303083483244) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 963870386419859607) (lf 3482023) (lf 1108019659087462516) (lf 963870386419859607)) (node (lf 16711622825) (lf 7822176177757792567324) (lf 16711622825) (lf 16711622825)) (node (lf 65426781003799) (lf 9150548947436481200212) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528440393785) (lf 6125057697579801018376) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1319057) (lf 1144006672785104936) (lf 1071965574106300454) (lf 1319057)) (node (lf 96718788214909369626001440) (lf 8855337962174994251806) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 138003676356763) (lf 747686058896179222) (lf 138003676356763) (lf 138003676356763)) (node (lf 9445881521099733975230) (lf 1125984578768420878) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1417261) (lf 7822104113566684741648) (lf 8560235113882099269700) (lf 1417261)) (node (lf 50032947060747) (lf 8043699245025388494892) (lf 50032947060747) (lf 50032947060747)) (node (lf 1777873) (lf 1157555957124677668) (lf 1777873) (lf 1777873)) (node (lf 3522847) (lf 909811797191114774) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 22541666230281) (lf 3260715) (lf 7748380190965030502422) (lf 22541666230281)) (node (lf 7449468967) (lf 8043492064049366286352) (lf 1126010970805583946) (lf 7449468967)) (node (lf 12249124497688531386436) (lf 9371783754641110941742) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 66528037642281) (lf 1071947981584711718) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11879456905) (lf 3424597) (lf 945853788618113074) (lf 11879456905)) (node (lf 9002857885867424759972) (lf 6715371531134182948888) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027399313) (lf 9372062982216054931510) (lf 14027399313) (lf 14027399313)) (node (lf 132507192107185) (lf 1157560358258262098) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 120407194820755) (lf 3342715) (lf 8560172045895129923620) (lf 120407194820755)) (node (lf 1126003273486450842) (lf 8855337961075482624028) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 135804116066455) (lf 725157614459142152) (lf 135804116066455) (lf 135804116066455)) (node (lf 1702429936633724986) (lf 8560090965708674318344) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 161631833538599) (lf 1144009971319988270) (lf 7748515314347014651954) (lf 161631833538599)) (node (lf 1613893) (lf 7822203205952626606120) (lf 1613893) (lf 1613893)) (node (lf 14832853205) (lf 91270270894118) (lf 14832853205) (lf 14832853205)) (node (lf 3318163) (lf 7453286324582622838798) (lf 3318163) (lf 3318163)))) (node (node (node (lf 122891) (lf 3424567) (lf 9076680872263355498518) (lf 122891)) (node (lf 3288703017) (lf 8855220860888101011472) (lf 1108016363505369198) (lf 3288703017)) (node (lf 15906480325) (lf 9298113871936450363438) (lf 15906480325) (lf 15906480325)) (node (lf 68727060930605) (lf 1157552659529269298) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12147990675) (lf 3473761) (lf 115462009733202) (lf 12147990675)) (node (lf 105015642841255) (lf 9371783742546483036184) (lf 105015642841255) (lf 105015642841255)) (node (lf 48933972369477) (lf 9372026955618059157562) (lf 48933972369477) (lf 48933972369477)) (node (lf 1675407238955171892) (lf 1157562559160598638) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 14832345243) (lf 756683906732064784) (lf 9002920925262728740900) (lf 14832345243)) (node (lf 1564735) (lf 6715371534432717832222) (lf 1564735) (lf 1564735)) (node (lf 5973286937) (lf 84671925067790) (lf 5973286937) (lf 5973286937)) (node (lf 114852675792889672658288700) (lf 1126008767621578760) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 89462576903014139050622984) (lf 1144024264971190339) (lf 8707773027779420438578) (lf 89462576903014139050622984)) (node (lf 14430101703) (lf 7600959370658021179432) (lf 14430101703) (lf 14430101703)) (node (lf 6375989279) (lf 141301338292306) (lf 6375989279) (lf 6375989279)) (node (lf 3244303) (lf 1044943974731415566) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13758603409) (lf 3260741) (lf 8781596017478249103382) (lf 13758603409)) (node (lf 1466419) (lf 7896107262643771342864) (lf 9224480033421971603530) (lf 1466419)) (node (lf 114912858300559) (lf 9371864822732938641460) (lf 114912858300559) (lf 114912858300559)) (node (lf 1957999) (lf 1071964470836232225) (lf 1957999) (lf 1957999))) (node (node (lf 47832447049751) (lf 3309933) (lf 1108000967389790290) (lf 47832447049751)) (node (lf 8120639541) (lf 9372080980121890029592) (lf 8120639541) (lf 8120639541)) (node (lf 134704738771141) (lf 9372062994310682837068) (lf 134704738771141) (lf 134704738771141)) (node (lf 1684412239320891446) (lf 7453160220494521352200) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 8191075032088930599054) (lf 1080950779504255006) (lf 9002812839971183280166) (lf 8191075032088930599054)) (node (lf 17114325175) (lf 7822239229252087496734) (lf 17114325175) (lf 17114325175)) (node (lf 104576584825608357357961290) (lf 1157552657113350158) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 115457138711704186634747998) (lf 9224047654872394416142) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 8560081976655523119240) (lf 1144046255204073539) (lf 1062958376864809028) (lf 8560081976655523119240)) (node (lf 119310502125705) (lf 9298122875837170237480) (lf 119310502125705) (lf 119310502125705)) (node (lf 729169) (lf 801730902282879012) (lf 729169) (lf 729169)) (node (lf 3490073) (lf 9224317870850037137422) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9961593105864873598986) (lf 3457357) (lf 1107975678622351396) (lf 9961593105864873598986)) (node (lf 64325255864357) (lf 9298239956233342550032) (lf 64325255864357) (lf 64325255864357)) (node (lf 5436465225) (lf 7822347328837284118582) (lf 5436465225) (lf 5436465225)) (node (lf 17114718383) (lf 135253218738209) (lf 17114718383) (lf 17114718383))) (node (node (lf 10330573028833030774806) (lf 3277173) (lf 891803996690628644) (lf 10330573028833030774806)) (node (lf 8254890043) (lf 6862972507520915324956) (lf 8254890043) (lf 8254890043)) (node (lf 12618104422856248672278) (lf 9372081013107238862932) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 113643749955258445145505848) (lf 7453223270889304653832) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 29139809902597) (lf 981879282807103532) (lf 7748542329347709157414) (lf 29139809902597)) (node (lf 1564833) (lf 9371873817837565493278) (lf 1564833) (lf 1564833)) (node (lf 138003407790235) (lf 882794047717539862) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056895) (lf 7453223274187839537166) (lf 1056895) (lf 1056895))) (node (node (lf 11068532865974057410596) (lf 6641530507245635469328) (lf 9076743947946906239044) (lf 11068532865974057410596)) (node (lf 120410416455883) (lf 9372026947921477763116) (lf 120410416455883) (lf 120410416455883)) (node (lf 1712289) (lf 1157522971909570598) (lf 1712289) (lf 1712289)) (node (lf 3309861) (lf 1071941383776747542) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 141841429250052) (lf 3260711) (lf 6567779563046216957974) (lf 141841429250052)) (node (lf 130304812884133) (lf 7822122127965194256400) (lf 9003074065242245660740) (lf 130304812884133)) (node (lf 981897982156300426) (lf 7822239238048180518958) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1908935) (lf 141300533084198) (lf 1908935) (lf 1908935))) (node (node (lf 927837190414786698) (lf 3457359) (lf 909818394529316902) (lf 927837190414786698)) (node (lf 103915996995749) (lf 7600761203478323494936) (lf 103915996995749) (lf 103915996995749)) (node (lf 5436448785) (lf 8855392018564662329398) (lf 5436448785) (lf 5436448785)) (node (lf 62129856946281) (lf 945866983227408458) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14563877015) (lf 3309943) (lf 7231925407792333471780) (lf 14563877015)) (node (lf 103916399648923) (lf 9371729701549977747484) (lf 103916399648923) (lf 103916399648923)) (node (lf 119311441649815) (lf 9298239996915272777818) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445854497302812360920) (lf 6567788562548890320904) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1315079681447600132) (lf 819750794189783086) (lf 9224281855247157641254) (lf 1315079681447600132)) (node (lf 2105533) (lf 9371909846634584522782) (lf 2105533) (lf 2105533)) (node (lf 1810525) (lf 1157536164975558678) (lf 1810525) (lf 1810525)) (node (lf 2105597) (lf 6567788565847425204238) (lf 2105597) (lf 2105597)))) (node (node (node (lf 9740205152083657170948) (lf 3506477) (lf 7453286328980669349910) (lf 9740205152083657170948)) (node (lf 855780697969049742) (lf 7600815242275805528080) (lf 1108000970342580306) (lf 855780697969049742)) (node (lf 14027432139) (lf 9298059828740921819182) (lf 14027432139) (lf 14027432139)) (node (lf 1621357445551554600) (lf 1157560355305472038) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 1466515) (lf 3424599) (lf 1125997773713260594) (lf 1466515)) (node (lf 65425170161715) (lf 7600842268271616311320) (lf 65425170161715) (lf 65425170161715)) (node (lf 1522266157712302146) (lf 9371864826031473524794) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 9445818464107209818288) (lf 1108013059601661985) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 8043492070650799079562) (lf 3473789) (lf 945864784405479460) (lf 8043492070650799079562)) (node (lf 4094074909) (lf 8855364982673246896156) (lf 4094074909) (lf 4094074909)) (node (lf 9076798002144061472918) (lf 108862456791048) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1144052860663316666) (lf 7453367386077380771848) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 100067236446375) (lf 927843783054745658) (lf 9076680887656518287410) (lf 100067236446375)) (node (lf 11953868501719538221060) (lf 9371729708147047514152) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16980353237) (lf 141300398768196) (lf 16980353237) (lf 16980353237)) (node (lf 3449251) (lf 9076599803072016171022) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1663115) (lf 3522875) (lf 1062958373777801238) (lf 1663115)) (node (lf 7583703057) (lf 9297978747454954586128) (lf 8707809069770579001418) (lf 7583703057)) (node (lf 44535523139599) (lf 9371909855430677545006) (lf 44535523139599) (lf 44535523139599)) (node (lf 1639371844329504812) (lf 1157560356110778418) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 14295670937) (lf 3195235) (lf 135253219033206) (lf 14295670937)) (node (lf 7010591510958326464662) (lf 8855364980474223640600) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12544308438262711230546) (lf 9298086864632337252424) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 138555110105268) (lf 693632417067548680) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 52228882882575) (lf 783709902542848024) (lf 9002956954059747770404) (lf 52228882882575)) (node (lf 4228309023) (lf 8855193846986918133790) (lf 4228309023) (lf 4228309023)) (node (lf 14564384921) (lf 1157515273717448718) (lf 14564384921) (lf 14564384921)) (node (lf 9445872513900345131228) (lf 8781713103371979554824) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 92919941079177) (lf 981897974504865859) (lf 8560235103986494619698) (lf 92919941079177)) (node (lf 57730333745161) (lf 9371864816135868874792) (lf 57730333745161) (lf 57730333745161)) (node (lf 14967070879) (lf 130852689494126) (lf 14967070879) (lf 14967070879)) (node (lf 3457297) (lf 1126008768024231950) (lf 3457297) (lf 3457297)))) (node (node (node (lf 112161729937546) (lf 3424585) (lf 9224470997635414523926) (lf 112161729937546)) (node (lf 168229171806259) (lf 9371864802941729341456) (lf 9224416987425234813010) (lf 168229171806259)) (node (lf 122609439694991) (lf 7896044233139708969014) (lf 122609439694991) (lf 122609439694991)) (node (lf 1648386740367253582) (lf 1157562556342026308) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 118208171548823) (lf 3285391) (lf 1108013062017695848) (lf 118208171548823)) (node (lf 12416639145) (lf 7895918118056491204636) (lf 12416639145) (lf 12416639145)) (node (lf 16443482325) (lf 9298140911126400680014) (lf 16443482325) (lf 16443482325)) (node (lf 17114783959) (lf 108861987029000) (lf 17114783959) (lf 17114783959))) (node (node (lf 270367) (lf 819747495654899752) (lf 8781532975879558823974) (lf 270367)) (node (lf 516129) (lf 7600896314765679738910) (lf 516129) (lf 516129)) (node (lf 138003542139083) (lf 1157559254183215118) (lf 138003542139083) (lf 138003542139083)) (node (lf 140204578889951) (lf 108861987078158) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 3154485259) (lf 5829855753602429288464) (lf 7748542345840383574084) (lf 3154485259)) (node (lf 128107668906121) (lf 8043591158634331406380) (lf 128107668906121) (lf 128107668906121)) (node (lf 1827025) (lf 108862658322468) (lf 1827025) (lf 1827025)) (node (lf 3473693) (lf 9076870019049658892302) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 4630585349) (lf 3424553) (lf 8560027923010472411158) (lf 4630585349)) (node (lf 1433647) (lf 9150287701274697891856) (lf 9224480030123436720196) (lf 1433647)) (node (lf 1679437) (lf 9371765740242601426990) (lf 1679437) (lf 1679437)) (node (lf 1958055) (lf 1157540564095877158) (lf 1958055) (lf 1958055))) (node (node (lf 44531361898505) (lf 3195219) (lf 1071947981114949670) (lf 44531361898505)) (node (lf 16443154611) (lf 6420178589958019465240) (lf 16443154611) (lf 16443154611)) (node (lf 14027448525) (lf 9150548930943806783542) (lf 14027448525) (lf 14027448525)) (node (lf 62129722695761) (lf 1098989370558283850) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7969822190145161576584) (lf 3449251) (lf 8560090981101837107236) (lf 7969822190145161576584)) (node (lf 138001528610995) (lf 8855256896282189807644) (lf 138001528610995) (lf 138001528610995)) (node (lf 122609976631447) (lf 9372081016405773746266) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056315) (lf 8560036922513145774088) (lf 2056315) (lf 2056315))) (node (node (lf 12080971941) (lf 927837185984978990) (lf 9076743931454231822374) (lf 12080971941)) (node (lf 1450145) (lf 9298239963929923944478) (lf 1450145) (lf 1450145)) (node (lf 6241869853) (lf 1157555956185153558) (lf 6241869853) (lf 6241869853)) (node (lf 3187075) (lf 7748380186566983991310) (lf 3187075) (lf 3187075)))) (node (node (node (lf 110512261243017) (lf 3277107) (lf 8781451902290172985366) (lf 110512261243017)) (node (lf 8781505959783715618958) (lf 8043555114444149587984) (lf 1099005865715728488) (lf 8781505959783715618958)) (node (lf 14832738507) (lf 8043708253324154880046) (lf 14832738507) (lf 14832738507)) (node (lf 16712016041) (lf 108863597846578) (lf 16712016041) (lf 16712016041))) (node (node (lf 14161207443) (lf 3391835) (lf 1044942876025094212) (lf 14161207443)) (node (lf 34638307581975) (lf 7600878297068635340824) (lf 34638307581975) (lf 34638307581975)) (node (lf 120410953375891) (lf 9371873833230728282170) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727597867093) (lf 1157555961956515948) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 8043618172539877081226) (lf 3383707) (lf 1098987171736354852) (lf 8043618172539877081226)) (node (lf 8389107741) (lf 8855419025868775440412) (lf 8389107741) (lf 8389107741)) (node (lf 5973401673) (lf 1157552656710696968) (lf 5973401673) (lf 5973401673)) (node (lf 68727732084845) (lf 909835985507401736) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 26940786663433) (lf 1080966172667043898) (lf 1044943977147334706) (lf 26940786663433)) (node (lf 116561924391109) (lf 7896026211044618059816) (lf 116561924391109) (lf 116561924391109)) (node (lf 6376087631) (lf 17248600218) (lf 6376087631) (lf 6376087631)) (node (lf 3547567) (lf 7748515294555805351950) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10537279627) (lf 3440961) (lf 1126008768561102870) (lf 10537279627)) (node (lf 16174686383) (lf 7822257235954015617040) (lf 9224317903835385970762) (lf 16174686383)) (node (lf 12322920488879407095882) (lf 9150666020136072118318) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 132507057627309) (lf 108864805544004) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 116560313385106) (lf 3342691) (lf 1062960573069492298) (lf 116560313385106)) (node (lf 9076653869361651826838) (lf 9371900836136794882072) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564368595) (lf 9372026963314640552008) (lf 14564368595) (lf 14564368595)) (node (lf 2023543) (lf 7453124191697502322696) (lf 2023543) (lf 2023543))) (node (node (lf 86441664369572614550765582) (lf 783712101566103580) (lf 9224443983734231646244) (lf 86441664369572614550765582)) (node (lf 8523341855) (lf 7379481342685233922078) (lf 8523341855) (lf 8523341855)) (node (lf 16711885001) (lf 1157522970298957838) (lf 16711885001) (lf 16711885001)) (node (lf 2089087) (lf 6124994650483552600078) (lf 2089087) (lf 2089087))) (node (node (lf 97318121808009) (lf 1144027563506122819) (lf 8707908135768241799218) (lf 97318121808009)) (node (lf 12101532535098593320968) (lf 9298086847040151207976) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 17114587343) (lf 135250736005238) (lf 17114587343) (lf 17114587343)) (node (lf 3277079) (lf 9002920913168100835342) (lf 3277079) (lf 3277079)))) (node (node (node (lf 17043571204107) (lf 3195211) (lf 108862658265124) (lf 17043571204107)) (node (lf 100067639189650) (lf 7896161305839299887120) (lf 9224435013918372233320) (lf 100067639189650)) (node (lf 131406606491791) (lf 9297996782744185028662) (lf 131406606491791) (lf 131406606491791)) (node (lf 17114734831) (lf 141301338652754) (lf 17114734831) (lf 17114734831))) (node (node (lf 819742003801809042) (lf 3408241) (lf 1099009161297821806) (lf 819742003801809042)) (node (lf 12416622745) (lf 9371657643955939688476) (lf 12416622745) (lf 12416622745)) (node (lf 65426915254355) (lf 9372081009808703979598) (lf 65426915254355) (lf 65426915254355)) (node (lf 2039929) (lf 1071941382837223432) (lf 2039929) (lf 2039929))) (node (node (lf 1319071) (lf 963862685005930536) (lf 945864784539697190) (lf 1319071)) (node (lf 1056825) (lf 9371783745845017919518) (lf 1056825) (lf 1056825)) (node (lf 138003676356819) (lf 88521022029846) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578693311) (lf 1071941383239876622) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 163830319906826) (lf 6862873421732043227152) (lf 9002920942854914785348) (lf 163830319906826)) (node (lf 8560262142083443753096) (lf 7527109346167288709164) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1810641) (lf 1157552658589745188) (lf 1810641) (lf 1810641)) (node (lf 3440927) (lf 801725406134026262) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 13745036271621) (lf 3162411) (lf 6567788570245471715350) (lf 13745036271621)) (node (lf 61026184060967) (lf 6862900443329807499280) (lf 1071967775277039690) (lf 61026184060967)) (node (lf 59929625469003) (lf 8855274920576303972398) (lf 59929625469003) (lf 59929625469003)) (node (lf 1108016365787725990) (lf 1157552658723962918) (lf 1108016365787725990) (lf 1108016365787725990))) (node (node (lf 10035389090458612408328) (lf 3342675) (lf 882803393834811442) (lf 10035389090458612408328)) (node (lf 134702859460773) (lf 8855148807692109463576) (lf 134702859460773) (lf 134702859460773)) (node (lf 16174948557) (lf 9371927874227233570870) (lf 16174948557) (lf 16174948557)) (node (lf 111225898279994892218925104) (lf 1157552661676752978) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 102814874558603) (lf 3219847) (lf 891820489365291044) (lf 102814874558603)) (node (lf 1126004373065261234) (lf 9297996768450533867548) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 135804653068487) (lf 10805788801) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827243499579) (lf 891810591881445384) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1324087980348211239) (lf 1080959575597277230) (lf 9076870032243798425638) (lf 1324087980348211239)) (node (lf 565315) (lf 6715398561528040243240) (lf 565315) (lf 565315)) (node (lf 8389369933) (lf 1157562553255018518) (lf 8389369933) (lf 8389369933)) (node (lf 3260675) (lf 9224119712466432475150) (lf 3260675) (lf 3260675)))) (node (node (node (lf 109962438312073) (lf 3391797) (lf 8560172038198548529174) (lf 109962438312073)) (node (lf 3288719401) (lf 7822203192758487072784) (lf 1108015263993741420) (lf 3288719401)) (node (lf 15906513101) (lf 9371873826633658515502) (lf 15906513101) (lf 15906513101)) (node (lf 1117024664621220008) (lf 945853789087875122) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 10537345171) (lf 3375457) (lf 1107993270808395844) (lf 10537345171)) (node (lf 93696104730989123407855654) (lf 9371765728147973521432) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119860996235410) (lf 9298140900131284402234) (lf 119860996235410) (lf 119860996235410)) (node (lf 1675407239156768852) (lf 1157559260625666158) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 1279072875734892573) (lf 3506559) (lf 8560199067492894195748) (lf 1279072875734892573)) (node (lf 12685058221) (lf 9372062967922403770396) (lf 12685058221) (lf 12685058221)) (node (lf 8120901717) (lf 1157560353292206088) (lf 8120901717) (lf 8120901717)) (node (lf 68727329366077) (lf 1071965572093034504) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 57727649128485) (lf 927851479636181059) (lf 1126008770440151090) (lf 57727649128485)) (node (lf 118211393167559) (lf 9371765736944066543656) (lf 118211393167559) (lf 118211393167559)) (node (lf 8523604055) (lf 141300801421386) (lf 8523604055) (lf 8523604055)) (node (lf 3293449) (lf 9224254820455253835790) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13758603403) (lf 3547567) (lf 9224281846451064619030) (lf 13758603403)) (node (lf 11879653521) (lf 9371783738148436525072) (lf 9003074068540780544074) (lf 11879653521)) (node (lf 12322920488879339945998) (lf 9372080992216517935150) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 131957301805228) (lf 945863682545041476) (lf 131957301805228) (lf 131957301805228))) (node (node (lf 30238650343447) (lf 3342697) (lf 1044950572606488658) (lf 30238650343447)) (node (lf 3825655833) (lf 9371927857734559154200) (lf 3825655833) (lf 3825655833)) (node (lf 134704470319301) (lf 9371900864724097204300) (lf 134704470319301) (lf 134704470319301)) (node (lf 69826975031351) (lf 9224011622776840503304) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 105014031999119) (lf 837756396606275614) (lf 7748434242956652068902) (lf 105014031999119)) (node (lf 17114325179) (lf 8855220868584682405918) (lf 17114325179) (lf 17114325179)) (node (lf 51133398278219) (lf 1157536164438687758) (lf 51133398278219) (lf 51133398278219)) (node (lf 69827243663423) (lf 7453160223793056235534) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 128104447385737) (lf 1144034160575987779) (lf 909835989533933636) (lf 128104447385737)) (node (lf 110514274869385) (lf 9298113868637915480104) (lf 110514274869385) (lf 110514274869385)) (node (lf 778329) (lf 747687700647411745) (lf 778329) (lf 778329)) (node (lf 3408153) (lf 8707809036785230168078) (lf 3408153) (lf 3408153)))) (node (node (node (lf 25840603750411) (lf 3342667) (lf 1062939682348564516) (lf 25840603750411)) (node (lf 31339638579237) (lf 8855419019271705673744) (lf 31339638579237) (lf 31339638579237)) (node (lf 8781650092566125265038) (lf 9150485880549023481910) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735727) (lf 130855172579438) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 963870386419851410) (lf 3506545) (lf 1126034057596977268) (lf 963870386419851410)) (node (lf 16711622809) (lf 9297915703657241051164) (lf 16711622809) (lf 16711622809)) (node (lf 12617996333166656897046) (lf 9298122900026426048596) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 66528440295513) (lf 6567779555349635563528) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1351717) (lf 783720897659125804) (lf 1098987171870572582) (lf 1351717)) (node (lf 1564861) (lf 9371864810638310735902) (lf 1564861) (lf 1564861)) (node (lf 138003407855819) (lf 1157516373765963798) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445881521099197104318) (lf 6125057700878335901710) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 7315267629) (lf 8043465042451602014224) (lf 8707809066472044118084) (lf 7315267629)) (node (lf 12175202411205714526218) (lf 9371864818334892130348) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 2105561) (lf 1157559255659610148) (lf 2105561) (lf 2105561)) (node (lf 3178789) (lf 945840594210144278) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 40133852274697) (lf 3309867) (lf 8560036930209727168534) (lf 40133852274697)) (node (lf 7449600047) (lf 8855148803294062952464) (lf 1044950575559278674) (lf 7449600047)) (node (lf 12249124504285802504266) (lf 7600959373956556062766) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 62129453998121) (lf 1071947979437228070) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 14026940553) (lf 3473749) (lf 1044932980420444210) (lf 14026940553)) (node (lf 1499191) (lf 7895963151853741735960) (lf 1499191) (lf 1499191)) (node (lf 16174948497) (lf 9372080996614564446262) (lf 16174948497) (lf 16174948497)) (node (lf 132507057856721) (lf 1157554862176436328) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 120407194820747) (lf 3375485) (lf 8707745998485074772004) (lf 120407194820747)) (node (lf 1126004372998078618) (lf 9371846795140289593372) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9076798002144061571270) (lf 88521021915144) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204713140443) (lf 8707664918298619166728) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 100617059377319) (lf 837769590745808950) (lf 8560172053591711318066) (lf 100617059377319)) (node (lf 46734412161093) (lf 7895990182247599030312) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832853197) (lf 141298385502246) (lf 14832853197) (lf 14832853197)) (node (lf 3326211) (lf 7748434229762512535566) (lf 3326211) (lf 3326211)))) (node (node (node (lf 5033287691) (lf 3359035) (lf 9224254824853300346902) (lf 5033287691)) (node (lf 3288702993) (lf 9297942718657935556624) (lf 1108019662040252532) (lf 3288702993)) (node (lf 15906611405) (lf 9371900848231422787630) (lf 15906611405) (lf 15906611405)) (node (lf 62129722466349) (lf 1157554858552557618) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14295474323) (lf 3490145) (lf 127556637638760) (lf 14295474323)) (node (lf 105015642841239) (lf 7822320290746845429784) (lf 105015642841239) (lf 105015642841239)) (node (lf 51132995625029) (lf 9298276008120105762874) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104933028053) (lf 1157560360539963508) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1548445) (lf 774698305241579536) (lf 9224281854147646013476) (lf 1548445)) (node (lf 4228341807) (lf 7379454321087469649950) (lf 4228341807) (lf 4228341807)) (node (lf 8120901657) (lf 88521021964302) (lf 8120901657) (lf 8120901657)) (node (lf 114852675792889672121417788) (lf 7748542312855034740744) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 89464347826477860678582280) (lf 981896874993221699) (lf 8781560004074392862770) (lf 89464347826477860678582280)) (node (lf 117661570236615) (lf 7896107275837910876200) (lf 117661570236615) (lf 117661570236615)) (node (lf 8523603999) (lf 127554154610792) (lf 8523603999) (lf 8523603999)) (node (lf 3293455) (lf 1062958373240930318) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13758734481) (lf 3293509) (lf 9002956946363166375958) (lf 13758734481)) (node (lf 32439284441139) (lf 8855337954478412857360) (lf 8707908153360427843666) (lf 32439284441139)) (node (lf 114912858267791) (lf 9372026952319524274228) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826572574799) (lf 1157559257807093828) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1252047979033067543) (lf 3342701) (lf 1126015365899305042) (lf 1252047979033067543)) (node (lf 3825541145) (lf 6420178592157042720796) (lf 3825541145) (lf 3825541145)) (node (lf 14564368581) (lf 9372081008709192351820) (lf 14564368581) (lf 14564368581)) (node (lf 1684415537855774774) (lf 9076473698983914684424) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 8191210140627843104918) (lf 1134993975838007326) (lf 891820489499508774) (lf 8191210140627843104918)) (node (lf 12819226783) (lf 8855256897381701435422) (lf 12819226783) (lf 12819226783)) (node (lf 12765696389844770185298) (lf 1062938032275816462) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 115457138711704186634616894) (lf 738675010813853710) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 8560118005452542083208) (lf 1135043453861691459) (lf 1071965576119566404) (lf 8560118005452542083208)) (node (lf 128106595147913) (lf 9371909852132142661672) (lf 128106595147913) (lf 128106595147913)) (node (lf 663585) (lf 882795691481792545) (lf 663585) (lf 663585)) (node (lf 3522841) (lf 8707908115977032499214) (lf 3522841) (lf 3522841)))) (node (node (node (lf 87420906365067) (lf 3490125) (lf 1125990077131866148) (lf 87420906365067)) (node (lf 11363716799950966136882) (lf 9372026932528314974224) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 7583965263) (lf 7896134305132256542774) (lf 7583965263) (lf 7583965263)) (node (lf 16040714415) (lf 135253219090550) (lf 16040714415) (lf 16040714415))) (node (node (lf 84628054252200188107210760) (lf 3211639) (lf 7453232293481722200100) (lf 84628054252200188107210760)) (node (lf 4228341811) (lf 7822203199355556839452) (lf 4228341811) (lf 4228341811)) (node (lf 119311441748167) (lf 8855419057754612645974) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955257345633878072) (lf 7748371176069194350600) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 29140078338053) (lf 1080958476085649452) (lf 8560199068592405823526) (lf 29140078338053)) (node (lf 2105535) (lf 7896161313535881281566) (lf 2105535) (lf 2105535)) (node (lf 9224371956933029675210) (lf 1157532866440626198) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056893) (lf 7748371179367729233934) (lf 1056893) (lf 1056893))) (node (node (lf 11879686309) (lf 6715317483540607893520) (lf 9224317900536851087428) (lf 11879686309)) (node (lf 113813212455051) (lf 9372062976718496792620) (lf 113813212455051) (lf 113813212455051)) (node (lf 9445732885817342951584) (lf 882796790993436705) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3326245) (lf 1098962981541019670) (lf 3326245) (lf 3326245)))))))
set_option maxRecDepth 524288 in
private def p37128 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b129fcc29b0d8d4fde38a8dd4a7eb166c09c53f39cbe37dc00883a510b3180442c891311894fc6051815ea7df02cc00553ed862602c413953eb873200fc1fb4eaf9d5e087470c52eb86064baa9f4c049025d4f9e3c587870ca5224e003889311ce1e5a9f2c31302494f8e09d93e182a2049a3d9c0251002244c3d953dfa5ee06729eec7870f0a1c8c2bd929ca7b707bc94dc81b0f2a232494d53d981664f5e024800aa7ab07d494153d38f0a173c2ff53d184a206240ec45ad8f0214c42d685e0a77f12549df539fa73e04e208bc37f0bd2058208ac117022a002a9cdc5e1273613229e7c04700154f363be85890e2e4f2e2f0875f125a22da9e4c1a103c14f1e3d2883705014f1630883eca787067c11353c180ea01cc54753bf87560faa9dac045001504ae02293b8825304ac004812896e312442e193b516e217fc1fe854907694ef615692c08d571e2c24d86aaa777183423953b9814a002a9dbc78b0d554ed62ce859f07694ece5488071154d4ec64268374a507180494181eea75b1a1c3354b7189224eb42ff4b4f96e201d40398b4e96e32dc40388c1ea72b4e541ba53af89ea0ab455853ad87a611ca9d5c04500c54ea61658613058d4e9e3d788c2a74b089c307822ca7471e9c48653a1826a4e7e2f087e3124622e25cbcbb7069a2e5a9cec58927394de69bc8132a73b16b429684a30bc213149cdc8b92733248c44d48bf8f5a22fc2f0539780aa002a413c32d0b2e19040fe8421104e21fe460887ea72b212c496c92f12591f3648b87cca7270a041ba8837124621329c8c54f0e150da629b85950992226c44e87a50f4e242c3f286ff06d204e29c7c53709914e36274829c826304c406542bd861e0af4139538b8c6a1c329c4c3eb0c0e0fba9c3c17326c617dc1ca538582720a043f29383921e20e29c0c189066e0a729bfc60903b14df6148819082b705bc0ad537b8a9212541d583eea6f31fa41ba87ad10a54dde2d4874ca6eb0d4418a41c5838a063a9b7c0cb26de03429b9c8e710394dc61458270a6df15349b1536d83ea103c035536b8516032a9b4c3f725674acc0f85367800207c29b2c1730aa2043a9b1c173021d4d860b7835502b51eee3dd891710dd4c6698c880291234c5c448535f865e4d4a9aec07d100a1ef648187bc8ec71df42db8762a6b702a40055359925e20fa9abc60d0c0e452220dc3f308354d563be8762a6a71dfc2cd935186ea04e4426934f92461f8a9a6c7830d2a21461ba88f311ea21429a5c77f0f0619129a4c4d9096d4d1e49188eea68b240c48c5343925e22929a0c8ed267f24bc441533d902e236648988d8a6774acc95453398536064299bd2f703314cd64638600a667201c3e7c8e70f9d04762f885e907260dfc08e8583015e057a998c5f10bd202d405885828f271e4c003532f807a086c0f9532da59a2002995c0b525254ca60259327814e002a3d0c7a110414c963d08860a53b4a743068daea647207c990c0070f3b1e743cd531f8f42202a98ec9170f754c6e28980f6a5c34b840ce52dd85564b749694c998f161e2430f862119314c6648b888ea62f240c438529d8f0e1e1494e8722a62b0ea442c878f0f1b1e3400353138022061a988c81b03061e543fc53098736130497852ed8f421ffa94ed29d1b7a1e1c97685f10bd24a742c08789252e4c22987c39b094d4c369668816a61337341cd85550c02232c3cc88932612129c25d8da7261710ac1da530987364c22446d2a111194c2626084a6a5db1e1c3c292eca5fb1e243c3839b261212a425384ed09761b14985826725fa20ba985c7890f0a0a7c15586ed1d7d4c263c48787112a1e74418826704ca0aa413a86c725ea3642983c39b0d621abc13292e9094d4c1645a8894a607239c44953018862194a97fc21d03dd4bf63cc88cb25f70e6c30052f9832e4bde3008803122e231a97ac0a300154bce2148652a5e3129c977c8930f324b42976c38706fe0c5439252eb873612a413392e9912a22d441852e78446067294ec7870f0a15dc94e8724a5cb06b40cd52e385564b0630092c104cd4b8640187911056099a96fc78b0f1217ec2fb860707d618da96ec19d25b749ec41552d984c64b5e41587911006066a96ac2a91b294b4e1558266a5a3232c30052cf90524b3648987f6a5974b0430052c984f60992956c39925594b1e9408870a58b1e243c384db0d894b0e30082652583232c95fc8e7105d4a7694e8dc8a57b010c04352bb89b20ed294ec2f925394ae636b8c54a5530e6402083f8a53b4a74464879510364aa294ed29d0c2249e4300529d83260dfc1c882290c020e6410e929ca56f1e243c3828d0d8d4ad695283faa567207c958c8b510e94abe1cc8415255b4a941fc52ab90321e444018198a55308740f980411b6d4a9e04c83eca54b4a2c43852a3853e0672950c91310b14a7e0218099010d4a760c987890f0a0e341bf8e930c0249e44ce8999253a1b44167851313254a763c48785130e26743698998a5370e643005299815a002a94bc28f0d8d4a560c280070fee244c3c652938086002a948c601250607ca947c90310354a360ce879510094a2e3ca928991921802943c51309714a16300928390364a0648188c8a4ff067493ec81924f7245c4014d8f843a363a93cc3991cd549de10e8ea29d373a6c10e8e0ea4eb1224122861f0d29) (ReplayFast.packedGroup 6 0x1dec2fd85f70be20e3464586af0a6e164c37f890b0f4a226c9df863d17da017c524801d156e4d8c05184c9073a4f3c22053bf8f0e1e1464f8789193a322c3578217283a3ac2996ce61002a085c3c487870bf617dc1c8838d265a4efc758941b0c320fbc0f183ab05361b32a0dd32d042e4efc758941b283b1e243c386c4a837085c99693bf0bf617c41d58441008e50563c28789193a1e1c64f877b282a002c06080bf18b22c4c16e8860a77f085c3c28789193a1e1c64f85fb0be21abc3588c8b18b20eac22080c1279d4cb67308015042e1e143c48c9d0f16326c3c38c9f0bf617dc2f8863d277e2fb402f8a49265a11041f7804700c21864589940b191650543cc86b118b25066060800aa82b1e143c48c9d0a7e2adc05d800a8f331e1c3c28c9f065e166c0b68789193a1dec3cc540b8f0e1e1464f832f0b3605b43c48c9d0ef61abc29b87998dfe1e64485532d8f0a1e1c64f93bf0f1232743bd839d0756322c35785370b264cb430c86ff12161e9444d84c8a65b398400a85fb0bee0e441c6940a9d8318540f04e61842e1e143c48c9d0f16326c3c38c9f0bf617dc1c8838d265a186430e8bb71cc234c41f781e30c7a18ec5f68c7b03120eac62c86cd0d6234d2730c7850f16326c3c48c9d265a18745db802d149200bc55b8ec11cc25052a0bc04d001550563c2878b193612343c48c9d282714fca08c16b012e1f143d387d9020150063c38785193e4fee2cd93f3865e04da996c7850f16326c3c38c9f265a18f431d8bed18f6017c0308a49162605b4123859b065e23c43cc87c2a77f1e143c58c9b0f0e327c31d8c7b0c7a2fb43c48c9d0bee0e341718ec1156e4d8c051940291e3017c524816d11e14cb610b8d311d3e0f7c73a4ec185c20b8c5db802f156d39861228247176e00b452448f1891a025a10bc7850f1232743c587870bee17c4329821711e214dc29d853f191631e455b83ab09d6031c36348f1842e1e2c3c3865327f61e143c48c9d193e17dc2f888f10d5a1abc3588c8b18b213ac06380c9073a0eac55b8b1318f205ac2cd832f0f321e143c58c9b091221941e448f18c721e143c38c9f0ef623c458981690b360cbc68cc74112521eb43f4813891e31e2c3c386530caa4fec31c87850f12327464d877b1a321bfc48687a711e2017c5248e5f848e123434b4d1985c60b7455b80c318b12186197859b0dfe1d04485885f9246248210bc7850f12327410b8bb705c212843c587870ca619549fd8c9f0ef62184645885f1a32397c37f86b118b23984760805f14920074992c0c7156d3b0669784d925bd39863c2878b193609143c48c9d05c24fec31c877b002a070440788110f4e1eac47887db0d2e177c244848d020231e4524802b156d397e3bd87870f0a327c3c48c9d27f6128410b8bb705c2218442f8c8b0f16326c12286530c7217ec2fb85dd0a6214ec34b8c9318f223c41d587a7101e0eec0e0801507d534663c2878b193609143c386530caa4fec31c877b121a1e9c4788697091a245602f8a4890c31abc29b85930dfe131c9cc890a90bf085c3c587870ca6103c32a81f527f61e143c48c9d193e2694645886109b613647528e590d62004442f83a890c31e1464581770f1232745db82e1081e1e1c64f89a50f1617dc30286070c6e0f041d593bf002a218413a86b10d8e4fca430c78519161e2464e8787193e269462c88611cc2346496280c70192397c55b8b130de604042cd832f122921861d1801110bf21849768186842f4b1410b47ffa65a066a3fec7fd0f2322d442f42178f0a1e2464e940118f214ec3c581a90f0e194c207865503ea4fec64f89a5071a085c62c9381031202d413982f90f221abc64584d9018e032455b8b131d8237bc72c818100221ffc99283a89d831e1c3c28c9f065e166c3c48c9d05c605ac3c58655071a18249e880151d7f040448ac7d70f331e943f181388f233a9430486051c4a3afc9ee8ec10336200c40387910f322454482871d0dbe503e2aa940789da12e210bc7850f12327463c853b0f16326c244878727f618e464f877b07220dfc35882dd1d4a1bfc3048603121a389475b87a711e21a5c10b8229181d500631887850f161e1c32a865328024fec3c48c9d193e0e3475286b118b2501c9c054018f121e1c2fd85f70d8a0eac3189400a7f71e143c48c9d0f16326c3c385fb0bee186430e861b176e31e49fd86550ca61b149ff940d87560fa29fdc7850f16326c3c48c9d0c3631e430e8bb70c3217ec2fb8391071a4feca05c1e1281318541f653fba8121e143c48c9d0f0e1e2c64d861d176e0e3432a938127f6186c63c802f01524e5e9cb80caa8134feca03c0b50f161e1c32a86532807016400553fb8f161e1c9fd94030caa194c21e87850f16326c3c48c9d0c3631e430e8bb70c3217ec2fb85f109d60fbc01780a700c20332a02c7af0fbd500e9fd87850f16326c3c48c9d0c3631e430e8bb70c721e1c64f877b071a1954329938118b21ac41949403073a0eac64585370b261d0449287a7113a1322a01c7850f1232743c58c9b0c3631e430e8bb70c3217ec2fb85f109d60fbc01780d380c2034a9fdc7850f16326c3c48c9d0c3631e430e8bb70c321e1c2fd85f70caa4feca00c3e927ff1e243c38391071a1b1c30a93fd8312076a9fdc78b0f0e194c3c28c9b0f12327430d8c790756)) (q (ReplayFast.packedGroup 6 0x17dc1f7878b0f121e145e28e9f1a22333c3108be299a30e441c68ec0978f0e441c68ec10bf617dc1f787890f0e1e145f68bc50c7634546698add17ca186c5e34bc58bf617dc1f787890f0a3a7c72d8d31078a334430e8bc499b71e243c380c501861b3266bcc5d0c763444662c6d51a0131763c487870f0a345436a8d0298571e243c386c701921b125fbc63f18012c863c5878516412fb63c587890c6e1e146888adb17c6333c3108bc7804634ba5bbce4725aa389a590c63b0c822ff2562c7890f0e02fc05e86cc91e30e441c6937e90e313a41da48618daa365216ec2c50dd905163c2878719be05149f3878b19b60b7431e853717ed0b7616e93e70c0e39d241bc38d070e4e32411c3e507611ff61d487fd03091e5602193268e6f1ebc3e542dd828a0b749f3853685bb05149f387850f1233743c38cdf0f16336c1c8838d17ee18f474f861b0c3a33145e381e3002a00b43c5878519b6299c24693e70f0e337c5fb863d1a360cb4120877b00ce23c404b8047008a1f0c43087a512421cea0a2c14505360b720a2c7890f0a33743c58cdb028a2f1c30e93e713861e1c66f88230e6e3a7c3978ead0f0e1e1439186010aaa23243ca887125523a2c2be8dc08e6f1e143c48cdd0f0e337c41186af19ae0b743c58cdb028a2f1c12282e127ce0e441c6837f0c12180c302822918563abc39b828b01920b24590821702d20d149a948238f121e1466e878b19b605145e3861d1d4a18243018bec85bb063c0a2c1770f0a1e2466e878719be1e2c66d877b028a331429d84890c36208c5fb818918ba1ac419482dd0dfe4f1c4854823848218f419681fd0d2e4d1c411414582ee1e143c38cdf0f16336c41b8015005a299c0b68247091a025c3e187a51046051462e818917ee18f419681fc828b1e1441b802f158a00b4533878919ba1e1c66f86b1028920de3c2878919ba1e1c66f88370d621abc62e8cd70312032441cc5fb07260e4403580690086028241bc1770f121e1466e878719be17ec1c98391106e299c050804310722c84034859b065e062462e82dd02d24e1241cd3e70f0a1e1c66f878b19b6016c5fb863d26723ac241bd3e70f0a1e1c66f878b19b620dc0c48bf70c7a0a6c75848378f0a05b40bb878919ba1e1c66f8c5d06520b740a28ac5050220e43d387e5106e4fd459048378f121e1c09d80c50d9a37320a2c7890f0a337429f82dd0f0e337c194878b19b61234123816d02ee1dec2f4839306fe0a0441b87a50f861f5c426809301fa0dd403680d5028a058c5bb4df78a7e040266cce190592329e1558216993b23143004c7b8e4a3ab263cc601258e0fda62cc04927712fb675b878507220dfc1148e25043a30aa5dbc7fd030529263c487870d8d23c63c4878519ba1e1c66f86b10d5e317466b80c9018e2c8456281690b360cbc09c853f05c6040443dc7e312461f5a434c7ab11e5218638787850f0e337c2f885e9070e0dfc18d8585194e1c5466c4799801614dc0c48051006914de1c88387041910863c587891d4a37dc0eb863686d723d443442178f0a1e2c64d836b18f212243c48c9d0c361e1c64f879917da18f43bd82410d2e23bc3d287e310f6085c75886b118b214dc55b816b08420324a008b128f331e143c58c9b0f1232741b58c790c36085c3c38c9f07220e1c43086b118b21e6463d863b1d3e08343c58789031218da3ccc7850a6e2adc0b5878b19361e64030805f1626292412388f10f861e943f19400922b1ebc40a48618f0a14dc55b887b0f16326c10b8787193e3ac431d8c7b10c21e663c28537156e0dac63c801f122914de21087850f1232745db8537018e031462c8b1305ba1e6229bc4210f0a1e2464e87870a6e327a5dbc87b08421e143c58c9b0f12327410b8787193e2fb431e8eb10a6f1ac429b487b88421e143c58c9b0f1232741b58c790c3612243c38c9f0ef61ab4363887b17da090431e832d0d2e23bc3d289210e82166c0648b1290f721ec3c487870f160dac36386090c6e1ab42108785071a4f4400a932510c31e143c58c9b0f1232741b58c790c3614ec244877b05c61bfc48687a70f3205ac3e28b1300b6292412380968f331e143c58c9b0f1232741b58c790c3614ec3c38c9f0ef621843cc863b1492017c63d487b8d5a10843c2878b19361e2464e836b18f2186c29d82170f0e327c74f863d0c762fb463d805f00c22924589879905c60b7455b8537818e3162210c36b07661e1c3c28c9f0f12327464586af0f16326c1b58c790c36085c2fd85f1071a108463d8441008e5074758863d17da017c0308a491626502c17082dd176e31649939380884318ec1cf8e5a86d717ec2fb8e61002a14dc1b583b527110dae2fd8e61002a17dc99683ed0c324b7c1ce87850f16326c29b8c7b090a1e1c64f863b0b2e1e2464e877b07260e44210887b10fa1e943d588ef124e1a5c1b582470e82292435880a118b20304949532da5be085c3c2878b19361e1c64f853718f618ec73080150f1232741c8838d07aa3a7c30e8ec1176d4b7e96f87850f16326c3c38c9f0a6e31ec31d8217008a371296fce61002a17dc2fd83ef0c321e143c58c9b0f0e327c29b8c7b0c761e2464e800b282a03043588c588a6f398400a85fb0bee4cb429b83ab25be0fba29bc7850f16326c3c48c9d265a2edc30e82e11cc2005410b8787193e) (q (ReplayFast.packedGroup 6 0x28c07e80ef0fb2067c3d38c53109e0d2c11a8374818b1e143c5838d0f1e4e045fe80e9070e0a740e38609022e2e4405d8adb0f0e344c3c48d1111e2052467d85930d5e0314486884c82931e1c3c2878b1a262ff41968117172202ec56d816b0f12344406080c900162cd441c80530b3604e41d58a7f0fc6333c11f892302911ff61c6837f0596085c06b8d911b121bc46ca478f835209d43c2878b022e2e443c48d1101762b6c171853f02d61e1c689877b071a0dfc356829b06d2103c9ba88370f1e035c10b82cb0d9e1bec48587a518564d1a3c7c7850f121e2c68882e30a7e05ac4ee87871a261dec07e8d7b1ae635fc3eb87dd00221ff43d287ad030a164c44d89110fee131c37d878f09421b3c4148cc504c520de3c48787106e1b129bac3690f0a1e243c58d1101762b6c171853f02d61e1c68980d5014603f400587d700ae1e949a3cb350b364d1a662c7850f121e2c68885f70bd236542918cc49d631e243c384d70d8921863c2878b022e2e4405d8adb042e035c07487891a221e1c2fb85e90c2a184c36284d70a3e340407a8860921b1e1c3c2878b1a260cb408b8b9101d21e2468880bb15b60b8c29f816b0ef60e341c3837f033e314c1a5823506ea213c3d3890d0df607943678cbd05960c5466dc0ab276923c63c2878b01d217ec2fb83ef199e1854694487b921e1f6208bc1370016029408b480d966a166c9f9887b01f914c64278374826f0e4c02188f0822f17a41c9837f27e103a609b92f50f161e1c3c2839307220dfc0218045101a089c08b8c53172201c453f805300a2051432d8b2101d2386209bc7850f1602ec56d81370a622034005878b0f0a17a41c9838d06fe0294053815f058e2e44426c0d7042d20ee1c68387014e0a72406c7870f0a1e2c68985f10bd20e1c1bf8043008a011c6a5929d063616146b68cbd0e2a3422298c1370f0a1e2c05d8adb0bd20e4c1c6837f00da058c5c880d7042e0b1c053800b008a03a46cf41379b0635dc3c5878501d234ec09b8c531b1e11b4341413787220dfc306822881d31e2c3c2839106fe01b4113821b18a503963d688a0818b1e143c4878b1a2202ec56d82e30a7e05ac3c38d131b2203f435786b10fae33ec62f87a501921f8c9f98b34817702ec07280d50f161e143c38d130f1234443bd85fb0be20e4c0058043008a011c0628117166a2e440b4859b065e4fcc3f287e90f4e1eb444e8929101a04dc6e68741042e0da431c80e9088234041ce84e90a62132467d480d8f0e1e143c58d130f12344435786b119f6031c62f40e58f161e143c48d1101ca038c0558d01042e1bb436a8dd08f63088471041378f0e1e143c58d13065e166c0b4877b0be217a41a381370fc21fa43d887ad0fd624a40a5873d0b661c3c2c28d08837b24bc41d40bb87220e341c3837f01764e1a062c7870f0a1e2c6898789018a344205dc1bd00161e1c3c2878b1a261e2468880a5017602e467d86cd0d5e37320dec3930f0e1e143c58d130f1234442f4837f0086058c5c881bd166a03160628cdb00ae015467d81450cb62ff435782d98c823ac20dec167008a010c00a87870f0a1e2c68987891a221dec1c8838706fe166c19793f30fc61e94406884d05b22ff49c28be305c208f41ba834b068e0d046298217197a089c9ba819304d206f40bc8c5ea70b1e143c4878b1a2200bc0148ccf14fe08fc0a442d98f0e1e143c58d130b36059c9f987e30f4a1f0c021801507220e1c1bf805100b229fc0a28487012e08e41218c5317c6089c0e393e7041905263c587850f0e344c2cd848b0ef614ec0b488b90bc216e4680884d0f860cbc2fb838d012e024c00a801f02922b6c1ba936305b203a410b537f83c61f0c00a8096a6a705a42d9939ea68f1f8c9f9532d8202244446087dca64b08ec34b5277a4ee385a96fce07043a39e296ac04b00154b1ea0c818e99d71e2c3c2848508f633aa728c0a9096934a66948e50a52f1e2c3c38654a52b17840a68ec19cb622da75bc7d9121e22ea752c7ab0f8d3a2e3d788b29cc323b472dc92f0fd538962fb85e90152028c2904df18146033266bccd70fed362e36f8d3190561e6648b88fe86d350741b486150f31346e974826299bb21641d34cd78f1e3272449c89309491e5e3cb800697ef362c71f838d06fe0b2c7598bc7855a085a3ccccd106d22f143088798978b1e243c393f88f3305143c587870ca61e62478c045022d1e665fb8bc686d321c42fd85f70f320fa43028cd110e20da430484db028a1e2c3c385f70bd20e341bf851f0592085c5248b7711e2194c5e34a498206028c07948f18f161e243c28cd68f330514438836927ce292414d80c7018200dc0d482750f32002c590803b1cb637c41cb801125290da60a2878b0f0e0da44788d1b1a52194c2fb85fb07d6337447887890f0e0e441c68bc527f2078a694cd29078a39ca68dc3691ca123c62fb85fb07d61e2c3c487870c6e4fe44784cdd8f161e1c3c28cd30c76333a1b4c60706d12fde29b8b218f161e1c3c28b2117ee344a66cc30304c933463c48787252d2f1e71f8eb3071a0dfc66c43698d5a05143c487870f0a1dec2fd85f707de4f9c5e38cdb19a22f1468d829b018e337431d8d1519a62ce467e861b02d20e7c1b44d1b8f0e1e140c78cdd0c7618fc29b8c0099bb1e2c3c387851a2614dc5904bc58bf6) (ReplayFast.packedGroup 6 0x16663c287870f4e337c3c48d150a7e04d42fb85f109d602a4005804f00a22ce460085990df91e9e3c387850f12345429f81350bee17c4029805f00ba002c6008b3906561e9467e80a909d51e962ca86ae8bbb00543c387850f12345405d85dd0bb612342428a8119be00b4015805f00ba2f9456e8c0116720b8437ec32b0d5d0d9605d87870f0a09141238be5005a2a02014c7870f0a00a437e83648e7717ec2f4839106fe1cea37ec7870f0a1e2468a82e319a614ec00a802901aa05ac07f80bb09121f7c42b886d079d14de2bc851e80531e1c3c28cd3002a0e4c2f4837f02c62e540148add0a6e1bf46c4453780521e2c3c48637039a1e94019853700151e963c387850bd20dfc1c981630f1e2e5229bc5fb07221e2c3c387850bd20dfc0298051008e337c94b8473044e2c8462b86831d5d00a63c387850bd20dfc1c98163172a059c05d8cd3091200543c587890ef639cc31b81cd03ae00a454082470f4a02543e488c111ee14dc31c8e5e8a6f351c3c387850a6e30040fc8d608f4b1e1c3c2839106fe01c41138c568f1f1e243c2838d06fe02a40538e25058e1bb448646fd82ce1e1c3c287891a2a14ec05d861b0ef617dc2f482e301b2340c29386cf265a1bf239dc477045e106a2c5c22f18ad106e3c3878519de02ec62b86630f0e1e14677878b18ae1a0c03a8d6486d323dc11ec8c10f9107f6123848d0125078e2c5841a827301146e04135a58a04e430c87870f0a0da409587890be217a40fe8c2b008e014c59c8581150204d468741398f0e1e140f1823d02721e2468a80bb0bf617dc1f48cd30c3639ca1b2c10315b90cb627483b28483050c48680a301e1078e1b48391070e078c2188bc5041907f636394190d89078e3c2878706d2017c54080611672016412093b903c504ce0b680730b7a024c3e087c7125e23d43f587e7029a0d9409941e383fa078a120c7890f0e17ec2f882090536110427486cc83fb07f4005413581761234123816d0f0e1e143bd85fb0bd2163c09a8db70fd21f8c460892311ee1f0c34a80930cba1134036847519dd07f666887870f0a0e4c2f4837f0152028c0af8b950c0a24320f1c0bb091a091c0b687870f0a1e2468a85f10bd20e441c6800b01521604687858f026a37043f1861d12464dfc5f2413986d21e1c3c2812b0f1e011c02b805302723004303933903fa078c0fc8dee83fb078c94b8e9e83c71e1c3c287891a2a0da405d85fb0be20e441c6861d0c362f9466981e307ae4a5c22041398d5a02ec3c487850ef60e441c68139166e2bec5098241065a18f40b6848d0e76248449387a50f561f0c4778825012e397c0fe80150c3218740bb81e315f104e61b486ad01761e243c2877b0bf617c40b4859b065e04e447887e50c7218f43d3844117fe22741ce84e9271e2fe23c7c6ad02561e1c3c2877b0be217a41c3837f00162b1405480a701464a5c4858c0115f60cbc0b4859b02721fa43d689290e7a1c3c18c85830f1d242e1bf85e90726057c05d87870f0a242c31e8b950c2224363c387850f1234542fb85e9071a0dfc29182cb1a06085c36a80dd1b29242e3088bf691e3166c68c48618a2603c2426c3d7076120e649488c10fd120de1eb803690530a3c138480d88c610323ecc0af250d1ebe3d787f48faf37541818da28f1f1e1c3c28c0117f64fdc5f9473b8f0e1e1459c877b0be217a43a0873b0b1a1c3c2c28b308d630f5c01a448781761e243c28cc10c3a2eea16cce171d560aac71e423d89d250720a4c3d7006504c607481a6822f01cc6b040e9871a0dfc9d440c582d204e205dc7870f0a1e2c68987891a2202ec56d816b0a7e0b8c0628131101903163c387850f16344c3c48d11018a317c3588117172202ec56d82e30a7e1dec1c6837f01aa035c10b80e905961b3c37d890b0f4a1f8c0a48b35026304ec098414982d64fea098c7850f121e2c68887871a26031462f86b10262002c5628dcc82631e1c3c2878b1a261e2468880c518be1ac402a805717fa196c0a2836905b103a63c5878501762b6c08b8b9101b2340406a87871a261e2468880c518be1ac407485f70bd2184c29180b5001604c459a805500ae2ff432d92c505b20512062c149018a1e143c4878b1a2202ec56d82e30a7e05ac3c38d13014e0a2c11e800b00861e3c08087d70fb21e943d387e30f8a4fcc59a8055009e015c5fe8a7f028a08fc24380968f1f1e2c3c285fb07260e441c6801503c602845f1801d14fd052630480e8818b03a430480e9018a17ec3c785f702925022408c7db11ea20420a4c829018a1e3c05d83d70062052404c88371d6203143c2878b022e2e4407487891a2202ec56d853f0f0e344c3bd85fb0be217a41c6837f031a014402d805f00162cd40a2859b065e184c3078861059611dc055840919d616049a98d08905303143c780e90bf617dc3fec61507d11abe0b58ebe82931e143c580c517c6045c5c887891a2202ec56d81490d5e1ff23c7c0bb006e2fb2357c61301d108f63c387850f16344c2cd8593166a032467d41498f0a1e2c08b8b910f12344405d8adb05c614fc0b587871a261dec1c3837f01aa028c07e800b0fb201143d38315109e32f4192834106ea090c11e8a7f00a22ff2062c7850f16045c5c880e90f12344405d8adb05c614fc0b587871a261dec1c6878f27022ff419680c501aa)))) (q (q (ReplayFast.packedGroup 6 0x183493c820f0f161e143418443070e0dfc18d87db122220440208824902317c42f48585147620447428a3d124239aa51ec787028a32943888ca2924324846e248118be217a42c281e51d0a36dc6e28da7082a20440a24a3b8fea17ec2fb83b1254e019a488c1f5122236dc020929b03e1248620a8da692230e1c1c8820d041e1e2c3c286830886183493c81e90fae4adc30088cd116a21d47428db71b8a37341fd872f0e2e00a2486c04126d11fd602287f492171e140148c4d0e2a3072479c99d0c0123c632f8a3d00e62d5a3fac0470fe920ee1cb92848feb36dc02287f500da0fc43ed883b073200ec3c3878511e24a74392872305f2155448583fb10ea22d440f81f3044223ca485c44d11e7388430a8e7891e30e44036837f045a0e1c18d88f111e6304c1108dc891e711346e448f18f0e1e146e48221089a30dc61a87131ba922962fd85e90c1e21b630a847090770fc40218814904b103c63c48158bf617a43ed84749027071c0c6481197de1c5c5fa47f5808601146a147eba67607c23f4c6650cc602ea3f2c39925491f8e3ef8a1d00f228ea3efc07300ea2d523eec78b0f0e10f432947db8bf617a49dd87c88f972d3c52c47c98f161e141c8837f0d06183c11347c78f06091430f86968f8719ac1fb92b111d11f062e287788f5b303495c8c428f570aac181819d0f4f49f40f647a58216033a3c7c49f04b6028239fc4950b3e17fa39dc7830d291bf636185a70e91196e05a84b88bbb0cbc39f45998ba60d8c30287788b171e0c19f823b06e910862a185c9092217fa20dc5e11d82053a1b2c1690b660374170c14b0abe3a2c3fa41378152136c25b40b78bc23adc07e40298052010c3c38785070e0dfc9dc800b014e0c5466187250fad00ae30a8228805300a430387870f0a1e2468a80bb016e18745f2802b07220e34014810f8c2a076a05bcdc1014a04da015c0290f0e1e143c48d150176043c0158cd30c0e186c66d8dc0805700a430382e1016e043c051800b0bf60e4401585f7071a0fbc0f0818f031a031c02c83b485c3185401441359ace35743788d6a816f1e1c3c2802915ba18543c287870bf60e441c9802b01422a040b6810f01aa1e2468a853f05c603f43ee88c111ee02dc00e8be50146002c05d848d048e1dec2f4838d06fe078430c86950cba08bc20d804708e9043e05b87850f0e17ec1c8839300560284540816d005217dc2f4838d06fe043c0b18add172a007c00e8cd317ca04d41db8cef083601cc69d80d72786327a09ac7870f0a1e2468a853f05c604d41c6837f1a0603642dc8d9101fa1f5449788a509f61b3c3788c5d1b12327c09cc609059d02de01580290f0e1e143c48d15072617dc1c68139021e2b7429f82e3016d04e6303813885bb4bdc0cd41c1919e180209cc1351a6a1e1c3c287891a2a02ec1c8838d1a5e18743788be51a6e078428e82dc816f02ec3c287870bf60e441c9802b01422a042468247282100ae0bb87870f0a1e2468a80bb002a02dc1b28139005a00ac5f28add0c3a0b840e0816b0a7e20440804139816e17741b280150f0e1e143c48d1501762a0409c861d17ca00bc56e82e3282504e63c28787150205b405b85dd06ca00540bb87891a2a02ec3bd81390cba1a5447988f911ea215c3ed881503822f940178add05c637da0e0c2e1038104e601480b707be18547518d5d0f0e1e141c8837f0272385a05bc01502ee00a409a87870f0a1e2468a80bb0ef60e441bf8cd30912186c29d83cf084221ac46088f70c0e357405b8a81006a091c0e386951c2e197409cc2230b1502de01486070f0e1e146698139016e0ecc1d8805300be50640c840b781761e1c3c287891a2a186c09a85f70be2396427580b719f904e6014860701761e1c3c287891a2a334c30d80a9026f04e400540b781761e1c3c287891a2a186c1cf84c119be3a5c029935a80531e1c3c283930bd20dfc0148137172900a605b85fb07220e4c01480a10f0e1e142fb8599008e090400583eb01461e3c66986091a5116663c38785016e2ce405d85fb07220e4c01480a11502123412385e908e604cc67742418856011c03241178f96215c43640b78f0e1e1405b8241172a045c0054241872617a41bf813782c204dc9dc40b78f0e1e142cc83930bd20dfc09d80b702c22e5205bc0bb0f0e1e143c48d1519a6186c05b8e250152029c7398605048116663c38785072617a41bf813b02c22e5408b800b016e166456e41178f0a1e1c2fd8391072600a40508a8101761e2c2f4804700aa015c2398c010cb6337c677863f022d16663c287870bf60e441c9802901422a0405d8247091a1e2468a853f0bee0fac1719411003a2f9407c837f0bd204ec0b08b95017e028c71280a9014e1e3c98582410dda067c239841a80531e1c3c287891a2a02ec00a80290c3618746698be506ca00bc0168add15020b8c29f848d2821016e05993b4805300a41b285dd0f0a1e1c02d8a8102da00542cc88c10f92025a2ccc7850f0e016c54080291ce617741b280150f12345405d877b102623dc34a865d0e76064c0e68be505c206fa02dc0291ce60f941b28015026a1e1c3c287891a2a00b40158be515ba0b840b5853f0f4e166467e86fd1802016c0288b3900161e9408083270fba3184460883b102605dc0e046fd8f0a1e1c66f80bb0f1607d431f865b1ce9) (ReplayFast.packedGroup 6 0x317e074891d8156002a0a2cba90222051448e86131baa37243c587871ba21d4405d86872602371262ec0a31221307e6218b9f0c3a310260bc0a704e530463fa932697672ecc329491d923a18446d74bf3895e02bc07486ec97db18643c487850bf617dc05d8cc100521a1c30d8eaf19422ece21483e8966f1fa43c5878519561984657491d87220dfc5d48229028a186408886171a861fd408ec463081a022c08e800a828b05143048dc09043208438e8849123905160a286051b8105161c8837f175208a41c3831b022205145f68dc10c0e2cdc5f98d9f088637445d9829f1b921d44336928d11c92fce6cf821d1b912fb675686071d092ece2fb85e904e61eb405680b50a412cde3fa82d997da10320a2c39106fe2ea41148387063604441f887d705b2181c5d9845325be1dea014c0bb00521e2c3c38653028a18ec757477b86fe0e34164878b0f0e1e1460e8c1b182e300c3888c1507fa194c608863b166d114e1bf838d05921e1434a8a7f08a638843a887e9195d1a563c587890f0a304c60e8c19182e300c369865f1d75114e1bf838d05921e2c3bd8a7f043a084472282ab042e31ac632875308fe1a549a08452976738ac4528bf285b30dfc1c682c924ee0b646014ba982222ea45d94bfda5de12a2490c78b0f12248464c8c750c3a31da5d4c7f508d210345d48beda662002a5d4c7f508d21034307860d070e0dfc18b8bed1856381c301860f0c161834739837f071a0b245fa8ba918ba3a125f6c60f06fe182c1c682c9070e0c5c3c587850d06083c30185f10bd2160c3eb8bed17522ff46cf4ba98c1e180c3fa878b0f120e441c68c6b18da187430d8ba918c6002c0f0811d005a02125fec60b0c1e1fd45fa8bfb815e002a5facb7705560acc6bd4bf39d8a4b747244bed9c2e0b649708e3c976718346a949218f161e245d88bb30c362eaa408c2cf026b1fd494c4111902204d46ab81110c2a39aa088c1111d1a1fd42fd85e907220dfc1148e0b043a24843088471178a2fbc6c38e95070e0dfc18b8e3301d20c0c1548c02924304447468e0b043a3a543fa8e9317e62fd209ac811026a18446a98bef0fea0e441bf81110c2608a42fd85e90c2211c45e287890f0a17dc07486ed1242148251dc2a92581229675e821d1c5504d602083991022044409a8a3b0c1218544528bfd17da307c0d281a118be02c45fd827298c31d443364c5f870e0dfc18b8c2b1d0a2f1c73c84878ea2121c62ec3031c6130ae0558910983f229430a87f50bee17a41c6837f178a149c3d68bef05951eb63c487850f592ffe3c58789186630c430d8c1e97fb18543fa85f70bd2083c5e285271d0a2fb45f787890f0a03a473c87e90ea2085c67686d519c92f1e7518d891c7a1d445e34bed8c2a3a0a51dc811022204d43fa87890f0a17ec2fb85e907220e341bf82291476181c2388bc50a4e0b3c96f8e830f5b1eb45f686d30da230225f6c7850f121eb410b86d5188d2f160a8808a9477044451d8bc517da2fbc5fac39106fe044411487f50be217a41c68387062e0b245fa875112164fbc2bf4bf59c423914155830318052fb6088839106fe08a451d8bc517ea1fd475d8bf317d92fe699181f297db0e643c58785071a0e1c1bf83170592391c1818c1d182e300c32f868717da2cda5fac7f51d563a8c3a88bf317e9238e48b88e297eb0e341bf82c905b2085a5e2cbef17892fce058800a978b044453f837f14760e643fa85f10bd20e1c18b800b016602ac2bf8e9b0ab62fcc7108dfd0fd20c0c5e24bf3843a363c72282b309ea4baa590cc6b18da18745d44a7f9d7608747134a3b9d7a38ac10e8041073229fc5fe8ec51c560e645fc8e48826b1e2c3c487870f0a17ec2fb839106fe35b440a8d651ad608b43a880bb147608743f48d4b19da182430a8d5d026a1a1c30d86c51ac23324a068652947702ec3c587890f0e1e1462a8d530c0e357409a86870c3a35845d393ff0ca904462f885e9070e0dfc307860b0fb6044474a89210afe2fd45f98b2082230444107860d24f21f6c305860f00822ffc53f8a3b252130063fa85f70bd202cc25c812f02a2149a51dc2f9060628ec7184bff8082183493c860b0c1e38ac7628a7f17f239245feca3b17f70be49484bf985564f7a088c60d022239aa590ce931c160e341bf8a3b1c660b241558b2097eb0be41818a3b1c6529fe2f885e90afe2486059891082231e2c3c286830886183493c87db0c16183c301838706fe0104088892114fe2f145f9c31717df02c44884bc597da0e341bf8a3b05922c845e28b3697db1e2c3c386530caa103c0fa890c978b01043c587870c02233446488b5120621d440d83f703e2190431f8cba966f386475982ab1c7d2c863c38217158b31a43888c6e94ff010495a8a3d8e2e1c540144a3b8fea0e341bf80b104e604bc0a882ce9243010430692790aaa4ad2088c7f50f161e1c2fd85f7254a0fdc20786531d6a105473383b107da026400580650222020a408c8111baa24842f885e90b0a0e1c1bf831b072236bc30a86110452242c6e487511ba124866db860d24f20104305860f25221fd43eb8d9f1ba2180446389171006067415992991ae124463fa800a902320446e4821d1b3e18546d74811841e1e2c3c387850c1a1a0c93c84431022194c20788251b6d20464088db6904b010463c48118c06)) (q (ReplayFast.packedGroup 6 0x1eb47138e9d07364cda09ac11d0c2218541c6837f10220b2205dc029023a185430687b101d601b41bf8391045e184430387f5071a04d41c980bb090e3aac3ee844d1d2610342f882d91d8a0b242298e470ddb0c0c34a4487823a181c30a8611005201b41bf83910c1a08bc07587b1026a0e4c37680bb8f121e1470b8e270fba1f2405d42d9872604d4014811d0c2a18343d8806d06fe0e4411786110c0e1fd424386ed1d561f7422682d91d251f763c58789173630cc30e8c308ddb0e4c09a8029023a185430687b101d613b4036837f072208bc3c287ad053e4b9c4058849119e1bb447987c98f161e24368865f189d1bb63c48785186e1b4461944878f121e1470b8e271c561d4405dc0bb18aa18745d34393826a00a408e86150c1a1ec407584ed00da0dfc1c8822f0c22181c3c3878508860ee40a28e171d561eb414f819d1016200c424891711d62064336932f0ea20be463d41358052047430a860d0f6203ac276806d06fe0e4411786110fea0e3475d87ad05924a6416740eb805201b408e861506fe0e44306822f0c221fd43c387850bee17a41c387b100160e4c24383bd0a4603ac09a80ab062a1c943eb8694890f00a430a860d0f6201b41bf8391045e181c376848687270e4c2f4837f02c202ac0b146ed805201b430a837f0722183411787850f62311c3c48c430f16310430886070f0e20541dc8c210c36385c7518eab0ea23ab439185f18afa4a7208ec02900da1fd42fd85f70bd20e441bf811d0c12183c30984770a3e08b47398e79044217c451e84091d061eb40d1814508560fa22f8c029023a183c73c82210c1239cc1c8837f00da08b42f485fb08ee1e2c2fb8c3117fe1a1c1f487dd1ce904763c38785070e0dfc08e85f10e4a1c8c18a8123122117c6376811d175230ac1c3837f023a0c5c01486ed0c161ec40368391045e17a42fd84770fea17c43eb85831826103451e41458f120512376c11d005201b42fb85e907220e341bf851f05921bb411787b117651bb608e837f071a0b242fb85e90a3e00a403687870f0a0e4411387db0f92114c3928e851c0e086c3d6877b0606391a229c7870f0a0e1c1bf8317062a15f4391411d8bee17a408e802908a6182c3d887890f0a1bb414f8e0717d20672243c06d0f161e243c283930bf60e446168c41188e310c5a9865f00e63a8c51c84870c3602840168c20947b302c73c4453947a3a0a0a2c14508a62e8c30d8b98947b17dc2f4851f005201b41c8837f044e28f43d887ad053e39e470392e717d3202c42488cf25f639ba3d8c21b0f6128f609a85f70bd2147c1c6837f059e28f49f6929d1c0d28f660b837f147a0e1c18d80b104de0a2c1c8802900da1f6c301878b0f121e1c1c681db183219545fa8be9191a32446478baf0c7a187474f4c198f161e1c1c8838726020832605c44d1cd52fd670382b31b0529fe66b8186924318441bf838d0592181c30683bb0a26242c5fa892114fd2fce3c4878517e515762ae875f1162230449b4c018e5e180438d934511912fde48188e49233244c3fb81828e3b1c74945891897531e243c285f70bd22ea20a2c78b0f1205125face2b1d5a2fb44904bef833a1e76003879d10112fb672482a91b2d2f1e30080070f3a23325d4c0e90a421bb2014cc11005128f673784f51b0500a63c28787147a00a25d0c7ad1d552dde3c28787147b1c8c39287f5070e0dfc18a81230015242e5fa8d7716ee0ab46fe48a587364f7a243c78b0f12307a229c61d0c3e30920a2cc4f17421884611411d826a1482014c14517de00a2088c579097100a60a28ba902221fd41c8838d06fe00a430a861104520b24229811d06fe0e341648d651a9635ac6a78751194d114e30886150fea17dc2f48d6d114a3b1423187ad081a2f142bc852280530dfc0a2838d0052184c4858111175205141c3837f062e00a474286130c1217dc2f48e79147a114c600851f0a6e29fc5e381a1090e3a0a5e3c5f70bd2147c5d9c7ad1d05114e1c8837f045a114c6b54a3d82222ea40a2838706fe0c5c0148e851cf2184c30485f70bd228f4600851f0a6e29fc5d987511d052ece309878b0f0e02ec343930117ed29fe5e38eaa947b17ec2f484771a9e0c0c59b490b98560b2a29bc0ab02a203da014c145005230ac074402982222ea40a2838706fe0c5c1c882291cf2302c01486050a6e1fd43c487870f0a17dc2f486ed121628f460e8c1b0e2230542bc891d0a4128f63c58787147a0c0c53f871318a2312c32f8687186a38fc1fe865294ff1e2c3c487870f0a17ec2fb80bb18aa1a1c30d8bb31c7d242e3c2878900521bb40888ba9028a0e1c1bf8317072208a473c8c0b0c0a14dc3c587870bee17a410e8dfd06062fb43308cbb0e2232cc2bc8c2b0a4114de3fa87890f0e1e1471e8e1724ee0c0c60e8c1b18321c4460a85791d2e4c1c97e402982222ea40a2838706fe0c5c1c88229181639e41c686170592186401484531c8e0c0c3bd869488a717dc2f487510f5a14dc485402986fe0e341648391175208a41c38317028a04441f887f514fe08743a88d4b1bfa00a410b8303055a114c6bb83fd015605440974c0b9cf21fd46b68e2b114a39246318c5f0c0a3ab43c58c2918160aa46158d9698531e2c3c3868726023ad25d9cbb31851318e2fb85e9071a0dfc1648ec50f5a147c600c5791801) (q (ReplayFast.packedGroup 6 0x18348b841a38732180446588e7105e098c13a88c91206236c46688b5112a21d4463891711fe4b0417f82fb05f2423c8ca81a3094a1b7425d86ef0d91068e70f8e1b09e213bc27a9021034615542ab837f1f26084c1ba879b10aa192442b892b0e79068e1cc84a72552068c2c882130f3506861cc86011192240c46d88cd116a225443a88c7122e23fc17c81f90f7e13bc27a87db034215542ab872b0e9e1b6c2c582130c1a16b23cdc40f082610543cd87dd86ea17849d388548f3737fc4388e228b5b1e042aa8e0106ea1ca442a872d10ae192446184130b59162e3068f8a83430e6430088cd116a225443a879b118e245c46980412552068420984151142226c00388c1124600340be885310ca0f2c313858b0c1a38023edc06d034615543ed860d20311f6e1bf87a38c1a42123bdc13b025908be882860d21f9085e1178217237246ec88591bd073606b40fc8601118e23344628917116a244c40188950fee4b940c18181053e0acc0068275204e3c64051810301e6033c27684bb0949085e15582170f462294923924503f206b43bd819700061f5e48c88008f47085c15588a52269085e15587a3042e491c92281f9035a1a5400187c98ffe060a10bc2ab0736180497181e9042d1e8e3d1913a8f7f1b7c25487b18e9e1eb62aa872a8f471834892422f873208ac11791cf222206b499b83990c02233445a879b118e245c401804104363e8c0cd829f056640b41cc8007001a3c7c051810301de0544850422f80820e6411791c71c6e38e488681ad03f2180446388c9118a245c48189131006206c3fb81ef25ca060c0c0820f04360a7c159800d04ea3e7c81487bf1e3508be0208399045e1e8c0fc92828f4701041cc8ddb1bba18044648903103607bc0f981f703f61e8c15882a306ea1eb442547a387324f7a117c0410732083c10c821b045e07e430088c7119a23244628917116a240c489880311a623fc3cd889510361fdc0f887a3053e0a8c159819503060604008800d04ea1ec471d8e3d1f4240ac78e87bf8146040c02180991492032c0438033028210823d8c32107321ec42548559060a211c41f8857125e24e441a827f0de2189436c87830ec11ec627786d50c52189424483cb10c61eb6497883f06091e8e10d92e503363e840d481ab1e3a001c008919f01321ac48d7422f845e444a118c84b06e908be3069108845708bc11582308ef706b497c422b87320aac020822a8ddb0dd442b88548d2b0aac0d682dc84630aac1cc914304624f7a2fdc26703e617de9b9882e8463086c7c1820f055601041cc860125c6231c46682f9122e22d483b88ff10ea2254118855506fe404427a86df05b31d3c3954231873212a41fd84f508860514808422f855608bc11882d90bd245122f8c151010917a6306912685b30e6430088c7122e200c15592e305b213260f2819c8723010c04c806685b30e6497182f9055608bc02083990c022324481881b03de236c463891711fe200c16c85550e561d3c36d819b0c3a19141c6c72d0e510e1e804906f06ff02ac0a893e885b3086c1cc8601119a22d444a88750f36231c48b8803008212a495483fb09e211ec20a8455110624bc3d1819b000e06d40094231855608bc8a082ab045e0e6430092e3118e233446582f9122e22d44739075100622544178263033a0e6410d8f81009209d409d80a501a204b425d8555094d08be02083990457180410bc8c7119a232c48b88b511ce200c3cd882f0336098c0be8006834701041cc92a909520fec0d0847b09e2115499f889883430e6495484a9094e105c20a84ef099105160248bc4826b180494088e4826308ac1bd823082231d4438e40e9a6ba067205dc8b50f7d00a61c8838d070e0dfc3fa802900da02ec60880e90c1a1854308822f18ba0b24485800b01662ddc3d883150fae300a074c0bb0fea4fbc1c3837f18222ddc18b85e90bf600a403680e90c1e11dc09881a30342184c3eb8695166e39e2074cc11017600a403687f50bf617a41c8838706fe089c5bb831718ba044407484770f6204d451e83931b5d04d63c38785182630dc61a8c050e262fb4715411198222ddc62e838706fe0c5c05d802900da17dc2f4860b026a1f6c29381450fae02cc088414586fe0e3416487890bee17a44858527042e319c3688c6c82632444608839106fe00a403681450c1e08b409880ba828b02ec014806d07220e341bf8227028a30445bb82d90c1a181c30889210f620b245d042d9805217c43d885e90bf601b423b839106fe089c05d87f50f0e1e141c68387062e36bc1c98a3d186e30d46098e730e26181476282c905b117c63018e7288a70a7c17c8272828b0e441bf802900da089c05d838d070e17c460881350f62051422983b90c22389c1648e4727ba0c5c3768ec488a70e441bf802900da089c2f88c11026a1ec430c80bb0fea17ec2f484770c2e1f7451e840d17e6244209ac39106fe00a403682270f161e1430586830fb6389c7238453026a086c76283030ef517c648886cf06fe0e3460882c901761e2c3c487870f0a0e1c05780b312160c5439287d7164104c60578130890f1bc436e43938af2103216ccc050f121e1461b86d3186504d605d87870f0a15dc391411d91ce2412075c8e7123502ee014806d07220dfc08e860d0c2a184411780eb09da1ec405d81a9026a) (ReplayFast.packedGroup 6 0x245c1d94ba389ea336c8244ba1881e2dde25d83b4966f103c590c917076928f60fa8a3d14ff06a40c64a3d881e18fc1d883c10c4d28e620783b5076212ec1e0822e925f1bc435d492b8c1e1854916492391421802463c799260a231a490c00f26412476990883104c5245e25d84a486130c24138430b8616245a0e2c2930389246e0fa9338922f0c441ca49138aa6033a488c48d2699243e17c81f0921b09d40c5490b882a003c1d248fb8c1e23ea482c1f911e123ee47a88fb0c2a44b2481c4bb11ff09d436448fd882a4aa247dc39b193a4b34944880b251e180498293350f32200c020870f03f24d2c0f881ef05f2083c30a88fb0f620a7c0d381a9030209d412f81b704da390247dc4f52092336c86148f58256438a479c4f5201123c60dc88e7801a060a472c4f52089236e20a80110752128c1fc48d391224aa2298c23b0a61234668d84a4919f4b3c0c345ad815a0b0413941a1834216b2466c6f105a74cd4150c7990db9068616982a10341232e14686cb0e5a22d4324484389821292150c2a1211e0a843d146918d2207dc32342a187364cd43cc88b10542232c8ad8843114a0a7c14686dd0de24652465c2a111620e6c96892bf0c024c1499a8799094a12ec66d9021055a098c36e82750dde1bc436491949177040c06642a1854222c445d839b0c024cd4982879925a24afc306901911930ab413388c785f21ec2462c72d0d0a190a150c2a1117522b60a2837f041e0be40f942ff851a2292150c8b107364b4495f9289251e180498292b10082183445688b907361804958804107ee4c1425485552512202c99a879905f20bec17f837f0541111e3968726854312a42ab85590aaa38147008f8b088e1ca439587b10e5a1d3c15086430db21a4437b87dc915b01042078045115a0be40f881f5118704ec03448b189ea22c466d902091831cb417c85550e5122c645888bb8c1a22ea45ec4a3255122ee8a9828b114922c61cd92d1257e4a249478041116222e613281f1116f09d445ac1f5032122c617c839b0c024c14958860d008222b645688af8aaa0aea456c3f9261e103c20a84bb076a457a117c6f10d6e18ec31141a1834208ba453c44307ed229618980b104e1228698284a4913b012448e489b87821dee20783b085a745c4306919085770114052877a834306842d6427f86264fb414f87b08343068415d829f108618348a993ed210906de1a282d3064209fc18286f126b208c40db823b0c49210e8ad93ed211d09fe190830510864e0c13f4899815a09ca44ac89522b10aee0fc81a100820e6c99a860125121e64982928f03e20be415d87be857f155422183fa857707e4020839b25124a3c0f882f9193a4b3427a82bb0c1a40848ad80ad04e209d453f8181002200340d4916703463c4215dce071c0640648a980ad04e609c415f82bb04ea29fc0c0800d03523c2c1448103072a0274018489589ea45c480f80ad0b1609d413841a1834216b62d6919291131a4c41bc8690bc11ec636f87b1095116b63069172834301041cd81f903424a0a2c5c181030e06a4008800d22ca3c3c0d1c103106d06860d082a1054e0ab40fc804107364cd43009289193a1e64982928f10164b340f882f904be0bec0c08187046e00342c585ad095215542ac82d90db24d2c30e86f10dee068c32345ad853e13b42d6860d1e16292480c41a183f201041cd870f03424a0a170c16705c1221e0b4939e910705a49bc487d86864f323e1c3990f8521d633288f08267120409943658b1e0d923c2c58f26a516663c2859890d74f049d9486782d24d7a1c9c04d0725218e1cc890c8bbb1dfc2ee48578f064c923c4c78927150e8e1cb83a287530e5c1d446ff8f021bfa3afc77d0ebd1d863be87608ebb1df43ae43a7872e0e9a1d2c39707491bee3c086fa812f05b404b409382da024a34bc7830d2d04060b5810081fb05ac07e40ff82d603fa39ec77f0e791d063bf87408e731dfc39c43f787320fda1fcc39907f10fee1cc83fa8d271e0c349484790ae211a42ac8c11161214e46088889093230443547f391821fca003c849000d20ce42488328fa721243e947b990921ee23e8c8b50fa11ede45a87b6802723d4009484f91ea221a425c8f510f9210648788a6907f243c44e483d921e219a417c90f1079206e49188ae902b248c4204811925e22b2407c8e711f9202e48188da9007245c46947b5922e1ed23ffc91311f51fde48988d08c03233430045e1917a17823e3c8bb0bc11ea645c85e08f3f22dc2f0437590a60dd2009c7a90025001e3cf80068abb1dfc2d887110b1a1572252c39b094912a61cd84a88297059c0a5414d82ce053204ac16d0129053e0b3814e8f8312243e347878f0a1f0237ec7870df91fd63c4939083fb05b40fe47db8f06397a3c5c78726ed02860ba80a082c705bc0b1415f82de057a354c78b0d511a9e3c586a68d4b1e2c35246a38f161a8a3cdc78324e91d363c3874c8e1b1e2438647798f0a1de2385c7890e151c263c487088e0f1e24383415d82de05720b0c16f02c11dde3c287768eeb1e143ba47738f0a1dca3a5c7870e951d263c387488e8f1e1c3a3478f82ea1e3a2d6d02114923c422c5ce111c2a06fc1ba884f121e203a13bc2670bee07c20d1c4170f3506860fc83990c024b0446582fb05fe239c417826304ee09ec0d181a1094f))))) (q (q (q (ReplayFast.packedGroup 6 0x4d2c30093050f36420c13e82ba8f3710546ff8041073218049588ca52512202c947933511c6200c2778c990913181c8b242db83f218e402083991c3e068470d91670c3210543cd848903de0b6c64e44898022105440f88170f224ac496688d907520e9424483f68f37004420a81f9008207c4431881f102e1e4495892cd11b20ea41d2848987f2060c32384bd097e11f43cd8559106d0b6e19f8011259a4a8446c818703060e94323832105b608dc244934c837706dc0dd88f5194e31046218c251a0308741cc933524f6319c1c34c439882087427a8c43070f01041cc860125124ac494783f707f207cc226855505f20e1c7bd444780820e6434393350c024a2447192b1251e202c33483f903e6190c3a7855505f2111a621cde91bca13c4277821d073a103c677912910463bec0208399266a4a2499b927b251e06bc0f781fb188533be1cc93352512200c471928f10163262676c7a103dd33ae25d8cdf87ae0eca669c2e30fb93106620821d00820e6499a86012512238c3cc92b1251e202c0f982f9184a0fdc1fc844d0aaa3344343865f0dbe0acc664c607199133463218669199f1cb43a78726999341d4807837f1f01309610e804107324a2494781ef0c024c1499a88e30c7e30943354cc58dae19a2620c21d00820e6499a8601251249ec47192b1251e07bc0fb81fb0c0e13c42778cc50f061a1c344863f1bda31041fc4cc58cd21b5c0ce4ca791ea44b447a84a10c0e329a657c77b07ed329e83c863907e21c3c5fa821691eb1284020839903f218049448c9d260a4a3c96681ef043a329c4738caf11ea3cdc1f28ba8995f07e41cc8c9d259a239c653804125124a3c0f7821d0436083c30092b1094213d47e09049195e3cdc411840f07ee110c0a290c291cf06ac4734caf83f201041cc9289251e07bc10e8c9d259a4cd493d863907e21c3c9168cab9806085a653c4a1193f181c47ac1f900820e64944928f03de087464e92cd266a49ec31c83f10e1e085c60188f48b1708840f741bb836e162c87e81b70b16441464f839d0376328e3039102837701040db9105073218049588ca5260a4a24405928f266a238c4018dd91bae1a1c63d8ca318f232640fb81fb07ee0fe42228557037532962ac844b07f5328e37b86230a6a129264fcdd91bae0e741cc84ef09ea13c4802860722064cd430092891006238c958928f1016324464cc68718f231ec0fb81fb18ed324602083f707f2110c22685551eee22b48344c77882e31da63dc21f0eb619a263cc687008207c40f786450c8e0cfc10a8597064a31de20981bb8fba178437c836b0c4618940dd83ca97db01040f784f517d9162e1cc858b0c024a24958928f10162254614c40f16ee30a263ad171120a3c2a637c3f70cc6191a609c00d2641162e0fc8041073213d4300928925624a3c40581ef112a162c5f6d175203208847c5889d2109162e2098417081e07e4020839925124a3c0f781f1067e3274966880b266a200c27884f509de18e43878607034208544268c6f0b16241480f489583f201045f6458b8c0e0be40fc934b09e213bc387840f082e104c6378905001a384444a858b03060bec6094c6fa6963c3c69086870f520ec4322885f07820c9439e86f10c4531b60fc8f9118da1a1c426840f0c8d31b67c889051d9131062ab8c41033931ae10d8c6785660672632c2ab0991318e44c910886eb1fcc1ba47bf80820e6499a860125121e649829321251e1efc17c936698bf15541fd4c5d8aaa0dfa62ac11d0f61132699a92c124f61322450c8a1120d313e10d819c988f49fc0f74c43882e104c620819d033608640d987dc98830ac415187dc857f42a47d5903106fe0afc0a24c2da55230ae17c87ac98530e644914c2587e612a240ac399082a31e213ec5550951084e190833f1bf637e47c3915d060a084c13e88152761308698681ee983f1e6c39e885f11dd06de30181b6983315545d94c1385b61f725f4c27b04c506de32e8639036e0682115c1ab266d06de32e863907e212843878217045601041cc8be9266a18049448c9d24f6200c3cc9305251e4b346018c130c1a09fc0db4c138c1a23cc66d906e98231b74605c6210335300e0d681f925ca06040f8829f17ff09d417c826c836f41bc6d68da9035a07e4972818103de06dc0f84bf581624ed25f4c60d0cba18e41f884a10e1e085c5fa804107324cd430092890f324c149478be897eb01041cc88e5225202b40fc9289251e07bc10d8bf3a5263ef25f6cbb30aaa0fe25f4c27f20ea07e40f7821b014e2f169498f6a9747086c0f7468f873632743ff928910164a3c99a87990d1e48ec37886d90e9e1c8c5d9872d03ea1ae413a8190966f10548ef4035813200d23c5c4f523be412420a83f909460e8c1e083c51e6e071c348c103006d070e30786150386430a347c39b2512202c947891b1765070e47d892b0736180430786152512202c947930525624cd43cc880300822e8c59b83f90aaa15642ab81c3176607d40c8818d03521a3c378923a8d1f1b64314874f07821c8c1d883390f15070e1cd928910161a449478601260a4cd440181c500522ecc0fa81fb0322063414b81a90386071c25284bb076a0ecc24a83c107da189c31485f90a56150c2a887830d1e1be41ca830b067a1cac3ee836302ce05ac54a4bb383e2192417c838c9753) (ReplayFast.packedGroup 6 0x110c1dc8cae97d706d40cd4be7823618348a248a7836e18348824895874612ec63c477b81520ca626a84b6836f010438781f9036e0866008841507324a243008c9d262e202c3c892cd07f2192432383a50752061c0c1858906521ad460f421389b20eca0dbc11b043206dc109839925124a3c98b880b042e180c8ef4217a576103c44a42138426180c8fc421383f201041cc9289251e07bc1078c9d259a4c5c301918b11ce086c7a18fd907ca1dec453929e836f086436781b70426085c30b48fb89b21eb625b84b1015e172c1d985430a4d085e0fc804107324a2494781ef0436083c64e92cd10164c5c44a840f2576085c2aa857b07f6110c3d6929f1ec91eb60fc88e71dc90b6e6488724842f0e649449317251e07e402081ef0436083c0f882f9193a4b3447393350f3249ec395874f0ed61db416d82170f5a12e400480b3015e057c0458f5311f63ec23d6c6cf09da150436f8527053e0aac44c8f15253e3e6216dc4b7096202bc05a84ed0dbe0acc1559022842708641099174845f15942b785fe842708640db915f07324a24405928f262e225420781f9008207c417c8c9d259a1b3c014821707620ed410984ab0a8618e439587290ed6149c05784b709a2135c3a683850f59084e1cc928910164a3c98b8895081e07e402081ef03e2327496686cf070e08bc1f982130aca15bc1da85490c720b6c3d6c5ff07c231d216dc38f070a05c40ba820d00d5084e10782f903f218e4387872b0e5212e4258876b0eda002405980af016a13440af82d10e9a022c19c833b17ce2fac12f8212845f01041fd855505b5085e221867b0f5a0fea0dbc219023618e4020839907e21c3c9449335193a4a3c93d92cd036e47d46559162836f01041cc811b25124a3c64e92cd266a49ec0db863907e21c3c11782171806487a117c1f900820e64944928f03de083c0f882f9193a1ffc96693351006202c98b91891c1a383c37f8895081e0ec41da83c107c20f8c25d822f231a138c2ff876b0e561c942e18c918e5a1a0c342864498f302a425b4c43a2c631061ea83b098531ca43a68b2186ee1de247dc2b325c906de1cc9289266a3274947927b259a06da46dc8d919391bfe8c489051e1908661cc860d0c0e4a2499a8c9d251e4c5c405927b259a22540db8219081e4aea34ad16304363eba10cc0410732459c9008c0304310e1e26b83b485b702a425c4219a346459c34a9200836f046c31c804107e21c3c8c58cab24c1046e08d839904321804982838711b60104944931707f2129426084bd0aae1bfc0db860907324a244058041102a1114225870f0c2a37946f491290f521a1c42f82da91a7234c254411b82361bfc095906c91e701041cc8bc6870f046c37f81b7008213d446d82190c2a445c4798815070e110c226820f1ef6051483748f584ea098a3f2c7e507ed236e0db86ff0236105430a911689e30c4c15d411b836e182437f821911b613c4020839925124c5c40583f707f2110c2268555225241bc7bd8687088e4ed40228643041e022c396811b0e5113c637f839d0432236c6148041073213bc27a84f111e644a46f28de919de4a241c3928f262e08841fb83f91ef6110c2aa88ad20dd236e30a81b69123224498748af83520a9237fc1b70432182402081f907321804958928910164a3c0f78c6f082a1bfc0f882f9260a4cd440188db0c2a12a445790a891b701040fc81ef18de10549a58ca509de18547258c7923b51bfe30486fe90c7028c94946ff808207e41cc860125624c14944880b251e07bc637840f164201040fc83990c024ac4982928910164a3c0f781f105f218541ce8c6f081e4d2c65284ef09ea0ed425d930f0aaa1ca437f872d19b6191434390448dff42fc6d48cee854b1a1c313413d824e05c409e85fe84fb1c2431b42318176207a10cc1b70c1223ea0ddc2ad17d106de37f81bb04fa086438781b7054a0874223886300820e6499a86012512238c3cc92b1251e202c1fc83f703de07cc2aa81f703f60be466887830cbe1b7c15582b105460c149ac823105763662431c4f5043a01041cc860125123404958928f07f20fdc0f98555089a0be466446ff84fa06dc0dd8219054a309420a8ddf1bc613bc278911719de181c88e42a580820e648908415102a4cd4300928908861f34958928f07f2155483c912d054a1bfc3cdc1f30e4f0be415d46ff841e086c7c28049115a022c80981430db30acc07042a5882a4ac41fc879109da128c1df83c10745086613e81bb036e01041cc870f03f24cd43009289193a1e64958928f10164b340f781f12696087410c821105f20a941fc86490aaa1cb419287270e9e1b6436f82ab05460654182818326b2004472e82308db309f41cc86012562010494481f9251e07bc10e8791037606dc25088db193e477a152c1f9008209f41cc9289251e07c417c81ef043a086c1078c9d259a239c30092b1037606dc20a8fb31e5a010c04c808708860fec2aa82bb216509f60dd81b700820e64387827d220a375c6ec90fb082a205499a86012512112c222879925624c14947880b19220fe4802855709ea129425e84c10f8e22fc9d1892905b61a1c32f86df0db20a9437f42db8c8e190c0fd873c84fb06ec0db8041073207e416d860125124ac4947880b03de31bc20a915f03f201041cc9289251e10540f882f91016)) (q (ReplayFast.packedGroup 6 0x4cd43cc811b0c024c1431c8caf076612ec6818f66995f1aac341874f1ece336c6578f5505661b7a681c4a5195f13d466d8f5498c70104221867b07ee0fec2078555076a1cac39182f9066a169c0f8874d03ea1b0c0c8490b8c0e083c020839918c6183493086010f2218548c5821b1fb232bc8fc88150886242c1e28d029217242c681d29f1e8532be631860d0c2a462c10d8fd90732498464e87ff266a200c944880b262e4a3c107811b0082340c6574ca38322063404d8ca29a07103c51c83b509d249aa664d3950ec1318e10786390c1a18540d0821b0256318c6648f6f00820e649448601262e1e441fb844321c642cc94f8eef1a030f144854cc9882a42ca631c6390c2a068408d8f6f18c63322677c19104e233b60fa890e999301041cc9289251e4c5c4058cafa5520fdc2aa844317664af494f809b03ea06340c88ca385da0782648c3992512180498b930507ee12942218c7589da0efa636c28d04dd318e207884d076a0ec425d83c10732180499a930524f6200c8718eef036a066c31486d509491aae355825904aa063262fc0a52109307e15d830b03ab0754148818e980712ec2aa930e891302948474217814a42420dbcced10ed046e0db839925122fdc98b928f0912046c10b8041180607bc60f8c4387ee18fc3354c1f889a3dec60f92929807046c05481b70442122410b8c62914f02d413944898c2a046c10b81b700820e649449335251e4c5c4058bf724f61e642448c0307ee4aa42aa88a703e6111c17c8cd10cbe328c62f84b909da144c36f829f05660aac1399006914f0e6494493172552155402083f7089a110c3008791041e08747bb88a721f612dc25d929f07c2003c77a4c03891206dc1cc928917ee4a3c08d82170082105487d8c75043a07bc31f866b089a10546484489836e0e6499a927b25124a3c10b8041180607cc17c8489088e181c881819d053e0acc155900f1132443a244c1b707324a249478041180607bc99a927b17ee046c10b865d0c72103c31f866b089a0fcc2448c432526317e05980af18ce3faa621c1311a8a351c1d883d507a60f44351822f189112260db839925122fdc601928f008207bc31f866b089a046c10b8488980706dc08d8217043a0884244cf77114e4a4a08dc2170236122489348af8f4223aa244c2170236122430a91008913085c08d81b7043a010494d81f305f20e6499a927b09123dfc949819d0556029c886448980da4b9c601829f055622648864217842e02a40db88af091201041cc9289262e07e4405928f03de31bc20a822116434a4c7d5448980820e64944931703f2202c94781ef18de1054110821d041e07c417c8c9d259a18547c4848903f2010434389050c8a3c243968c5e915f085c0db8c43015201041cc9289262e07e4405928f03de31bc2078221041e07c417c93351006197431c86cf18da1824590855507f6198c5f986450e5a0ec460883c1115e069a590c4b709721ca439584d109ae1d342e58b2098db088410e92931f15317e94f844318be1ca2621c217008206dc1cc9289262e07e4405928f03de31bc207821d0c02310c059884d0c2a01041cc8c131dc1310e0208399251207e4405928f03de088410e8c9d259a1854303929318d9085e02081b707324a2498b81f910164a3c0f78c6f082a046c10b91d9008206dc1cc9289262e07e4405928f03de31bc20a811b043a085c37fc61522c5085e10b811b0dfe302e05290bc8dff01040db839925124c5c0fc880b251e07bc6378415081e087464e92cd02361854621884d0dfd085e02081b707324a240fc928f03de088408d821725263eea10bc041036e0e6494481f9251e07bc110821d023618549498f8e836f085c60581b7225932ae1f283b2994f169c3a643e1882a0ea210cd2bf0f2d085e60581f907c2010438781b70432477c1cc9289251e202c98b8216836f18540db4c9f8b961de2608c7290e4a0d743c34c0b8c1e06da5f3c72b0e460cd43a64bb786721d3244ac2eb0e11222e05a827087c306dc08d83e0874b2edc1d243e18c1e0b4630a9222859b07c42fb826485630b441bc82cc854706a499b41b798222f9c1cc9289262e01041f0841507f2155440a85af266a1e6493d86010f22202c9478895036e44b45d981f703f60a8c3019129183e12e425b84ed09761b7460583a2854737a46f2829f05620a8c15982ab0dda4024884888b015e09cc25b82f909764cbc1d1847d08a90f8644a81b718220f8488b4c91a5263de263ac0b320d90f8644a81b707c244b2635c72d0d6d0f865f3839925124a3c99a927b112a06dc301912907c2307e059906e87c30f8460f90090566066c0ce81a9036a086c77d80351ef50f8e17c92e287c3379c9ee86cf183e4024159819b033a06d4107821b1df63dec1f183e1253e08bc23785270971307e60f8c63a5263dea60fc21b265e067417c829f0556318a608c1b7112a046c8934be7912a06dc87e48a7816641a244ac1b7023601041cc88a717ce105440a92890c024cd422193170f2249ec3cc83f90aaa18348a2889507820efc9ab84ed0a26404c1598c1098073dfc635900c97cf229c0db8be700820e649449335262e49ec30691211be637d46018c1f07620ecc1df843b086a132c28585fe983f4d5c6fa8df307a60f441eb83bb045e3c0c25c81b5015e066c15990129807) (q (ReplayFast.packedGroup 6 0x32743ff93350f3249ec30087910c72010416d81f103e607d40c8818d04ea1c7c25383f707f215544228287816a0a1c3d686c3097223141878c9e908b110c10788452346340479081c7253e456c10d8fa4908b06a442286152365129e1cc8c9d0ffe4cd44019289251e010420a84a7147a19043d68d3724151c7e08d839925124a3c02082db03e207d40c8827525850b6e1cc811b028a0924944928f266a1e6431c804105f20b6c361805b2145129e20a84a68d871b3c05a87ad111609cc6b2829f18221d3c38f94070dbd129e20791a314720ed426b91d285b70be41cc811b028a09245db9289251e4c5c40592d1257e32743ff9335100618e402084a707f215543948bb303ea064413a82db0d8612dc05980af04c60ab47fe44a7882a129c02d90b2976f016c8714b2187f215540549348908b211405780b5205e456c53fc2b30335211625b84bb09ae24bc8ca821b25263f923fac3050abe215442246ab80b6423a253c40f14720ed426b805b21dd0b46145888a8493180c12481450236348435542a38c360e8a14bc57b016612e2124c1450d56086c1cc9289262e4a3c40592d1257e4cd43cc820f023618e40208249082a20541fc84430aaa0b445d981f503ca0644145876d0e9e016c2538297062a1b0c25b84b1001202bc27692d30fea1b7c1598f508493183412482a3016a2c8247dc1f514fd23163918ca7096d0a8e124839925124c5c02d92d1257e18e47b2860d0082010c00580af0fea23142aa83fb08864af41518682918b1cac17c92d323311fd63b5876d0cf63062355c60d0c1e1aaa3d6c0b51a1d1aae02d9084894f0b6c394833106290b6e3bd8bb685a31a0c46287228547127c04d93b685270ab413342498526092469442938492046c020839905264a2499a87ad251e4c5c401867d03de07cc51e8c2c8527183c2534249841e046c306863907321b3c9449335251e4c5c4018c630f5a086c14981f5031a1aac341876b0eda092451e92a90aaa23ea149c20f0f5a086c31c811b07324a2498b928f18c6202c99a927b0c1e183401480410d9e07c417c82db0ed61db43fa81a91aba0b4415182ed05263f0c94f92bd1adb026c0f042a38322094410282a31f86354426b839505ea1b226aec19b053e229c1558fa1195e02bc94947f58236086c10780290d9e06340c7829304920b4419b81ff0fe930660af808a8feb39ec148839484933ef41248bf28f5b18e408d839925124c5c9478c63193a1ffc99a88030c1e183436787ad03ea06340c881a90d5609d4341829322e245dc3788d370c7a18923d6c63902360e649449317251e318c405860f0c1a010436781f105f20b6c8b882d122ee135c14986cb0e3e1eb2168c399193a1ffc99a88032512202c947804114723064956429389ae0a4c1d987ad0fea1c7c36242a3a5260926021808b016602bc0af41a1866e09241ca41459aba06840a2811b00820e64944928f03de07d416882a323150b466ae81a105a135ae3968d369abb046c6ae81451a41359e306916e9acb1cac39285a1176d35760d0878d8c1a183c8b741c39b7a36ec1ca41a1828a1e3469481a10c0e18248ba41a18c7201041cc81a103861854944928f262e07cc17c8d5c9ac31bc43144d5da3be430c20a82bb1aaf155495446c38d861ca26a9d32303dd1e363c681451a51353e0f781f50545352e155819685470a8c0c64d4789821af26a1c2bb215124360fa84150c8218fc8ed91e10de2189435c81a9121934ee15582629a6f1bc435c4d2f83de07d40c681a9033134866978d208d571aac12c83b11a6b125c9db4d299a5234be0d48399266d34a608d8d2180820e649ea818c8f1b180c69043098a3e03c2143c28706110f863c692a107c117de0c7818d04ea07d413185f703dd348631c860f03412ea612a86a6966f09d40c7490b855623d60cd81a911e905160a2860912162cdc5d44d1b851634660eb818e9a2304744034ba9975245d247ac8f5031d343e1468cee98cb23fc1314b378c060512495c815215122c608180ce8f170a7c0cd41458256242c0a290bc8d1f4a7c79843e3a53e3c320a2c3e3218631941f1820f0c721e2c34781a104360e6430087d10082477c7e088150092110c0a2808b2092050c36c468f87324a2498b811b008224ac59b92a90aaa1a3a3c5c3990c021e44944931718ca0f8c107811b008213d447291df20921e2c45888150436110c0a28fc098cb0f8c31c81c303422ea610d90c318b23f021f1cba90c72183c0d0821b041e010463283e30f7f0e643008791217e42a440a8443253e340477343e387320f8c99a87990c024c1413f80490082343c40a8443011605140a183990c021f443df86d92049343e3df91989a07155439343e387324a2498b804109ea239445e82bf06260f8a45ec3990c021e4494493170082205445e8443078a051494f8eda87c713d41cc82bf07c6466245ec415117a0e8a472d3b501562392632c6390c1e068410d8f6707324a2498b8ba90c72183c0d0821b1a051efe1cc82ab18ca1efa681c3991f561054954855509e20aec1f18f9a975318e43078ba9034132be15982ab20552ea608d821b041e18e41cc92890c024cd49479317260a1e646318caf18b2340c5d486ab0d061d3c3b5876d2526010c36f808b0556057c05690989a0713d44318ff28db313d436c4caf8732) (ReplayFast.packedGroup 6 0x7cc0fa82f919a218f4303819104ea351c10a9339218908561cc9289251e01043cd409b818210540a2839925124c5c9548555008220542218287032e046c107821d0fd2181c7018f8b210a4af404d8c1e8183046c0608215043e34848af421f8c0e065a10ac145032e030410e860722bd065e0a28197042a087c20a82a7088e09fa153c041102a110c1cc86010f224a24143820f04fe340430a868f1f7509fe30a921e843f085406081970c2a476210ac145073203040cb86010f224a241438041042a087c20a881508860a9c22390d6843f0e6499a880325120a1c5fb880b251e01048fa8e571caa458c7d78687043a19a422381ef0eb2103c64c81f50dee010c10f4215828a0e640608197266a49ec300879125120a1c98b928f008209fc20a88152552110c2aa82a7088e46247ea8049115a002c0588214854f083c10e8f8f231234041f1427f87324cd44019289050e2fdc405928f008247d472b8e5522c63ebc343821d009219ac22381ef0896103c64c81f50dee087e0338625013206d479441978182065c10f814507324a2414380410c2a09fc7b390bf0f7e083c223427f808224ac20a804107324a2498b8ca5266a200c300930517ee202c94783f3217e392c72784ee843f03040cb82a7028a0e6464e87ff266a1e644018601260a046c30a82bf043e0bfc22391af11ca09fa10fc615057e05141cc8c9d0ffe4cd44019289050e4c5c08d8041041e0bfc1fb92a90cca15541e3821f053e4fb435593b8843f05141cc93350f324a24143811b0dbe1b6c27a88e50de222f410f43c7a3320c4c6a142ff882a466417f890c854f065c020814507324a2498b8ca525a24afc99a8803050e030408d84c9057e07d40fb81fb031a06440d481c704ea098c13282ad054e0be40f283c72552111c2aa8fbd06fe41121e3c4150c7e393c8ed8e4b1e4a0a941e38c76857f05141cc8601260a4a241438bf710164c5c947804103de07c41078c6f05f2105431183f3057e13d4254462387f61554395874f0cce1a1c8ed44c98c2a065e0a280c1023604ac26488b507324a249478041043a07cc17c81ef03ea4cd493d811b031a06a40cb829f1252111c84f862304e524a61cc9289251e010410e81ef17ee18fc6628c24916b13241cc92891016422c84189290d0e105445a864692530a2c84044c987324a2494780411252087415584c903dd24a61cc92d1257e4cd4401928917ee010451e892903ea06340c881a904ea422c13182650d0e18940f286d30cd128f640a9082947306a40c5492980820e649449317194a4cd44018601260a2fdc405928f03de4d2c637841507e637fc8b284ef895213bc64c46ab80863e6a10fcf9b05fe3f0a10ac21d195e0672060c11b028a030410a86ab03ea06340d481c9043e0e64303873d21091aae1cc8601260a4a244059317251e197402081ef043a31bc304840f076a0ec425d83d522de2fb42524215818205141cc9289050e046c0058045042a07d40c681a903921aaa361c21d1a951aae1cc873d05b7010c7b04215801601141cc928910164c5c947804103de08746378609081e0ec41ea9084818305141cc9289266a200c5fb880b262e046c02080c105b608540fa81f703f606340d4821f0d561b0c3438a3d0c4a31ec32183f707f21e0437c86f70b1a112c2228db90fb91cf610e93368d570e6499a880325122fdc98b8041194a1aac1fb83f9088a155c3118687054a189463d83c10f021be437b83b30fba12ec6488da88c47029c84f421f80124ee210ac2db001203040a28399193a1ffc99a88030c024c149448bf710164c5c947811b00821c3c0f881ef043e0854637840f076a0ec41e086230d561b0c15281a9258d1b0e05391c68d57103c1d883c1076a12ec1cc933510061804982928917ee129498784f507e61b0c84f80ad1ff1188e20783b107820ed425d8417269602c405586ab238e38d43438a390c46191437c83250e791aae252930f09ea0fcc361902a85b703040a2839925120a1c99a88030236002c16d81f5032206340d4804500863d8c7b5828d0d0e18943788f7085b7002c0608145008a010c02083992512202c98b928f03de31bc1438c9d0ffe4cd4401811b05b63f547cf8a3919de0a347ed42db881e0ec41e083b509760e649448287266a200c300930517ee12949878f6b07e61b0a060c14507324b4495f811b0d5603040fa82db032209d413182ab277223168458615217d030608d86ab00160514095804107324a244059317251e07bc637840f266a200c300930501811cf639e88bf90be4ec2060c3b107820ed425d80a30182063c0d482a521ae3fe4422c4f509491b0e34386230da2199a355c1450082046c1cc9289251e0a1c64e87ff266a200c300930510164c5c387804500863da469e8d411ed6329434382db03e2191c32282fb081e105c2098a39076a1cf425d8929094a13bc45f42db87324b4495f9335100607d451e8191088e09d40f28264850f2fdc98b928f008211341108249988607ba0a2c2db0c0e182408d8249028a18e402083990d9e4a2499a92d1251e4c5c93d8799257e1aac3d6890b0d8621141fc8555050e46ca422c41523464cac7d947ad84363482361c14507324a2498b86c28e3f01d404a46c380824aec2078b20894f0aac0cd42db87321b3c08d814504922edc944928f262e)))) (q (q (ReplayFast.packedGroup 6 0x2dc425c8dd5096d2c366d785c308151f369448bf7275903d61cd92f0805703d43e68041005511b605893e4805700ec0ba816f010a020c734838f06fa11b401547cd9cf203d607a83fd1ce904e60ba817100c904ce1c5816f06fa05cc0778d2901e103d60ba803b02de021401e80f50c1a354207ac03b02e205d403181f50992102420780f5000a00f46ad8d63050e357a07acd59094217e42f5837d0aaa18142648d6901ea148c09c86090c0e180c3bc8d8109ea12a444787cd24f62e1c0998c7f0566380a099c5fd071e1a9c27a8ad102ea05c432f8e1d18ce0acc36c823b148a04cc5864ad182de05cc6468b8501ae2b425c3c16f02e6324c5c380d715a504e61c5837d027103d63028d59094217e42f5816f02e63a2c07a86070a3d3a2e6ac8605094217e42f5838b02de0df40b98e8b0c0e0c22745c0ad0c120b226b4c03b1d0e00f46b44de580023792162c16f02e602ac16280ee9d0f05d40b780849d0b05d40b78e8388c60212739c1ab07493566739817502de05c401d803d1ab201941fe80849ab339cc6ac85791a7d39e6020803d1aa9233e00088ce9ceb05d40b8803b00c9233e46782649ce739bc020805b1d0d21860b78173015e2182737c0411b6539ae39788da9ccf05d40b780829cbf03140a58e5b0fc139760b78173008a03c46b747c5a7461f1210cc21904cd349e1e28d269cb30f1437883a711aa18a2727c20903213926145818e9c8f38241598d848a53091c246873a8a4b14a42f285249c8b150c28f4e4180e20d2c0a746fb85c61bea71fc3970732475a71ec0b51c7a09cc71cd36106aa05842878e389c7b02d41ad80ed1c77058471cc5c7097138de21583b09c6b178c2f78474840f081c100831e9c6707fc102831e911b129444683a69c630d742e586e90ef138ae19c86fc91ab1e4446a40bd817a01a2713c04b08c61022712c4690811388e2a287069c4304ec0924e1f9f3646cc22691aa9c370d8c2e981609c330a440c54de58982379270bc5c50e421dd2225c3610895385612793b69c23150c2a083b29c1f10842e483b30a820e52705c3b508160ec42a485c30b3a12441ca4e07a02e02ac8404df98b8237e2702c55b261d38061488dff83a6063a6fec49b0d51112e2e7844a9bf715dc25c4df98a861cfa6fbc44d07f537d61738dee81db0d6c07685cd02c51eee1fd87bb00f937be1288333063d37b60ba81731bd90b060b78173058137b60e380309bd305c40b980a726d537966f283a89bcf00f40034de5911a4c3a6f1c3170249377e19c864b0dfa0ed26eec6550cae0ce42d487489bb7124c33c824f0d51376632c8655092e1aa26ebc5cd02b937562a08dd18b920e526e6c5770815372620a88b49b8b0d542e3812102bd37061cc92b484db0a34136468185521a026dec5450e1536ee2a084ab0a4536e6057851509691e2617a87889b6f172c1ae86e90ee936be21484089b4f0cec328874a983306d43148c190335368e2bb840b001212da6cfc43d07612dc62cf85a5096d1356034806504a60282177c5ed0282135406880cd05de4d8a0d0c6990cad00a601481a0827b00a409e422f805208ba185c02906151cfe014873e884300a421045ff80522dc21cac0290bfd0c7e0148394863b0c741bb831e9b3304246bb4d97809a0c526cac6d7095136466b880c4983b23ec0f64c1b983630743888c149b1f20cc1324d898c4e23ec3234d878856208a6c1c5bf069e4f2a687c65f1a1d0a9699a8803054935fe059857b024d35ee0398071036d35de04c803295f72bec02f8a129ae703140fe8d719d4a1f9a6b2c1a90c5135760da81989a8f4d1494781f10c821c6a6a1c20f036d35063d081f09a6f1bc434389d88be301242f84d298a3a0b22690c1ad266d0b0616080ee822f045c1e74cd78022335c0c24d0f8cc206da09ac13518c133be26083a699a34b44662d2bf04c532d642c83a28fd701043f548c3808a230a657c3990c01329e01e807a994b04ec05280d0993f012c0454c99a5ee4b9a5fec4f517f932460268579081531ee09d8126846308c403e4c778e222dba637c04708561022631c221036d316e18192c085a70ab4169490f8082243a46dc8db0c91310e3ff8c9c985b3a943f84c25835a06621d2c01107491bde37b8264836f01040db4c1f8332306698f88d697db0a7c13a826e966f06a459b41b7836e0fda5dbcd0b0e2632d25d9c04d27712d7e23184c8964306a40fa87be904320840f94ab38446066251ec21d033124d642f87a89257029c1384929853a09ec62d490d843a4f7a472c21d033922f62ad84a88db71b6c08e92d0904b0e6441248b580820fda456cc150e26312a3f4cab301b22d7a3dfc01103051e761d487910f370e5c30046f7a5d24c3a355c6f10d1f4cd440186288d031e740cd463d843a4a0a311c869126904063e2887b020113be02083fa8993011c218840888971a043bc43e385d61c2a1b6c16d0bc21f1c752887b012a0db408043c78b3a161217fc0a726e10afe1af8160854f13741e983b2850f1a1c46d864684ff113411080c0849302bc25a421f8af602cc25b41978de2189204dc1970c12026a060c04107324a24947931717ee092204dc11b032e051404d80c1042b087469040c18c0e45ba04dc145073232743ff928917ee202c98b928f0236065c02080c1082a4aa42aa809b03de) (ReplayFast.packedGroup 6 0x5bc57482e1810634fa151c1b700b20e141c7820d012e05bc0b881290cce0a8c1708e6f007a2bf2170c17502e228046e181f1102e2364170832f0c910b860ba81711402163c0b989ef0b660b846f48da085c309dc1a380d71cbd0a8e33385b30e1e025c0b78171025217e42f5838b02ea0df40b98341054627942c78323018a1f8472d9359102205340a583050ac2157c57480d504ba12846e3872b0eca373c29182cb275d0a8e33385b30e1e06dc02c8385071e083404b816f02e204a40ba82e11b660904395840d1b4a19d4151858f064603142b088110fc10a8e1a085b30e1e0e2c0ba817106fa0c9450682a30ac222cc42387af060a052c12e80d501b2035c50489ff0dd20b2a151cdc302ea05c41c285f30b1a16245088649140e1d3446e86bf0f8e1e4450782a31b7d0b861c2838f036e083404b816f02e204a41c581750bfa17cc1be83f1088227a419282e10b1a16242ab8a11140e070c26b874c864b05d40b883850be60bec19283211b4228444fe828d0e990b864f48667068216cc387809702e20e2c0ba837d13f60b842af87f501aa036406b88b310aa097450489ff0f5e24dc165814d0d9e1ba4574875d15f527ee3338341012e05bc0b881291b86345c2f5817502ca17f41c7837d094227ec72d8a310d4e371c5068ae91a1e1a243458e7514261e7c4ff87790a661ba45044a3182de05c40948dc3145f1974516c1450e5527ee04b816f02e204a433385f90bd605d40a6814b15d2035406c8dc7146228224f4c667068216cc387809702de05c409485f90bd60e2c0ba837d0b1e0c8c06287e11cb64d64408814d02960c142af8ae901aa036406b825d0942371c39587650a460b2c52241b7812e05bc0b881290cce17e42f5817502e601ac4f48a2b145e27ec20783410b6606dc2c78323018a1c3c3f08e5b102205340a585610abe2ba406a80d90942371c5168a318e561d9429141b782ea0e142f9874b1ba61c54518409782de05c40948667012e06dc6d98047071b103c20541b7881e05d40b8804100d607d403280431a7e01c49ed409782de05c4094866702ea025c0fa80630076010c0238d3f1b6601cc3f2409782de05c4094866702ea025c6d98d7b036e34fa04bc16f02e204a404b8d1f02ea2d5c1208da514ca0164333838d15fb34fc7428daa871b003c1cb8b4c812f05bc0b881291b860e3c1c28b5714ca0164106866706fa00546f68d9d16c634fc11380711746205c46c86490c8e091c2468097071a2c0c60a83250b3636421c6c16f02e204a46e1838f070a2d5c1068ded1b3a299402c8b631a7e2e8c40b88d90c920054333838d15f92d8e0b88175048217e42fe81731d0a35dc01881d707d12bf66ce8171071e0df469f822700e24cbc57e88170b1e23643248647065e091c24680c51ae2025a5abc17502e22d5a5a6c071007a354a56fc04b02ea05bc56f438d8e2a0e32571c1d703190e360b7817102520e346e94a6582de05c40948a650ccd2b860a68ae10fd9299609c8043008e34fc6bd8db2943b05d41c285f30e1e1c543a58a6493f3238c334466782de05c40948667143a27e45a68ae296af011c0314b4d8cf62bb6023840c93f328744fc866702de05c40948dc31b662b8c32e81458eca05146e741b780863a1c2218adf036d2ba62268c6295c7370c2f5837d1443371c3bc86870c0a36fa50ec72b13f305bc0b881290bd60df46e989f9143a1ddc50fca1f0e2a1c4c5c64a1f98ee2da250ec16f02e204a46e989f9143a287c5b48b4d0e2219f45b74a1f82de1c543898b550cfa2e3250ec16f02e204a46e989f902ea287c38a8713143a2e34470867b16f1287e0b781710252374c4fc817516d2285c38888e116de19ec5b349f982de05c40948dd30be60e143a5866713f2345c5c58b6d0b1e1c5c1918b95143e0c040b781751442091c0b29350943f05cc0b78a9905ae0b8c5b186c117252386107817502de110c574466782de05c409483850bfa17cc1c786670e96374c50f88e10d4d287e5b58b890e2a2e3a333c72b143e05bc33388e10cf62dea470c5fd071e1b8a333c72b143e05bc0b88129071a370c6e381750e9e05c44708666943f05bc0b88129071a1cac2fe838f1d1a110c0ba816f143e2b8c5ab8ae981123a5a571c74f1b86083c571867d1b8d2b8e0ba81710cd2238647088d90c864db43224ae1a69e03124fcc16f02e217f41c789f91d1a2baa4fcc16f02e22ba4570812913f23a4c5764adf841e020a4fcc16f02e204a46e189f91b8e1a1c7458dbe93f305c40ba816f13f204a41c285f31d2a2bb43a5872b0cfa19ec56f808915c63a5e03a8d3e9d2b05bc0b88ae915c204a43968e938e2a1ca46e946758bfa0e3c33a86a69d1b1a9c371c603276d1b062fc85eb07160df437186c10e153a2e2f983850e961cac3e3c5eb06fa181436044f98f8e210427c4e7581ae0b5c1ba814e9beb10ac637840b1c4e17fc1d8430781620c1c1384ddf87360e5c7944dd587360e5c8fa4ba3807a2e8a6b4c2210cd51b06301877889c70bc4360870c89bb13742718394919f07e446781f08f77113411187ba9abf4c340c34231846207ca6adc40b091e10321f0c39700820f826acc425192134a63a187288ce319c4249c4930d51324e1048e4f087a195c6ef8658991b130449744078856101a63fc351032237d40c74b85891e)) (q (ReplayFast.packedGroup 6 0xec73783f388d21032192c16f02e204a46e38d17002618e40b28173196e2c5c55d8cbf0b1e1bc429f8dbf07e61a6465d4279818a09861c7837d0c16104c11440c5870a17cc24280fb0e92025c0b781710252374c062816f02e204a46d08303041e004c2fc838b0e1209840a5c9b5250a052a130c16f02e204a46e78da10606345c1c5837d0ea2371c0cf8d3f044a367416482ab1589067e3a98751041e004c31c816f02ca05c40b9803d034a1c4458b8abb16da32fc2c780730a7e32b41f98679197503160b781710252374c6d08303090a03ec6e583850be61d2404b820f00260e3c1be81730d9e182c6e3822d045201b40c985db033e16c43888757162e2aec5b6814d0b1e052c3f687ef103a4d3c41792bf064a098413c80c4864b035c16b82b8833f372c68b85f902de05940b8838f02e62dbc58c8abd198616cc2c787330c9637b468f801d003e2eec650819f039237f43c48c71197a33041a383248c9736846e5838b070a24a46cd414b83da07cc0a584311cdd176e24282b7197112162f5837d0cfa1dda209c2c3182d0ade367816f02e204a46e983850be60e3c1be81730e9e03ec3a4841306020c0c3898da115aa2e2c2df814d0fde1fcc417893726aa197411481930586325416b82b6882705bc0b881291b962da458a8cb7069e16fc2cd873315c106964d6929081f7051404b816f02e204a46e980fb02de05c409485eb0bfa069403687df090a371c1108c4d185e1d4423b86111b9d06960b7817102521ab420981751a7e022422181a508d236cc7378dc0834b05d40b78171025234fc0448301082e2d5462681a51d4a16fc3f8814c882f371c2f585fd043a2b7c4368d9c834b05bc0b881291b8e17f41c787511b9e184c3028d9d0d5208740fe8c4881f705bc0b881291ba6025c356814508260c0c6d082fd0602069420b858900da03ec2ea85bf166235cc6844589871e0df49d2441782de05c40948dd3171a105c6e384858c1a36aa07dc1a5082605c40a687ed269e03ec2ed848d018a2cba0d2c5fd071e0df433986a90c1208a207dc14d0fe221a40b781710252345c009863902ca0e3c1be817301f62b5c6848247083e39d432e8c97034a08a207dc7f3126e1fc4434816f02e204a46e980130c7217e42f5838b070a1c4c20b8dc726aa183430586030e16107c6838d0501f61b4428f8cfe883f091c3494417871e0df432e87510452184c6e74413802618e41c5816f071e05cc5b48ab9197216fc1a784131966091c2468417029a1fc47528869012a1a4c34b8015003a198430c8bb92792305220bc16f16d20e3c1be806d00e601c46548c150cfe08b2209c171162a004c31c841317e2193465b83f78b360cbc1fb441382e22c54009863902960cac3258cb70b360fde3a0883901890fce123848d11110c9e30a8daa864b091c24683058a7e334a136c7510dbd05160b781710252374c009816f02e204a40a281e5808e10c4205414587160e141c7837d0289052e0fa817502e201aa04bc3850be605bc0b881291ba605d40f285890e92052c13680971256368204bc1750b12004c31c816f02e204a41c58385071e0df41818a2b14022904328864d0b1e0c9c04b8a53018a121409b87e70386212c2ad841e84db0e140b781710252374c0ba81e50b12052c68b801302ca05cc37e826d1b420c0c50b8a2b13de280452785b30ca219342c78539012e294c24293a084db0e142f9816f02e204a46e9817503ca1624147874883cb05bc0b881291ba605d41c285f314a229ec18187131b4229e43a481b7851e24aa0a5c1f502de05c40948dd300260e2c0ba83850be60e3c1be85890e9201ac21881459b66156c09b81c281f702d444586fd096d025e525871714cd004e0b78171025205d41c285f31b86025c00981f91b360c942fe817102ea004c0fa816f0252370c03180471b66010c2f580fb0cea05c400981f502ea05bc09480630076011c6d9806b081e0fdc437931d008634fc04b8a4d03ca329a07dc16f02e204a400981f502ea370c03180431a7e011c6d9844d145a371a009c0970cce05bc0b881291b86345c0ba8165070a0e3c0b981b7041a05142078139008e36cc2098417082a36940098a0b13ee2944136832306821afc0628a6b0fc24d3c2de8e5b0f5236ac0a5884d01f6347a009c385012e17ac0ba85f306fa004c387874b060a1622009c16f02e204a41c2838f036e08340a2840f0272011c6d983f31b8610546d283b50976105c2098399007605dc04b86671a2e05d40b98dd30d7e28144f9801314991afe0b78171025205146e1840f0272011c6d980430bd617f433aca2f08e9004e1a085b3064603143c287e10fce14cc72d88110296157c07d80131125051604b816f02e204a40ba8173028a292c4f88a63143a04e45018dd3008e27a46d94145870a0e3c0db820d012e05bc0b8812902ea17cc0a283258e96374c13683250b13162438a871114ad162652a871715010c962f5837d060b1ddc151c60b0ee909b60b781710252374c2f983850e96025c6e1817514a229e418187130e5e368453d8dcb051a09b436086c6828b06dc02c816f02e204a4151872b060a39bc0a24305812e05d40b781710252370c2f5837d081a19d453b867b14410516151872b036e01640b781710252370c6d992a910ee1e840f78305028a371a182c20f02ea) (q (ReplayFast.packedGroup 6 0x17042cf8582907311843284837866e08323fdc859056d1fe60b8817500c51fd640587f88fe310dc04f80668fdb10fc0a080688fcf0e5c5e344d5888213523f0c351063d1946213865087b30f6401947df8de20b4a3cec40d1ab637423c5c5c702b91e260b9817101951e160c28cc50ff51dd61b087768417082c101831e830f09ec0c3438d871a0ea23aec21d18cd1d5e10e8c248ea702d4137474d9ab6173c23b474186a20c6a399c2a911c91cc62ce85a508151c4e159819b0dfb344424346fb84f634ea37ac04708b6109c20446f38aee3734374cb8508191b063c5826e8d7f06b400883971a4207045e392ed03ce060a357d31909490fd61fa930e8d2722441fc468f830a1acc3144679802219e233ec415082d061e008839725a2070420b880f25da1af432081868cf30e5c33ac041178d19ce2ad80f48ccf0c0c0fc8d5f119d194621783948c97160c00945dd881e105a2edc0470aee37340f2842f17cd156626084e2871b15541c6430582d60c1229fc00f1cb1138e1cd892281f71e0c07d4231807a08c2242c1671b0504f6022813c890316c443e441f808e37d220bc0110f390d96705840884770d1c1b24239848e08e20cfc23b033d104e2148b0c83c711ec0f141df891a107a0eec1df07120772208c53f0df5101e0258e82874f011c20343758b8236ea160c0ad05810c9e2cd85dc864b152c2714323816a12d2180c3571c2d0b0e2d48da6856f003c1e283a684f30cec2d3874a84c3135c1d94239891a024c1b4841e845b2fdc40241c3841206320cfc6630e7505960ca80ff057206f43ea414b88460ec424884088203040404a41358b361d0207dc48d106e1f6a04bc60b0d51004e0b781710252004c048c6111b55004e0488097002605bc0b881290e5203ec25b84bb0e5a07946d983991a52372c0b980cb04ea32743ff86bc81f705d40b8800900c619440324091871617e400980971a521c240b781710252373c0f28db307320e141c7837d038604d40a58d6f09ea024407d8da516ee248a07dc16f02e204a4009809703ca36cc6948dcb1a2e17e42f98173073a03ec2758cd5159a33d45bf8cb119e22ca4208853f06461e12048c37d070a05bc0b8812907160e3c0e18135029635bc6e784f50bf2004c04b8d290e1207946d98dcb1a2e05d42f98173081e10f44698da509d6155c2ac80fb19ea29bc5bf8cb116522b3437a86f306820c8c35788870122220a0a5c1710026025c0ba80d50296018c03286510e51052e0048e5c826b17e42f581350a450516023840a826b17e42f5851f06fa0e140b7817102520e2c1c781c30736004c04b8d291b9e372c2f98173026a13ac6f8413582ea05c421e8d9f00d621341e083d50412347c6df8d9b0de206e434740fb87160e141c7837d0976130463c81c2818b05d40b78b7914d601c461740978bd60df409a8097054603ea04bc16f02e204a404b81351ba617e42f5838b070a17cc1be87491b9603146e787750e12180c6df86f1176e3432062c60b0269025e1c285f3028a1d2409a85eb06fa03141518096818b04d4062816f02e204a46e985eb06fa0a8c32e814b02de05c40948dcb1a2e17e41c5819f04f208e40b7816502e6098418082fd0e2a2b745ca8d150b6601c4116814c84c308e40b7816502e62dbc55e8cc3198216cc038834b029a1ccc116c2e306e9052e0b781710252372c2fc838b0e9e1c5c2d8871118362db41a68071029a1fcc49b93550d9e1c241924135818a05bc0b881291ba617ac1c285f306fa1ddc04b80fb0e9204d40a5822d18361c5c0cf422d9b8e17ac1c5817502de0e142fe838f06fa088469f808915be36cc23880830ab600240e181a58a2212e20a5c16f02e204a46e38dcf0ea2052c0cfcc1b0e2a315a0a5c16f02e204a46e38175044234fc20b8088826b05bc0b881291b8e04d46e78751189a32e447081e90442370469f8adf1b6504d60b781710252372c6e381351b420c0c60d88e1044232a420b8d3e826b05bc0b881291b8e04d46268b8d043a067c1618d9c826b05bc0b881291b8e04d411088ac826b05bc0b881291b8e1d543ab8d1702ca05cc09a8c1b16d22ae465b8239043a1ccc73a8d9d058631a209ac16f02e204a46e38713189608742098d9c818b05bc0b881291ba60e142f9838f06fa121404b80fb0e9203140a581350e2e09846e3822d0ea201b40d24261870a17cc24280fb0e92052c0b781710252374c04b80c5026a1c5c38985f90716098468582798c061c32130c65d070a17cc24280fb0e92052c0b781710252374c04b80c5026a1c5c0b9871315aa0bf41808d17002618e40b282e304c2341c123848d10a2107a130c16f070a17cc24280fb0e92052c0b881291ba6025c06281350e2e1c4c5c58dcb002619e434c8ce71b7e01cc37881a5856e373a09ac2fd060205bc0b881291b96004c2fc838b02ca05cc1308dcf0e12069438a8731143e275c56b8d0d0de214fc1718dbf026a197434c8d09048e244209ac20f1a2e05941c7837d1b8e08b409a806d0b7a120494a41a582de05c40948dcf1a2a1bc46df838f06fa0c9c3018228833f05cc56b816f02e204a41398c97015a035c6b7414b82de05c40948485041e004c0a5816f02e204a46e9848501f6372c1c285f30e92025c1078d170bf20e2c13c8dcf0e121d443a98dc7033e34fc1928711034a) (ReplayFast.packedGroup 6 0x334462d82d3097e0bec982811d0df212a436f82810b62158441a4a7989820ada53bc54b0e1529ae30883970c2a29ac3038ad7042f111434584f5055a0e5c5158a2d19a20b4c25d82750dde1b2410b4a6b8c2218543068397038220cc4f88397078628145b78d3b008222dc31e4675872e003c33a4a578b02004a490c3971241288611081f293d311642308395085a15a4205442f84ea10bc364493983560b72465c2a9119523fe0d481c291970c0c5104887814a43b2425d34309f51fd6181803d14d5192e2ad930886330df42f983850632192a3f3c7f503051f760588fec8f630ab455e438d85520ab48c74187830e0e5c47c8615055e183430883a905fb122417e42af814e24e20c3c2af030e0e3430a861100220e5c500875d0c491afe13d8cd08cfb02a452b46258152029486e438d922a061e35f82af00220e5c30686150c0e061c1c6875d09ea0ab410b87b114550e360088a050db22dbc4fb86250cfa0e344f847b199a20b4c25d84a48ebb4b8c0e08bc7263e07a463344f3814613ca36cc0a314ed1afe30882af0c2a181c22286af8d7e02948734625835a1892345c0a5211513ce0528f4c897b319c27a86ae89134cd493d875c871b00241cb838c80ef1b646338077000d120644380ad14f10abe30886150c1a27a41cb82af163222cc50f87e7166213d415692e325a20be4981811d0f6209b459743c3814a028c80043a9814e029485142fd814a029c85242af872e27a430686150c221224303800907864a24968933510164c0c93d848110960abc27a8a2b095212ec26085550816103c3ae89391196085a157c9e90c2a184430683970912181c1e1848110963274950933524f64b44981928910164a3c0048445043a4cdc0ce81a905aa0abc0c681f50c7a2e8c0f6934b00022d542318e2711fe10342078b630aaa0a1c32382fd09523a9c344868b09e60ea425f84bd0fb92d560528f7291ff181c30884631c4e1034207857d050e439a425c39715ae111427a8a2b0976130447f4481a66a200c96893032512202c947800911f228144fb821d0d0e1f345bb84431c4e103420785551b1212a41e08c7487870e5c4f4860d0c2a184424484a125124b4499a928f262e202c5fb92bf2606200c1e1848109ea28ac25484bb098223fc425809b0ab62d8a47fcad7055a0b4c10b8cd1094b1bbc47f448196aa2d9c222c0a521250f0e1cb89e90c1a185430884890c0e23e450289f113ee010410e8dc90c7a10541fc8687088e07cc221844503ea156c3348d8903220f041e18275077e34ec2768ec309021292244c0a3014e12245b68b689273029484047afa6aa053c3d7893896ef4cd493d9337033a06a4155818d03ea2e8c7ad80ab1ee52dbe0518b6896db029456b90a296d702948014b69814a3ff250ec0a714392d9e944928f008208746a74b63814e02948534b55814a43525a6c21d1a5d2cc6052907c965f029483f4b19814a41e250fc0a7143d2c5e45b826484f31c040c886c904f21b1a58ac39715ad2c36181909493d302a44f48615072e24544f28a0115af4bdc56b49e9815227a2581c72915fb1c8c57dc3570ef12b8686d80b123952b7e22693ea95af0aa46688b3703352b5636586c5159b0bc46de4ac587820efa55ed0010552424a55dc2ad18b52ae613a86ca95030aa45f74a7b94f602ac05790bc94f73fcc059904291f3029c47c4a7981623ff253bc0a51ffd29be53780ab015e436a537cffd01664172535d323265d2476154891c84330aa410c4a67a67a191a21fc437087d29960fc81ee94c701048674a57814a436a22fc46b08be0e5252ac57d03c91f9e052906887eb0e5c3f3860100021e4498283f50751294e97b8c4e94a311346e04a4f8afa102a3dec03d26421ef2526c4a10135292e0539108948b02940539098948300443f34a3981320192518c8390ae2159c42a4a2f814a41ba450c4f5055a22842434907a60a241a41cc40d1072102a516c6f109ea0b4a515c4f509c5190e15492e68c4b12ec1cb8c9d11b21fdc966868700220a943128185073e1bbc13a86430e5a1b32510c21d25c1233e1cb88ce943f029483548f9814a028c7f748d391f202b44694a1d8146409a50bc6870459284e05489e49097029c052909a8bc3212c2f04a0f814602a481a4a0b8e5a1af2502c0a3014a3fb2501c0a5215d280605480a5211127fe05280a9215927f61b5889e93f70c0c0f949ef93de02cc0578ff8922b02a448a49f7814602947fc49f1814a028c7fa49ef8146416248ac0a501463fda47cc0a320451f5e0d687d71849204612a93b6837f06fc48a88f88ac320442b049e9814a41ca4f2c0a7014a4272495ca39033524a61548c4e924707840c549118d0e06d460f862691c315f420648cf8022233a3dec81f1745168e3de807c885f1bbc3144069801210bc0a285a300d1237624b86a291a702c47f848cf807a2f1a456c1ad1159074e0e98e189167028c0958fea915b0aa40cd4891814a427a444c0a501463fea443d0a3015640ba0c3c4c1030d1a3e0dc868e910712ec07a43a5806600c41e081a907491fd63fa864690fb0ab46c5422d8cd608b4612486d801221b21c6c60101ea1e441c6486d81324a7c042835f86be057a42cc5e30bda148221fc43f07291fee1cb87fa90ab011c328839508b21022428c011072e3372423c40d0812)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18f475040c582ea05bc3f180c484fb0e946a2413d871e0e14003817502e20194021820d008a073401d81f507161934301813d0c121f1c2aa81d904fa1c9417c86071cd239dc66192b307f5330e2268d5084fb1d0c13e464d82ea05cc0198631006104f61c78385041a180c2f5838b027a181430487c709e60764391827d8c9a09f265fc21b0fad21de0038139008a36923fec7fd03b50f7e07884ab019907362f585f30b0a04f2003c059071e0e14106843d0bf205d42fe8173000e34941ef8033006207343fe43df871605d41c78173006600c40ed83df1c99001e02c838f070a083421e8de1001a01640fa840f070a0e3c106843d1ca60e640208007264221dc40f8cbe94af0c5452b4cc18c120fb25a7c3991cd128ce1cb8d230c7a34ca13ec5f9071617f413e47cb804627d21f5c17502de1f2a13ec6070c0a0fac13e4a19843606621cec0a506290b166f48314827b004c2fc85eb02de0e142fe837d0279016602c82c504124d6c1ce8a1905f63a640c38e6c943317e40b885f302e61e24066829b09d520ee6938e70827b0c5c18d80b102791f2e5a787cb146601e450c47cb82ea05bc3e542c59076103c1c2838f041a10c416242258bd605d40b785fd010602141128470997f4aa40f8855505f2004a65ecd8d15d234e2610c5f90bd605bc1c285fd06fa004c09e8314907707d42078c2107e239e441d81f105f2004c65dc5552559308602c8e87081e01640fa84431a86399a1d2cd631a3a352410e8c2111cd0b160fa8deb058a32ec30a8e6886130c5400942c582ea05cc1d242c18bf217ac0b78171070a0df40b9861505820c540918d7f058a0c2265dcd2b1bd6382473983c51d12181c7344cb9820e13840664cb78002311a272c4df09ca0e52659c2f5196309440f04c6389d21b22129c0b506aa318a0e8c1d104a532b60c78def032132a626d86c88f0f1de43c385cb0cb5329e2a3854d09691b2e0c486ca8e770c0c83540f386b603cc0ae46238a7600843108117822e02522efd0bb0bb342f41b8c55b21910d9e2ef837106ce176432f873b0c461d82625c11302c1073e0e7818c985f0a3462548b386b622ca129c253031904a602392f481db09a405a865b185e0324094812d009203b2269c4d3096d1f8617287e099430e6c9904c978d3a377264ac7431a521c942e2859d0b01299e53381ee98f341fc839855b20e131de84490950ab6421a617c0b5096d2ea63988c2e8c9f193c5d44c7590de238c6304c71a0fa1d4483c4c6981620494631c35b04e5313608180f0989731fc138433b8cae194c19d87498b4e1d22624c4d709691ba6374840a985f15043ce4c258b3a15042e0839497e32fc41d9491392261b2260fc49b0ca530761aa8316983703cc078835b0591305618b8355024d2fc61da8df9096d03de07980f70a9a17441ca4bef843608848c54bbb8536063a5dcc4630365223627683c11119294601f8a50949f0e640e049e9809a27a241cc047107103ee0b680fa8f7700fc3dd44858efa1212177c0a905dd067e23f819e91c3013452741b3809a23820d7c1b3035e4e4a1edc3db0e7d2ede17c8143025d2aee06f8abb04c52e5609d80ca96432c841c84b9380762f1a357c1910d5e06325c6c04717110cce199831497171d0c3914b8985f6002a5bdc2fb25a91f260d687c893ef0aa44fb4b1582e2033255dc27501f2033a17dc2fb05fb0bf45b147dd9c0e02b43ee490b8556313a05ec009017920ae053882a91934c7c48548c786f60c52446c0111119224605388908f330aa499a8bc7258249ec0f4c1e903390bee17e8a450f320bf451788c9166213d41568abb05fa2cc41cb8601266a231c17d48c98c262c5462f479995760bf41cb81c10c024cd498f8833260a1e645bd8b3109ea23225bdc6050c262d544568c5e96f31b2c36282750dde098c5bbcd310db92db60fa8b6b8e86196255dc2fd15762da605290c891eb0aa447a482ba13202ac81247a78f4e09d4132882b105a49ec9478c1d03311e9e0c78191035207d43d381988eeb172c3ba40778fa64c7c03b42fb96c6291417d8b3096cf184c62f46a784b21a9a55dc2fd148a0c0c5b1839715762d8c51d8a449577317c3098abb16612d8e05280a31fe52d5605290be966302948634b2f814a4312380c7010d89069e0d481a69633075c0e14afd8e86194a38cc4f50e2518963a887188753082499c42fd8c2218543068625042e0e5c1d482fd055d2af612b80a094ef172c3b94a6b8e5a1bc435b48f98e8634a43928dd906f61e1a33ec7511041189610b88f885031b1c6ff8a76842f18543068281042e18441cb86251402122433e40bd8412393c21880bc93ef393c0e186af84ea06a496c4281922a085e10b86110d5e0a02459c2e705911d761b187788d5f18343038011072e1abc3ae8b6f13ee08740d681c1263e352a140c2170502184430688b316620e5c2448b1891130ab427a88d0842f222430886150c0e085a444c615140920d620783c383ea195a140c3c30c0e185453583f10c222c540bb868b05021112279c74315fa34a21e1c0a30c2220d430a8a05072e0f0c27982ab14a520d63088a6b0012118c20685550c2a28140c38889072e0f0c1558c5b19a24c2407a8b6b04ea1b6425d85618e861b2a25fc2ab25cd0bee1cb93bc850313d41568397145628b49de860125a2) (ReplayFast.packedGroup 6 0xee618b816f02e62e1c06e80db15350e8e1598eb8873b0c5c0b7817315a2037406d8a96841b0c5c0b781730739031610680c4858f083402c4139841a1602087c6110a45016608781390b1201645ab410f827205d40b8858900b24eac08782c7001e347a163c1390b120b1c0b981710012033425d803b072e103c98a410f8272162402c85f30bfa110420785f902ea05c41c78173058e00240228033078219341f4810f077230842aa8789019a136c13a84bb0c1a376439683a310b6217498b880f0d7a4aa4747410f8bfa17e40ba8173006619341f4803107160e3c6f4810e800f001c9d5458982563692239c21b25562e8a1f5cb5301ae2aaa1efc39b178d0e960258e24827305d40b8806b0272001a18bc013062e01146b74317802605d40b882c70ff20c5c6be420d8152083218cc0b127ad0c5e1208006862b2ad406c8c8e85c309ec3c24225835a0602015c1ab0f66066a009c02b044a0e940098c20844b0894009c0ad0056004c0b7817301de09a43c442c1974a2f3c03c8b48844b00ac009816f02e20e141be8315044a0faa015c02b058202b49e742c1805617ac0b781710be60b042c0857f008a11b2162c29f05f2229a0e6c1cd265d04ce0088184805700ac0558133000e05d40b893aa826715e42be8132805700ac0ba8171058a0ee402382411c5a0b1e0ba81710ff201640324139808e04e2162c02b10c238ba015c02b10c20b14163857b1b550b1e015825d015e3082162c17302de00ac05780f104ba0e141be8317002612ac58a42c1815e05bc0b8817307bd08961c2837d1b2d08360b8817309b203320c4c429076104f62aa8126805700ac0b88173014603343c484bb04ea05bc0b980ef01e20a7c27688d0805739b430a802a826703140b78171070a0df41708317009a0492062c5eb063100ae12e80a30265006e10d9336800f001c309801b008600aa041c08318e603645ad408381b6035c5b9402b800e006c30a8224803704f400d802b17f6001c062816f02e208341dc81250582049a015c0070c2a1624003860f0bd617f4239837d07160b2c7178d511cfe360473b82c5055a0884602401b800e18540228daa802f2ad455886d1156d001e00b8007010601146ce4017827a020c004838b02de0df40b980ef01e21bac16440078056360404180090f1204f41c5837d058e00ac7178083000e062413a802b169e07d4154817302ea00c401d891d002e09f468f80491a39005e0ba81730036288c00b8a9c803705d40b9801b003227b2360c1a903121b0233fc6f118310fbe20787ea858b39a46618e7684fb2e8c0e6d27d189d03160e6827d05c1020e16280c502ea05bc041867f01090fae0558126858b0b149dc8db2873b036c06e8a8e858b0fac003802b1cf20e746a481f5058a15541fc87eb10de21cc17c927b257e34fc0b78171024a02ac0588d3911ea3532162c3ef0026001c1c2837d05890fbe0b7817107dd0e760fa839d1c050fbe0528126873b2e8c40f92b1073a0fac1fc439d870a0df42aa80131bd20e7461043eb881e04e2062c17502e2019420785eb0bfa00ac2388e8703ea03121d2c0af0419031673b8e6915d23542015c60d018a00ac6e340c5800e37a401581f5018a01b473c860d1c3a390c10d81ef103249ec48586111d710316015860d01890b862f583850be60df418b857f002503160ba816f071e0df41148d630092020a015c1f5018a04f417083b900560124004803b02660e92015c38f06fa1974114817502de05c40528133024e00ac04183a4877317ac1c285f306fa295a170c13d018a0e3c1be865d045205d40b783b904fa0b821dcc861027a03140fa803b00860e966aa8d491a9a34e41cc821d055232dc540427d82de05c41c2837d016635fc6f1413d9bd2001a062c6110bfa19741c780c5027a07ae30386a8818b08842f585fd0cba01b423a8e79071e0df411481f502de05cc430820d01de04cc14f827d04e20be41d280c507720c4c0f592e71c1238342ad8e28877308840368e791b3a06740f5c805251e07aa1d2c5eb0be61604189857e84fb0a7c110806d1cf207d40f78819103e49ec958826925ce004c70485551bed08362f583850be60df405680ab14ad04f61be85eb0cba1de411085fd00da11d41c78229000e07d42fc838b02de05cc167883b154e2d4461b8c0501ae361465e8d931aea103c36982ab186635e41d28c6d0e11001e0fa85eb071605d40b78171070a17f41c7837d02e6083400383a5027a367c032803b008a010c2c483eb07de07643e383d50776184430683b901e21aa43bc827d0ffa08842fc838b0e1620ec3f18c31173630cc30e8d2c90770e2c1be82cf02ea05bc22688751d22391c60747fd9be634cc7508e1d001a32fa3e3c3ef0bf217f41f686031cee2d3c3e347e382ea05cc5538a35003a2e6a3e3c63d1b390fbe2fc85fd0c2a33021f5c17502e201940218045039a367c2fc838b0bfa0e3c0b983d707ca00c40ed86130c1e1c2c35486530e8636fc3078dc70bd617f423985891aa20fac6618e6887d7184c73d8e7f04421bc461943a582ea05c40048064827b21dc003838f03ea17e41c5817502e217f40b980650076010c09e83a500661ff401843a58b1217e42f585fd07de0e9441d847307d635421d2c5890bd617f430a860d08ea09f41f583a5078a28ca1d2c3971c26)) (q (ReplayFast.packedGroup 6 0x46406643018e861954180866f11f10e262b082990e86195436282f1171634a41ab81d90d3a1b843bc409796d61d0c32a84970d8a158417885e5012e2e2c3b783890d42076204bc5e516d61d0c32a84970d8a158417885750b8a1c94315870b118e025a5adcabf1e5606b47844b57851e136c0674b538aee1012209c4291b5e104c272464f892e193a5a8c03d044227ea272c3b50762124427240bd808e02f40054b4f9fda28149da4b4b882a05d259ec13b2755299601e8a6482731d0c1d88b6b0272194a457c7430ca90d7e38b866c8067040c0194085810a0d7c04345918442162c45793ac873f16441cf45e18dae17823b5c48b0f5110665858b290dae2cb21cfc483073e10621c4c7670ed61c2c1c486a888ab0d2c22a4b15957e3bec1e291288e3f08dc00e871e957f3be488e81b521f529d61cb911694b718343514a438efa33222dbc5b50b6e2f4217bc55305ee1c2a4facb9706920d145d347cb93ea1f2c52d49f58042007455f476394ea286c4fa8a43069a035c22a45e186921d8a24fc5910bc10d3e1a7875e84b7127c12d8e8c8a43179c2fa8520944331bc71b930b09222882192c54b064a0f8c13744b789ae12da568c29b26722eec65986c89577012c1ce44d18a1613440f54ab7988624ba28dc577026d1426284851b03d52ad630293c4956311742044a9f820603ba185c047061500ae006802a953b0a3c1374a9b851e2a3e138826f05f20a7c0e647d38fa6242252bca57008a003c30a8ee680ab002499c829b09b601540684a8d851609c418f826e8b0b17042c24a81814e001a52bd35b0016003c17d80a51dd528d6000830305991bae15986ea946711343e6480d807e37da0a6c04b101903f60498c2d0299036e16b80db01f90ee602383b888430cc42104a318b86123c0f547cf8f9e4afc55d4a23808e0e72510c38b075615c420549f9887a208a4f6c03d14410b960c39292849701342bc845e844f092c113837903c10a7617282c906ee0a72134c269182127a61558bea926b0bcc0f04841908224ca0a4c3b10766123c27240538206014c0a448f5808e42ea0b1c3c50cfd04b6093816302592346022813b05764a4c0b18126823f047c35e467f855619fa45ac1ad026521f61e28f3090ef0c0c6a347f9899e07aa35dcc430d751ebe3d790550a26486a3d7c5110a2a4102386c4db043d0d8e2bb84b682bf0d8c0af453d8156505a15cc2d5032a0ae205bc16b0b2a02da294c77d06421c5c66441bf8f82008430f81be88ab16fc03c86650f5d067e0cf807906961fe21b9c47f0cc6067c9a08454868f0d1c2de814e803f007c16b853d01fd0dbe2e1847486db13441da43698a520da43864007800e31b2080c36d06de0dcc080487589b6394209ac32f026921860b4859b126a0c9a319c2590c6637f21a0c70503d505361a0814c90bb16f420d485b85ee154c9b1416386aa058a0afc5d302bd038e071800a8f13169424a81ea8f071e0c3c48a9f01ba2a723c4c0d701b22eba3c1cb45151a036c59e45318f0614c2386c48d0f11077638681dd03c2094499c485597de3e3a41dc33106a6076235ac55b255903ae95f930301d6099498786b50e3520e626581ea8e2b1c540f843a7a61610fc1d3430b88560c2a3fec041188d0a4e43e82928ff339840a747e9855a0aa478947e3835a3c2a3f0c5cd0a3d128e10d821d047105862518e57273903ce07981608f8f159c205479d84b618343544789848e025239fc0a909b21622076c57b27da03b445240518206014401846f58012040c02a80ca8de7054407846eb833a4ccc07043fb889a31d41fd46e98d0e27e499a46bd81463132349c0431ee9194698881f08c9b150428f45ff8ab637022fed0df06064272118c21b046117e606580cd04ea12ec46845898b1212d22f9c6f50ace07aa2f5c33103b114fe0da853e800f001c6174589800e2fc2272c00709c9148e0038ba889bb001c3ce445f800e1ba221fc0071849108600387e081ef001c07b441f800e32b21edc00707b50fce003843e87d7001c4f443c3800e117a1dcc00714610e8e0038838873b001c3794395800e19421c7c00710a9082e003820a8717001c26e4385800e107a1bec0071c65081e003820686cb001c6fc431f800e31fa18bc00717090c560038e0e8617001c1b24029800e00a2117c007045d0c26003830a858f001c39f4241800e1082106c0070bfd080600393d283d7001c1ca41d9800e0c7a0bacde509821a4a0b9c3d108460ec20b8c429076905be3298659027309546fe40c580960fca02cc20104b20632009c6850785001e02c817102ea090400380128123110c45a40179bf615dc004840c802736ac0b7838506fa0c2402c85eb0be604e40b9805902ea052404880130bf217ac1c5838f018a15dc291860d0c2a181c0f08016818b0164062816f9bd217ac00985f901220b1c291817300b205d40a4838b071e18540ec860d002f0e2c1be8013059e17ac1c78779045207ac303839d002e0ee41d186610419005e2fc838b0e160df42f58779062e005c5c38c09191e2ebc330861d1d41005e2fc838b0e160df42f5877902de005c5a58b6516c219843688eb8802f17e41c5870b062e05cc06c8315002e2a7430e8ea8873b0c5c0b78173073a1fa456841eb8bfa0e3c0f5420d862e05bc0b9820d07d50e8e18b83a31c39) (q (ReplayFast.packedGroup 6 0x11fc06e8c3d188a309c2968021079d037633180750471033639485c50e4902de23f86968107180c32a4023891e28c41008b8a803f1d0c362801d0e0a1c0430c86530ac2025c19b82f10c721ab438780230c0e180c304862d017219540668725171600a403085eb0b8211e424c852701aa020c073835503b208cc00f80dd17ae2f945e18bb515ee2a8c3be853505ae2f3c2dd80b681bb1d9409a8af4803f2494493887b10d21a5c5e08aa11452007c5d840cd8c3218e438785990ad6172c0f5852708f2126406a80610107020c2ea80cd11de217c39c8bcf0b7a2d22066c0cd0b7a289c3ed8bcc819b2d1c42b8b3a8107020c5798bbd144e2f345e48bcf0b3614d407d4083819a020c5f08ba5033e2d22066cb43173a067c5ea408381061d9434f891f0a6a396c59f8b991c822892011c01d0e861b1431687430d8a007438287010ca6025c2b082f10c0619540118425036607ac2b885530d4234a2011c7430ac21b14178801d0e02182430180b90c32194c04b86390d5a1c3c06680dd08f21264011856b010605ac5e58b45177e2f4c5ee85bd024105ae0b585b50b722d020b5c16b0ede2f3c5f08ba505820dca0b5cbad16862e745e4834517a9020e0b3816d1429008e06e8479003a180c06687430ac21b1417887010c1202e430c8653012e18e4356870f0e4a00a403089f5037e16dc011816b0efe020c36b8af117561dac5d6408381062f620dfcbcb17be2efc5e98bdd17b60d9c2dd81218a6a1a7a06ec01d0c06033409087430ca61c0432a85610d8a0bc430480b90c0e1c1430c80970c721ab438781eb0b5617143928061005227d4011820b00be0c3c04481bf17962d145cf8bdb1c3e03740cf41bf82d60fdc57c86d715e105ae5f286d7176904863a185610d8a0bc404b8b8b02d634a2066c01d0e86194c2cc8725171604841248dc4817309a46088351059100a61a98028803b1d0c32985610d8a007417b8acd017210c42b087430d8a0bc404b80cd02d70d5c105416582d616d406c841a819b158404b87430d8a0bc40308e51019a0294375414f96121b5c58f40dd855a2de205cc7430d8a1584178801d0e162b34329809704061d0c3928b8b0bca17b42b086c505e20c242188e510b0100763a186530d8a1c0c1f985610e86025c32980b9003900e62968765123e24b49a1875f029e00e406e84fa80731dfc5778b9100722df20a7c77f19062c4c01c8c9a817302e4a014123848e06fa049c76507ee249c5928b0114122b9c58d8ea500f208dc245809281b70cdc17881d9067a1ab409180db16fe33dc6798c851652059c3bf8135048a0b5419788be8247048c16a814f0ebe2cb461f8cfd19f60cbc15c882f02d214c20a7c9311266217c41782b915fe0c9c61e412399162d74603845518f9036e19b82f103b20cf4356805f01b62c2c1fb8c8881b7037416a8a1b15ca2e0c5c0824710cd008e06d8bd3175a2d0c06e802281b7020c3af8931126e217c3f9876517ba2ed45a482c1179e03741a3408397be2f945e88be315f214b43bf803988fe218200ec5610e861b1404b833705e2194c381876303b21da45c587250b8216ac2f3861327fa01842cf8a3106aa20ec210833d0d9e18e4356870f0072007401180db0ebe2f7c5528be517a22f8c299816b0105036e498893310be21ec3b28bdd1546036c5da402397b22d0c5ce845517910076367870f024605ac0a780150046007455a805f14ba29645308a5f06020e220a7c2df029e0d3c07f87d5125a1d7c5b2816516b10d3e299853916fd053e16f814f090a0d3c499887b01fe14cc29c8ce0890b0b7c6728c37190614cc0b2414f85be12142ba8079029e1fbc43d882f01fe0ae42998539190915d65838c57187e314c3bf853908fe02da242c34f08aa24cc43d80ff0a6614e461c412382462a0c5428a8708aa2a2a091c123090a2aa45678455152512160b485950aea1b2c242852d15a61154555412382d22b245658aa7155e2b1c1978661046e048a365c47f15b6115455644858d3e121456e45758aea2a5201cc5610e861b1404b833705e2194c38187670ec607643b48b8b0ade1704308861300be00e22baca99152e2a44180c47f0edd020e23f869e8073025c2b083370e861b1417881d90e4a0c441aa84211716167c518883b0fd60c0401c86cb038500e60ed843d0f0615d401c8083162a008c3f18eec8fd715843a186c505e21c9441d8097066e07641aa808900c22e2c2aa82f9081e07d421e80cd0fd63eb417d8fc88ecf109421681eb0ae21d9c5c5476f8a5a1a7a3b5c53510c11d962c987388d3f1dfc2c9869e8ec7080c04b46a186f61a82375c7290e4a17142c085ed0bde167c38586530eca1b8612a86a88aeb15d424a8c1e8d430a3c199469f8f52217c39c469d82da14bc3b540db8a5a036a32ac5e30b3e13ca1a2c0dd033d0ad616a8195068a0ad22b5c361005106fe16a8195037d0d063a182550612076439487250eda1dbc3b4856b068217d434f870a86830d0435441218e861c945c5859f0b8e04842c045eb8b3e17040f545758a9e0fa22a9cb8b1a521dbc2f5438994d21d8c51b430190d627cc4f3807913d50a661cd8bfc8233087437540978ac20a3c14c80970231048e16a8a4282332dac3a18655092e1b141c4859f03d61c142a985450e0639441808725023210c42c041198246) (ReplayFast.packedGroup 6 0x13fc1cc91e703ca0e6c1cb858b09fe141c1cc91e70c1a47e481a8e551cae14148fe85410a8614ac31c80d708c60ff47d78147215a15f48ff8a770ea2270c4e989bd09060e7e24f839e81af15541cd83970b1613fc283839923ce18348fc90351caa395c28291fd0a8e15042a1852b09da18548b1826d036647fc53b8751139e274c4de894d0a5a11f411180d684db0e6c1cb90ac81af0e642de80d708a209b499f89010f3e4d142c986248b170e5c8548397073647640df8e3e8b034934285921a8a1f2e8407a422f83d608bc28784b88aeb4c7c3d083068ad70f5c19644fb96b62afc27d81b922c9158e0d48a7e83cf4cdc64e81e71231158617c82fe85af15b416b455fa61a23c22a9c42d084a07aa29cd0b90a670c0c84b452d856614b46334531856629fc296cd110dbd147e01e8f6489f706ac55f44c79d96086c783449d835604ca245c4150c9105a60b4858f0f52206c2d9855e82ff05fc9614485816a2aea234c39b0732479a22fc7310a9207aa22ac1ad083506060fc818088a71d4437444378ef607aa210c03b1941106e1cb8c9d03824b3498f8133033609d414f8752803706b400d40e5898213d40724419835a09d466b43fb9086241c24342ed873200fc990407f820600cc01b825700fe076c1bc82ed1896032a1fbc21b1ab90c1e9978453189d0a261448306839b0aac18181cc865f09ec19743f3882a32d2134c2751ad609a21f7c4990bd5043e2fa85e7021e14821e7c3031f4501960228e2080c7018c03281f507dd0b6e02282da87131bc436d43699ab6102c21681ea86cf00249858e3718de0d56398854906a7119c0f5434f836a28f21a4c42b07490d1e23281ea868b010401e8f9c86830e6c1cc91b8866f1bc427a82ad16ee06ea199c21d142d093e12786a4865f07e451a866686030aac1804327a07a02ac85b40e189ea0ab4070430f873228ca186c0a51fe10c2605290a8847b07e411e4301a5ae2fa217bc0a32061037615480dc85b30be416c42f5808227ea16fc1b51565033616f80cd1f110b7e10d822122cd0b5e2b181ea85ab09ec15a42c181be4ccc0ce42b9814e2a3215ac1b9001a0612125c0a511a10926057845e848f325400e424589c2244a100c39b145900e610080388487011c510423d807a16420eec2f503b908e601f83fa846f122c311420181aa1ec20dfc0b3049506f62b885f2835f028c65c419f861a31a20cac0a5172905b60548b5682d700f42c5414f81561bca09ac04103dd048e1478c62824315243c441178ba61d72080c1ab035d03ee006868e81df367c21e8209038618cc32b402d893a00b455e40e783821e842c540e58736224a06ec2ad22d1036e85182a9211d033610e8fb28173030c07740b78a0a07aa04bc4690365007e2da801e812b00443cc4093a03245e427a916e81130aac81e4083a0c20aac81440399fda0aac800401f8a5e11f4425879e803b1d0c3628097003a095400f862b0ce1007e04b801d0ac20cdc3a186c505e209540ec834100721a643b68b8b0c161c2c56685ed0bca007a01cc097003a158419b87430d8a0bc412a81d9068218ac35485ef0bce17d438587690dca2e2c00fce510992160200ec7430d8a00743298705003e03341f940298b962bea00fc01d0c061d0c3808039003e2e2c2e584f2803f00e43a186c50ac20bc404b83370ca6007438287010106008c014805f0c12180c05c862d0c0e18bc00f86190c721ab438785eb0b821c8403084790a3e149c250821f095e035404a809301f6036c2ca808901ce02dc26388a3113e1cdc43480dd14fa314438f8ad8816f14e429a8ac28113022405b40db999633e46448a73024630f205bc1690d5a165406d8245016e23dc07284c70a6a309c08b8a6081b72e3c6668a7d18a2344c1a580730a6a1df442e409381aa18e42cd8327123e24944938e5b037a20fc43480db01ba024c26385d70a6a297c6118e4116e9024e6718b81190e024c53840db81aa18e4073835503b208cc34b833304ba036c61d82b5190d036e26385390a6a2b0204ac0d50d5a036c07383551c7207640368233012a2c9c5998b35163a28345958a890b7614d401085930201025634b88ed11ee23bc496823d10be02543b2812101f5025650387cb0129048659c8b11069216ec32f876081b71ab404480db024203ec5088b33022e2c12090c7390eca17545958b2315fe067c57240db923e249c72d886901b60376122869681b72c9c5878aeb141a024e039834680731d0c32984370e861b142b082f1012e194c00e87050e02020c011802900be03743048603017218b4317801f0c721ab438781eb0b56048409a85c500c2082c101833d029e036c01c8092829f0fdc3bf84190eca164c049892710be053c43487c10d3a283209ac7430ca61b1400e87050e02020c2b082f1012e07ac10185528243180c2cc85c7171503762b087430d8a0bc404b8029003a1c043048603017218b432987050106008c317801f0c72037407d41178cc601d41b48f93053606ac7c240fb998e320461a8a6d024633a206ec01d0e861b1431686530e0a1c0404180230c5e007c30c80dd199a29f467c8c510a6a11f4010824300ea045a06ec7430ac21b14178801d0e02182430180b90c5a181c32987050106008c317801f0c3218e406e8a47147e0654331917481bb091405b88f71092)))) (q (q (ReplayFast.packedGroup 6 0x354292860d037e42a21b0c8652732131208cc361072e0e6408c8e3f0a2247c4289903303520e641cb80d723e613b471f8399072e1854306916123da1d44298437b95aa16a41c343618e7e0462087c3992426486c01b9215072e475c06b921d1c46043c90c432987320e6c303921082330e641cd92110c0e0e641cd921107760462127c39b0732493401b924701ae093c927411987360e6408c924d248a0e5c2348037248e035c92783292496388c087c72f0de2277c3a385a7021d0ca61cb832d08d1093e9248a770d0e1d444ee411987320e6c3089210821f16a41d740d78232185408c860d021e093c08c860707360e640a3816d249a492401b924701ae492c9228e230d4634da127c611023109061cd8399043a45f2087c16d07360e640a3917d0232090428e816d021d090608c860d049e181c1cd8399028e05b4924924d006e491c06b924b248a388c34386f10481093e1cd8399028e05b408c860d043a49220b6c1190c1a05b210fc21f13b226ec30f8972843f087c4b4861b12e1087e310861d137105b60b6803701ae04642858511005215ec0a3873f07320e5c85541478232035c01b860d028e087c28585110aee00a65f380291851087e0a3811901ae00dc10f8173049e07ac2e085cb17cd0a9e2318c6e849f384410f40b78a2e02da10fc11907360e5c10f861123f9087e1cd81190c1a0e5c8fc803723ee035c367821f049e389c30391f51c461a1c46e89d8849f0e6c1cb8faf043e1b3c1cd81190c1a0e5c8fc803723ee035c30a860722c647d471182230d0e09064cc824f13b1087e1cd839701ae47ec24f8118828f04642b3860d028e1c8c39486110051051e08c85670b520ef42024119823205b40a341198232035c01b8be7028e0e641cb8577095612bc2c491d6828f0e641cd9211072e47640238c6f08561f1c12083b08233172c37381190c9a39141cd83970766476208cc6e70b96046405780b3095a149c2a183b3028e38fa08cc3991446046206bc32901ae0e64153839723ae135c10f90ba81af035c19482a70a22172c01b8399072e0ef41dd86150c0e18343bc811706f20dec1b08dbd0d4a0cb48f591e923da0e641cb8687137225744cb89d9139214ec2de862108fa01e44b8845103c2221400a883d07950a9e19480d70b9600dc1cc839b248e484415392491c621b9c30a86070ef200a4926917d248a0dec34386a513460aac15991b9113241421acc60d09c90ca628d824301ae1b9c2e58037072e0e6c8fb91d90c1a181c30a83bd23f21de408b91f506f60d8434386a5193e03344cb41478aee0e5c1b18009081a0ef485440d781ae146c0a383970732035c38690aa828f1cfc06bc0d7028e0a9e1cc839b0c1a48420a3c3970736183412191d881af0e641cb839b01ae4764121921081af035c28285070a8a150c2fa8037072e0e6c30386a3054e47dc8fc91fd23ea1a1c4ee89b913b21b4c31089a312e20b9c1de861513920b3c3328359132d035e1cc83970736035c1dc91e681af0eec196403781ae0ca401b83b9028d0da630a8130828f035c01b832907d610b42858553028e101416b84790956144c7138dd70c1a144453b84330c720e641cb861507760334098899d131a25544c589910efa16fc0b38535073d051e06b8329006e0fac216850b06d20024306851114ee051c2198459080607ac2698397216e42e4859843f21690da62a983690b3610221f5c04d084a0faa216c433072e0e6c8ff8329006e18348fc842d0ea21b3c53b861522c60ef410e8847133a012c098442d873610cc1cb8329006e035c2798553215a0fae02683eb0811109621684250bd613722cdc45905ad13ce2198329072e0e6c28b850b23f910e63039036828f10e41948433072e0e6c0a34439865200dc21980d7072e142c2a98c9106eb181c85740df863a262201bc4ed065210cc1cb839908d2144c819851123e200dc1ba91ef072e0e6430391e90de2037c159858086eb0ca41cb843308d2144428585130872183400e837509e510e61cb843308d200dc1cc83290a2247c4289903309da10e405a8a9d051e0a7c06f86ef1951163e30391e882db15943bd403781f210cc1cb8399065205b48f7860723d200dc2c0c61522c100de2cd8433072e0e6419484690a2247c4289903309da1c4c0d481b5006e3c9a21fc7510c321bc438389e082db0e5c219846909b60e5c219846901f200740b68439872e10cc1cc832908d2144c819851123e2466c15691f30c2a18341588a7723da1d444d244338652035c1cc839b09da10fc2c78439086607ac28b85810a161464828859f24960eec1cd83990c2a45f41598607248a1bc438980df035206d407c80371e7d167e196859b87760ca22c7c32907760ec2272c511005110fe0b8842902e610fc20283b703110ca6194839b072e47641cc92110852163c21484e50991163e2e085c90809151e0258ab086530e5c2a3858f0652356485445998c1e457a194c5470b1e035c1cb83290aa617242c9c3932151164630491da8653151c06b82d70816101400485c9065207aa1b6c36d03d5163e21483b5095607922c5c399072e13648eb4547873204661cb873f23ad037e06f87d30db9035e2a185410766035c1cd83970b1613fc283860d23f240d428291fd09da185408c9162893f1bc40a3c60723e9035e1cd83970b16) (ReplayFast.packedGroup 6 0x251c4c380d90daa40f2097c463022b185406640bb88c60e6c1cb860d23f247fc7d7816904420e5c1cd90ad088600141cb846307363ebc30691f903f61d3c33688e9017601f40a183ff07fa04544ff812e83f70ff413681150e5505a601083fd07fe06fc295839708c60e6c7d791ff0c1a47e423084430c2a1844303916323fa375411181fb0e560be4116823302d2050c1184169844600140b4896112b61b5c0744233872e0e6c8fc8faf22c6088c098894e845b0e5c1cd91f91f5e458c1118131132905a61cb839b1cae47fc2d98169215a1a34236822d233a1e9c88d41fb8736045c3bc844b06ba25544ca894f132608ec4c341bf88c20e6c1cb860d07fa123c01081eb0b52169409b91ff0c222c0a09bc0a90965008609b83bd07360e5c09b860d073e00841e591f88043109c1cd8397026e1834010874f07460e7c06b82330d0a07ec11b91ff0ea247f428282c30bd60a8c0df4237879604da119c1370c1a00841d182330cca25ec32789c884670e8c1f5840f000a299a10fd27b18cd04de010877d0e9e0fac1d1839f01ae0e5c1cd8e4b23ca476409b91df0ea21d548f1850d0a02087c1198479091e12540fd82c3046e1cbc39a82a323c212ac38091db0d0e26e44e88535273507ee4bf81fb12f50a8e388838713a908de0df89da84670e5c1cd91d90bd610da10fc4970c9e17ac0f5897d0b521c444c14137873e0e5c1f583a3081e04dc10f8685092e191c2f588df018a1e847d58ba30b31087e3018137072e0e7c1cd91d901ae4794010874f074604648ed8233043e0a8c22d860b0d06478c1f18acd0c1e083c3a9823722bd0a8e08c839f072e476c09b8233043e0e6c8ec80d723ca0e8c2f580c51f56182c30791e307c62b348af8753043608de3d59198846712541f44137806e04641cf83a3072e17d42a185450736476428190310a02478c1cb86030c1e476c8af821f056634d412d881104fa08cc4b1898112f208dc49f4021873e00841b08137072e035c8f285cb1b6e0e8c151839707364764002877106ae478c4539199060609dc1558598826f035c09b43618b96035c3068a770a0a0e5209bc6e714ed00861d18037130a00844ee84971022180c327402181ae0e8c4c282c313c60fac1cf8397073600848f291d90e5e478409b80d70746261416189e307d60e7c1cb802123ca1cd4397839b23b204644ba83fd06ca12ac4e789bd13a611fc30f8535079227f42614021823225d41cf84ed072e183401083fd06ca18544e789bd0c3e181c3088dd52402480c8b285130cc614b481b402181ae0e8c4c282c313c604644ba83970736275c02f858d128a123457683b707fe26f429180210c3e274c1e6853506c10fae1cb8037073e0e6c8ee91f70797142c1e543a78e5e257a1d1c39b072e0e9c1cf803707460fac1e591f687d70e9c1cf83a303ea07e41e58119072e0e6c0c6911a879713fc1ca43bb8ea214b21d3c39f072e00dc8ee81f5023207e40c69116873f108c1c7c42b016e0e641cd873f242102de1dd80b684c306d4087c61522f902de08c803707320e6c1d985410b4a07ac1c7842b021e134430a80b70a3249148be924d20a20acc52d821f07c6268c4d0861f12cd043e1cc839b24220984286810e871f181c1d98399073610ac2c59210837f278c32f89cc823306fc39f8118870f1c4432f89c6862b197c1cf41cb82e60b5c2024119837e04641c281ca860b087442a42c18162505a0fdc0d70cbe198c4c2877512ed072e0df81190396148442c8315074d078e02592f4839704a408c41bf81ae0e5c1cd81bf03c618340fd82c1060a40d428e8a7723fa1d440e58faf04420da44ce41cb837e078c08c839b060a0e5c81a80d70a0e012c23181ca860b06fc0f18305058218340fd80d7072e14442898a77207a0e1c3a889dd0d0e10e20e5ce27108e05440e54305806e0e5c1cd91f70a2640e2160c0d7072e0e6c8ff8513207d07ee1cb839b23f2144c81d41e3872e0e6c8ec81bf206202bc9e78118837f04640d480d7006e0e5c002839b037e078c8ec91dd23ca143428081fb08860b048af860b23be28f410e8805251e2fdc0f781f30cd619b4854863f0e2e15e41ca89be8583184c0df41fb837e0e5c1cd81e323b214042868119008e0e5420441e38c2206fe08c839b072e06fc8f191fd0a1613fc1cd839723fa0e5464890b6837f04640d480d7006e0e5c1cd84ed037e479490491ff0c1a13fc28583cb071e07ac16b858703c607de30a916a83c70e5c8f2860d241a398c732800514fe14c4159821d100a201c3ac875b05824a3c5fb811d03de1b740fd81f705c60c1437683950d1222044e0866b03c627521c7c39723ca17bc1c743cb872e479412c81c8837f035408c81bf070e0f2c29385e30b82011c26e43cb837e096401b85f50dc61a9a1c3c259006e18340e4c6070d4906fe0d48397073613b40df81c9070e47e43a885310dfd0e8e2f285c107450e7e331899c870f06fc0e480d714ee046428584ff01aa0e5c1de861507260e1c0258131019a26743a890b2870f0e5c206840907de02140988dd7019a263c4a0899d12aa1d440398fb2839705341f784068393035c0df8a7701aa06a401b839709da14948ee91df0ea214c44ee915f0d0e476c0e481cb14ea0e5c8ee8005000607e4328898505f20c0c41b888b233106fe1cb81190c1a)) (q (ReplayFast.packedGroup 6 0x20490886070116021c1cc8015073600840408fc9242201c404683d70c1a185430883b3077e492471a917d249a088c011819d097e319c14f834120a202b407b4023802a0e641cd80812422021c046807107ae0efc045860d004211d42e785e50c2a45f47e4924904460dbc22183b3097618449268e35248a200440287ff17ee4eb46309247249e008c3918a6b24950236040801507320e6c908860d00e2020400a839907364914046843d248e02ec8be80211f92492411186870262265a05dc399002a0e6c04080b78c2a4842046c071087a0e6400a839b01023cfc922808b00423f2490893b71c2a185412c917d04c2086c4b2408b810e00541cc839b010248442478230810f00541cc839b010248440388435016e01c2040c73f00e101e61cc83970c2a475a03ad1f300e70a5c8554071802a0e641cb839b23ce01c405990aa80e30e5c00a8399276a42aa02ec60d23d9008600a8399072e0084247805d00e2475c039803702320edc2898441006a0bba039c05d1ca200841cc8397002a01c48eb846b00ba123c2d287f880e30084247838f00ba01c42378073096a02a402e40738b4a20e2038c021091e0e3c02e807100e611ac1e982c702d101ce010848f071e017403883ab002a11c42e1813680e3084c02ec399002a0e6c02e9211072e11a4010846b0291017600a839907360084908839708d20f4c21d83c28043005400b80210f2a0d02010c397002a005c234839907364844303861100ba0efc1d5802080bb00541cc839b248a0e5c2349211071e125c306824e8043005400b839b07324844308924d072e11a43039245077e18541e083d722fa3cfc1558beb183219fc40386ef24964afc632401781524a4a00ac02101760234045865b064600540408401010e126426782d6802b10ac1cb801501d200540458021017602341c98e3d0cb615b41918121016a0e6c00b89c512b226dc2dc8167069601c429789430932017c16b897b194e152c11a894b139603643c082e309ee22ac376832b00ba254a00bc0150116008405d808d072638f432d856d0646048405a8b71002e10ac1cb807500f2126416b84cd077e13248f291e123ba1d1c1d340158116008405d808d072638f432d856d0646048405a8081002e10ac1cb839b131e264c4aa898b0b7214bc23e811700e6250424c82d7194e152c4a3899901b20b8c27b88ab115250141b580ff0792005430d878f132d045e1cb8fab1f6e18343088fb30ee63ed4050c7511339022e04080bb0042023400b839308560e5c04580a10a720c7408b407580f201d449d4117872e255c4c489a700f203a67d58615025d02860458081017600840468017072610ac1cb80a1063a14e405780d51c3603a44cf835b1c7503a61cd89b51312269c4d586650dae16d42f0884109f902860458021017602341c98e1b002e10ac1cc839707361e2c0ae815b26c2178c19e837706b614e44cf89b5135a26ac36b855d136610c43a5408b810202ec02580870096020405d8499011601b404080bb0042023400b83930856028406a815902ae03a4295831d07320e5c1cd85391312269c4d585b509ee22a442784570cba19943bb89b481430e641cb815f063a14e44c489b5134e26ac1a686650b6a115c429893726aa178436786d1133e26c41ad82eb0595020605d808d072610ac1cb90a901760084118808d004202ec1cb860d014215b42008615022e005c1c9842b05ae14ac0b0806d0c0e0efc9bd854f0aa20c8c25a80af010a09343ce808100ba08a429c831d067a25444d489a7135626c44a489af12ae165423f878102c9058630a860d0261028630a80a0822f02340e8849502c2183408b416181760582074c2d701d1074601080bb077e05861cb842b0b260232040c081057d045e30a83dd05ae02860a68130811b10ac05d83970736476430a860d22c647e411983c1099247dc046820f014205343038dd512223ca404c83dd080e171c1ca40a187360e5c21591d90c1a0da4046c22d072e0e6c21591d90c1a47e405d80210c2a3954046814d019a3ebc4c8898f132626542248160811b0e5c215839b017613248fb8233092a476430691f90c2a045c0468607013203340504117872e10ac1cd80bb099247dc119849523b218348fc861522c64af47d78223131e250403989550b8e0f6c050cdd50d461a1c4cb408d872e10ac1cd80bb099247dc0238233092a0f048ec860d23f218548b1805f043a25dc0fc911b011a184408b408d811a377c1cb839b1f5e028411b81d123e9045e4c7860d0116096c08b8315132d08de00182df036a1eca119c397073610ac8ec80bb00420efa118c495077d08b6023842b072e0e6c8ec80bb00420efc090840d072e10ac1cd8573215907ee161874b067206420fbcfdd0e5e3f6a0dfd099060643220b4c4d9026d02ee1cb80bb08560e6c8ec80a901760e5c215839b23b20ff401084b8817702ec23083fd091e008407483fd017600842678136825f183406640e983d6169425840bb8c2a02ec387846308c20e6c1cb860d085647e47d79163044618448fe875102621dcc4ce40bb8856118c1cb860d07fe0ff42218021037e02ec32d8249025e05a47db91a9207e07dc1cb8005055242e407492e101662eda0b4c2490cb6118c23083970c1a0a5c258815d0c2a152c2a68611056204c44c989551332) (q (ReplayFast.packedGroup 6 0x421a0aec4891fe9056e0018ad682b300443cc8ff482931d4c18f888a828f1b3c14582d10ea60d4416782e705d24e5c0c541378a26046630a8a490d7a0d6c70082c8821f1bd40c840ff800618f2078c00325a1037e15582a920a9035e0019336816f07e43f340a187822142040c0f301e101d68508073860643b201bc2fb030e085c8e4402380060a1c44d82a48043000c5294015808207ca002c00309821aea001c3970732008c01b808100e601d401b83970732020401191d70c2a458400a919b00e6196c2aa861123e218348f68003004200143a8867d0cd20be447588a7263e4a8a039c399072e008c04091d70c2247c430a91610c1a47b401b802109da035c28991f3077640ca00ac021000a0e5c0118081073200542fd91d70556028200ac397004602041cc8037060601ca001c39700460e6404091d70c0e47a430691ed000607d400a86850d0e195c8f54003872e0e64040802323ae028401b8399072e008c04091d7000a00840f7881924f602dc8f580df2066000c30a860722c247a40cc819d0fae06a414f82ab2232063407b919b031e0a0c1298206816f0e641cb8023010202dc07f911881bf0e641cb80230102475c01080de81ff0e641cb80230102475c01080030c2a45843eb858e816f001401081ef102e236405b864507320e5c011808123ae183430391ed0d0e47a206fcc670b0102de002802103de207495f8081006e008c1cc8397016e037c039c07323e5037e13a808100460e641cb872f23de0a3406cccd9233502de1cc8397004602048eb80b723e61604002802103de206493d8399072e008c04091d7006e067414f87530c22466c3d591f0816f0e641cb8023010200dc039c16d00e5028630891f0811f08240d04081810200de0118399072e0e6c9088469014200dc89a860d249203bc06f403780460e641cd839708d2484400a884d00460e641cd9245006e0e5c2349211002a3cfc05b81f503f2491c6cf83d10f3a195a01bc02307320e6c1cb84692422005401b884d0c0e3cfc922808f226a02dc0fa804300cd02de01080050abe07ba047c02307320e6c908808f0c1a0e5c0778468811f008c1cc839b2422183406f9248806f008c1cc839b072e11a490880151f9202dc3588f3f006e491c0478c412489023e0118399073648440108261028e44d407f818c806f0e64011839b072e11a490880b70d623cfc7e48021002a18e401b8607248a09844b2896b12de24f4047841d10f221fc99f88f706d200844b283990cba077c4b88ddb0cee25b42db844e816f008c1cc839b072e11a49088021002a06a406c884d0c0e0f0479f9245016e1a1431388d7263e357408740b780460e641cd8119248e02dc09b414794ca4c344824137802a008c1cc839b24220e5c2348607109a06a47e4802122fa089c2398159131902de0118399073602da08cc02307320e6c908801503523f2432b80ff83ea11cc08740df80460e641cd801524220e5c2348607248a213479f80d9078200849238911021d036600a8023072e0ec423440a18652008e050802307360e5c8ec80d9002a31bc24883b081b3008c1cb839b0142476400a80d9023215cc2b481eb01be15241d840df8142008c1cd83972616476206cc02301420e6c85e40a1802a389c1c280a081773c347a081ad1dfd028630a802301760364230860d026218441cb839b23fe47e401091fd0ee6028206cc39b072e008c00a8409009a42b205dc385002a23841cd8397215a008e00a80ff1c4e008c0a380ba804703fc30680d906d204dc715801501fe324401180df11161d4c19a874081b3005407f8c910046052406f8021029203fc1cd860d002a324409b899b02b6116423083bd132626342cb877f0cb638f420182d712aa184422f852b0a9615340b385b90ee6262c4cc894701b2267206fc021072e14e406f415b82b600540108149133603fc64880230c1a0054010898d072e057c4cb815d12ee1904858415f802a00844c683970c7642c20aec2550391056e07f860d002a00dc303816f077d05260b080fe826f00540a4813682b318fc4cb4149802a046407f8c911b46008c1cb845905ae13fc1918539002a368c08c80ff0c1a116416b8c911c4e13fc1918021063a0da44c44137808e1022090c45b068d046600a814481b31b4406c848309f103fe1cb8081002a3244854408789360622010c0ff0041017622e83528043021c1cd839924220174010801504423eec2a3811786ce4a4a08ac04b0825021e30a808680e3088410e8f8c804701c40114087802a0174010865d07360ec41e980871c4e008c182408780ba005495d808681ff020402e408b83121a92043c241004101e630991e280bb017403c808b00420e5c1108faa80f3017400a83970736012c713840b23b215e4854405d872e0e640108079043a4582010c399072e0084043805d23ad03de057931a81d34b4c96d84a6810f0e5c010808723be0054713808b810e0e5c08a4087802a0e5c30683a51f56086c2cc40218042021c0748015076a136404540e980420e6c040922281773734046c0091bf5022e00a83a50736183c8b7821b1f75021e00a83b500420e641cd84d92421020626c8015076901c626583d30759008e0b981cb08c20db2010c73f07320e6c010860d2491008600a8e27073618347ec861517dd005600a83990736) (ReplayFast.packedGroup 6 0x4a4c7b840038006079a1a5c003156d006e001801a868f000c229417f800605fa1a0c003071108ae001822a867f000c97b433d80060fca19cc0030fbd0cd600188cc81cf000c073432b80063002194c0030d550c8e00192908643000c38e431d8006326218ac0030dd10c1e0018bf8860b000c48e42ef800628ea03bc00300ed0866001821885d7000c24442e980061ef2171c0030fe90b860018e6a85bf000c46d42dd80061f3216bc0030d010b4e0018de6854b000c15242cf80060b4a088c00302210b2e0018c128593000c3c942c780061e5a161c00319390afe00192888547000c300429d80064cd2146c00326410a1e00192c08507000c9714035964200d2136c509149109860018bc684b7000c0d6873c84b31d5c93e92fe80ff029c94c8a9f149201fc2a187e084af4a6403fc03300fd095635a8ba10ce509261248caa84a7000c99a927b04ba06ac0c28a7f1055028619683e5014101fe54f8a490b9a01fa127c0b5049d093600186012562010412692a8849f135c62484b706f616120bcc003259605e211bd2bf01e10706001933524f608da0c2c00303824bb40d5800d02de2fb40c2424d800607e438a88da849312ec3394241860e2f1211fc00303821e8498f823704773bbc771821d05e908de00181ab094e4cdc10e90a2846b41ac15580410e7617ec10e860d20f108ce0019335038249ec97688ad116a400413d851310ea43d2118c5550fb108b69498f4c8453000c99a927b045242641558c5b25ca43a2114c00303821e84976933524f61d4c05a830704ea22d45e24227816a02bc158421383ea4c4a0f9c2ab05663fba0efc2172139004e001933511c61d4410e863d002619a20edd2931ecd074e1e081031aed058600190c502c242620e8c2ab02c907261e08034833732348484187a5263d8a0bcd09f0df643920b6c00300364a4c7b24147855604ce0d681728247046c83b41199a7605e46a5410f855605ca080c4e90039033e0678190800f001c85d40fd85364ce41969365019d03e600181c1193a214497687f7097610bc09940078c2a001a017c29b26720cb401780ce800f42ec308800681c34bd405184e9076a015c45d409580061e62015c0030381001e04a9087028e435401580e1000e426c85d8cdf097603e47fa88451112223c13a927b0ac6063a07cc02b012a42ec029c84d00a64bd2003d0d5028e03e47fa84f501c200ac843828b014e346c0c78007219a06a438990d281f30384015810f2531038601590d5012a051c83880e1213603e47fa80fd219a0cdc869856b217503f60a383e5195612ec444827b065a434a07cc02b012a03540b689f100de42ea070d07121aa421c0b690cd035a03847fa80e5856605ca070d0bb00560254056816d00df0f5c0e5402ba1aa421c774802b00de426c15590bb0c0e4334069c1b502e501be03790d31dd2421c0a3816d219a06d406987191fe9034e056816d0516063c0c8825103c20b9c137406f812a421c774806f21360aac357816d219a27a440392bf1a7609d40c7825103c20bcc067c4e901a60ed2037c0a1012900ae0018ee920e2003484381ab028e435404a80e521360aac25388091002201c3db87d1260a4c843fb92bf1a764b4c13a827b21a613a419683c10056009c85d80f907aa033c86689f10f92189c27a80e1047e123425485b300de03f2072c0031dd241c400680a71726002a071c29f02e502860538123153a0a3c27480cf01a20ed442d805701c5025608080952156421c07280a12176435484d82ab028e181c866818721a607441fd8ff509da04620c3c14705f6002c86a82ab028e0a6c99c8bbb0dea06a47fa8a7f09ea20244039305122e1f3a050d0bb000642ac838801121aa421c072909b0556051c04a82fb0c0e43340d6878504ea002c01d86811fea040c06784bb030e0284019c03303921a420c3c2fb0336223452440e5812a421c0c380e5028e42ac86a90d31a3643340e88ff505f6002c087c28b021d074627a82b307f503960c390d321aa05b485d8147215641c400890cd210e06b40cc83c1012a0bec005803b01ca3fd40e5c0330d22066c0e4c25705ce076a0cdc00b14922a7c28c807e833333bc46a8d60831306a40b94187828e42ac17d8187000e41c20c3d0ab210e05b486681ad02e6000c0a382fb053e1064137417380060b7204ac101012905be00189388203184485d4095a1563ba484390d5012a426c08090d302c605ba080d0871dd2000c35682ab1b6236d466892c1266a0c8493d84a7033a0cfc0804095a156051c04a90d3098214fc0b7d0cd02db181c85d4095812a41c40a382fb000d025600181ab012a426c0a382fb02d3000c0d59335193a49ec966819b17da1272065ca490d7a0d6c16482910dea074a04ad2f7094d013e00180948063040c97a8a4900620a7402780ca82cf171c35e4147828e42ea0b2c0031219058615586be82bb000c6684159853e2a720a3c14721561cfc86541478c2a000c0ac8607219a432c84381470c1a184486890d510ea434c0a4909b02c63ba409b815c82930a2c0a4415f8006316a0a3d0cb210e05640a3909b2196144c7fa815b02b1051e28890d50a2602d40a341598c0e433486590710022057c84d86150c22421c0ac90d5035a0aac43a82e121a5056600190870a2605620afd0cb20e2181c866861508aa))))) (q (q (q (ReplayFast.packedGroup 6 0x43c20fed0a30c1a42620cbd0790c1a41ba0bcc16102b3438c30690be827305e40cb81fd02b2001c00a909905861ffc32e8161210a184c863811b2182089c854843d02720ed486284bb04f624ba113c007023643040208013217a0b0c3ff839f218a09ec64641fd82f2096c0cb41a3835a2acc0ed419782b2058485f4179a0de05660ac86150c22001c00a801302c205e4840909321164224020811b149e423497687a11066068c17c8247212209ec37882d5000a065c1a541a3a59207c484881f5069a2dac21e908282f30564308825b000e197400a801302c2427c87381fd0082087415581790bf60be412341598c2a1844834907d07920056053801502b2068c84282138c1e430a0d1c01502b2068c3099084834705648638007002605640b0865d0c2e42f408d90c103463fcc1cd8a2b215212ec1c341a3857e4a3c2d682f913da076a0acc0150c2a41a40038caf00264224308909304ba01040ac87dd05f60b2c5158197a10633ac7704159802a18543089093000e046c846816120d2183452792ed002642240ac908b053a200c84981a321220ca40cb83c10d0a367c84187bf098220d420b41a38426420c21e813882b3058400a8615211641a400380132112184484981a903723b840ac8fed145619e425d8cdf2105056683486790346420a00ac0a70029048e1598c6702b2201a00ac01502c2048c19282d8843f4a4c7b941cba5263da2091d06f002b029c00a81230c1a0a7493d875702db006c1b7412384ba0584448812282b34c0c62a412382c2184400a801321ae048c85790e7032606147768cdf07ae12ec51581cb1ff1048e17d82d8802b097450f801481b7087c14e4015800e183483c861120fa058483a801305860afc3ff928f0246087417580151fd60be444c8271048e09a2009c0130c22184c842816d0026182c11381590942036a0b6c0130c22184c1138159210a18441db4159802618448374013800e05b40098159015208a20acc4a10c2a183484a908f14024a4c0ac4229a1920f64861835f03b505661af8f608027089c00981590452431c0a3909884531cfc0b6822700260564003822f045202a416b422fa16e08cc8524229a12e14e414141598e7e089c0098161016a06b40c9829d030a49ec114841b216e29fc0ac8ff1216a0ca41e082568453106c7724013800e05b483f801320d641bc30a860d20d241e46388041043a0c0c465882104623faa009d06f02da41fc3068c7120f21854834907d000e089c0b08041043a0c5483b801320da093c83d8341058a0c8a009c0410f360bac00992b11fd6103c6ab87d8844f05841ae816d02c241d4117860b0c1e1834873908b04520a7c1138021178908be0b0822f0c2242fa117c02b263e1e8446290e721c612840c9861705d60e644f7824081b706b40c9801b02e6035c10e836f01b629ba0e8c6130c2242120b6c00703a219e4124800703a20af40b0867906ba05b430a825282db02a414e927b0036061c45682490036010411687d90a2615542b284b51b82110c1df8549045e0f440b643d98c1e1e8a16bc041002206b400d818705ae08b43ec85130aaa12d46e084bb08862b144284399a13e184430a860d21ce422c87182ab05d600844f78bc482b30a7493d80b502b24b921aec73f215d0b66015857517890af60e88161000e0af430986110c16421485f90c300820d7412442bd816a07440b0800705b20f64842860f057a430c3c38249016a1e6c01592b10f42076c1cc880c87b342fc1dbc0b5064b006c0ed42d9800e18543068325211e02d415f928f262e2fdc9498f61089a088440689ed0cda155416c432583a2058405a83250e7e05b48574325816a0afc14e928f24f61154120421385864b343a1801d09760c9420b86c7081e09d41098b6a83a30edc837906b0c221854306907d20d2074483c43b7876e0f36834861520dd0ede05a802b0aea4a4c7af426984d241ea129c73f2105092639f90a882c3181c3048007076e0f340b0906f210a181c30290c70c06181c86485d9217a430c0208751043a20840df824904a63b9a0b0c6070c1242143028607218e001c3018607079a41bc1db90c30082087408d90c107b2426415585fb05f2091c0b043d98c0e430412989f91dcd0f3639f83b687970aac01043c983a241aa1dbc007076e0f0e30390a8876f19e41db43bb8aea00aa1dbc60720dd0bc6384889505e209ba1d6c30302fd0eae21e8390874f0c0c020817e874b0ab414340e1855a057a02bc32d09d2028c00580e1076a12541f68057035d0dc61b88298874713d445e439f848e0be41a6439b89ea28ac2ac84bb003a43120bfc02b04c21e840bf81f086bf00ac3d0829d11c608844f68a51089a0d7a169c2d30055027e04f83d8873330ac4f6439786060c8a150c2a105390b6e17d855b211e294416d800a87270a7c0ae41e78db2079a1c7c00d04c10e2e1c586c4871313a41c3c43d076907f683a90e121c601040fc80fe804f003414e82a30f6a200c1768027004a189c31484110f8a07f21bdc91500150dde11180d686df4a4c7b7436da62e0b221b5c1f906d335040154367a5263dd21b2c7a1005505be154816e86c3010435a8261074219ca1aec0110eae0d6e146880886af06b406b423b84763bca1a9c21d06450d3600e84bb057e105c947840f16da07c20f3d0e50036) (ReplayFast.packedGroup 6 0x185484a42dd81c2185402d909285b70cfc32142d987e2031e02d80128103144c14b80af0fb215bc04084b50c0e031a146c3030505041614680f39012207c5a640c781e60414063814285af03dc811423191fe0dda0a1c18f1962064207bd1a30462088c40687bb10de050c93d92a301ed06e605a83ba81f306e41e280f885ab09ec1a542cb92420a8a028c05103190b26418881f060622e2139c34304e502ee0bb80ba8213179408442c588520cea12dc00104b5022e6fe808a83f716a40fd402f805e2eea15ec4290cb101960528064856b028c54f42b3814e2a72152c17703bd0a660538a9a84e716c429440e7807a039a138c5e709a909a604c85f0804b06d41e28d01004a357212dc1ad0005096605391a284af029400a4253801a0f7a127c049027628e2125c2f918b905ee000817b0381077e03e8015014a077a07dc21b01f5092615586fd121509061ad890a847f225c11ccca518060aea10fc03d07bd07be5b588af081e1a143e141df80fa06769da801482df0acc010414d8d0a35a2091c33f033903ce3ec85130206045c2b780f2822f144c35e4111a63229fa086c50f255903ee10f80d68177064c0d580ba816f007490c407d823201f409180b701f6450483981b3012e295422191452286087416e40fb80fa048c3039126816f01f40918f7f016e41cc2be8cdb0482403205bc07d02464434160907280fb048c03e80fb022206cc470857d012e110c231840f047e10ac52a810d016e47e48fb833323e902de008921f244648840d680b6821b15f4470889d085606cc11f8463021a045c81a816f1e510436086805c822f013c821411180fa044403e8123029a045c856414d81f6097403e8123217a01b40ef81ca81f701f409180fb0afa06cc470823f0632118c8d640fb80fa03ec2bb8485029a426207dc123213a1e5403ec1190246092403e8f6911c210ac7d78cdb009e3d6203ec123008e092c0d988e114aa15f4221842b01f647dc0fc821b007a07bc40c931d00fa050c4ff8c7a81f7048c1258a550492004407d8011042e06cc221857d008e00f411c40fb81f64882125c249049642f412e81df279d092e0a290ac849327949e7423f81660c5a106c1ab001a000c13041238246238421581b3041a025c18c8463113a2e348ef919920620aa40b2420d82462384215857d03660b041068b8d047e3eac8cc90310483086c01e82a90e4e17ea11fc4610495083666d8123824641bc0918047044e2e2483641f3841a38da091c30b024601740f98193215208bc303813909f607020f9c22b024708fc0088f6502523fc4854822f279e184411180a7216e425c0f984f525c20be4091423f85a62e347b2423b89da053a11cc21b060e2edc11c417d855202540ae817d02e508e601e821b0b460b2208bc05d0bea045a113c227077104361f3810d1aed0176023805d081210342b8839480bb011c233805d072a1f1a012c6270946009211ac0a7077505ee0bd80fe8213141c084808084671554441422b85f64a4a113c42b07a6137c1d7413988c617949e783dd0271087e0bd80e283cf07e407141c1843a035a0d2c6032479068e0fc89190585065e023932682f30a7c13741459c6e10ac637820d0289052e0238e37261631bc0a5835482db085c9e741399b3221b205bc687016d023610e822a805300a45a98dcd077a0232014c51b0c1a00a40048138805337ec014850b09fe154a09cc0a9073904660548a22822302a455d402986c637ec2bb81a50a1600a207dc1f905d100a601485a70e520d6439140e386ca2e8a056c02702c2065c1248159035a0a7493d8a7f015a0c94119882a815b06b4124829d24f629fc306816d04661202013c0ad000e197400a801302c2009c0e886cf01c643242ec861706e204447f982f90b5a06fa071c007015a009c0e88161118a0f3465792b10cba00540098615212a31dc14c8111140a0b0c96682f90c2a4aa416d8303081e089c840884d04e23b8413a82b4804f02b4003801502c204e401386cf0c22091c86481ad01c60bec33990a909760ecc1da83c1054a10f486040e3853a49ec0d140278326197430b80e321f2091c2ad81ad053a0b0c40192cd02320bec33990b709760ecc66f83c11de203ec013411994a2087a071c179035a0a7493d80f1257e0afc947865d0326185c07180a70232070411d8cdf097619cc36190a681c719740c98617035a0a7493d8ab314fe0b0c96682bf268a19741b3855b0222189417c872d01c608fc33984bb19be14cc26088b51572079a071c1ad01c609ca0bcd0e90ab643a4020821d0cfa08e41818f6b11224a4a09cc007002600540b08c7920de090483f875120ea010410e82350cfa0be412e8a1f182e20a414f834120f502b60b0801321ae41cc85e81790c2206b486e802b263e29fc7fb824f015a04e2127c01320e6058486b8179035a00ac98f8ab30395092612486110c16430a124d0f10c1a431a0e8c1d1218e18548494247a17e18448734241a0de184483e4233853a49ec4568b6f0c1a2d8a117d0a90c1a42ca114d0db0c1a42f2113d0a90c2a420a0bcd0890c2a42f208cc2fb2152425c30888ad0082087412c8119064d04e6004909d115a0dea00ac139002a051e1ec908f0c2a430a00ac13902f200540cb81ad03fa051c861860b021e431a0a3c13902f2065c3068611028e)) (q (ReplayFast.packedGroup 6 0x104a116c02b0606363a114d12514964f3a0fec4e9261507ae997927d1431072e5c690fa830f0be4032414184aa3bca04fc12b07e2066a029c02900a6032c8dc861522aa027c50e82fb23360f5c1d98611097618348e191bf043a12f208ecf9d01e7086c06b88fb01c5027e04f80cb80a6032c0c3811d0282072c04880410c1a0f5c1d8840f00522b8407981d198b23e7a0e5c029012242720c3c0cb00a600a408e8141030e0bec4f2418780820afc14e928f24f62d341314141823a4ed406580530f5a061a08ec053022e029402993b5022f009c0fe40cb80a600a406586150122455a065c0530196045c17d8230822f014c9da86152101027e9da800680a7014c041c12b000d01be10e808280a7027c029809f012201ba041c2ab022d01be037860d005218440a081930106047462c86af03ea1ff413e821d1fb10476014822905623fda037c11d0282027c0e58607032601bc0cd41cb8282066c62c80290c0e077c0e581b1855200ac98f81b08397403482c801b1eb106c6627815f1fb9066e0148165804e08a20a0c0cb023b024404f406f815601ba048c3d70766213425d840f0546138c95884ed01220efa084c027028d032e06580a5276a032e01486152111027e1178217276a066c117809f0c0e085c9498f6b0796091a04fc22f03a208bc0cd81cb067e1eb410b811d012a08b494981090016064c308810301963dcc04f84ed0a320aac0f581410bf104763d68217252634f4078811d101e00ac419931f001601040c98343255a0d3430880cb1ee613b4155828305421b7c69d84a702ca1be40d88272869b056c1164343881e10541d08f6d0412393c99c865904ea282c7b8433f833608bc10b8339a76a02b20e5c22f0396066a192c21b072d072e0148217276a072c1e5861121b908be095822e82630aa409842b185520874098422f8336184485b82ab045e056c0ae8ff104ea0ac40c8422f804e08ba0cdc3250336074610b93b483370c9430a819b03a10c5e13f908c833700a4844860721160c5c078880f03350c5e8448c77161a0c5c84a419b802a29348468e4f04ea0a6c0cd43258c2a0c860959082863b0c0c1b4431781e24c0c1438d9506410c56154833e860f0be417740f395be4ac407942d990662322158c6f525e90a4e0ad8f5881070e34041901c84c718348d142318c2a45420b7c2ad02ba129416741378606400a098c6af03ea1ff208bc5f70352352c4028807251e4afc97f88b704c5037e02080068053005c01440718ea20a4a02ac02b263e1e845a6402981524f3c098802900aa045c01480551f3a01c47ab86151f1a037c1468fd281bf144c02a816e80e3183402a80291f9a18541758f8c8053181c30880df026e01c4014805524ba00f410d83970292470a06fc055026e037c3d7816f852e001a06fc0710052037c05a828b151d037e30680d5026e01c402a86112386496406f8164826f1834014814900aa01c401483cb237e070447d80e6826305240144071826e183403840819212121a038c029029201c402a861523024554018918680e301540148081026218548c08071007a15841914081810200a2098c0550c2a406c11886cf00aa46048bf82b122aa460c15686f102de0a5c09880711c46303216bca5704c108c6386816f80aa001a014c73f005104de02a86110c2a4612014c137005202d49e74137805202d49da8012822f18447e840f78552057a014c60d00510386155831c805302a49e78028806300ac3d08b508053185402a80292276442c7be90ff05b60c5c80540298c2a01540149155237e3e7411180d7035a181c8dd40298c2a0154014803105a60c5c7ab4031802200348198f270c2200c2014c615005201540708f8d1fa6232c7e640e180aa00a430a82d301c200448f688cb23e5031e0078efc805300a406340e1a1fe00448b040dd881e32ea02ac05502920b6202ac61100a9036e890800f1e05015639f805511e6036c07b81370c2a183402d80dd1ea23e9c7d282eb1f0d037600080dd169e0b5c817844d0462205481640dd82de420202ac0db01ee04dc30a860d00b601547a68f611ee60bac7b740558152016c3068055007203740108b4e81bb181c06e90f102ca424a06ec0212122423c8458339281e294206dc0db11e6016c08b40db81c203dc040805b01b6037484b40818c2a020206ec0db00b618547f880dd0042420a06dc05b01ee0384479800f14ae020418a8ed905d20c1c0078a57098e036a18ac343062a295c00783248687295c0078ee0864b1fa401040f781c20fc402d801481c3184407080f7026e0c9219fc27703ea1aba07bc73f01ee23cc0708cdb022f3d940078ec681ef0384192873f026e1854070811719b60cfc1a1860d01ed0d0e85c81cd216d0cfe47980e1022e336c0078ee3001e3bcc0e68ef086670aac193c173166e057208bc8f301c2336c770800f210500c60578513022e292443a88b300610c9607083f1062f336c00942dd85ba00440078ef685bb441c0068f1481c30b740708f511eba3d6c30a828d1e9d038616c82dd0c2a038402d815b1ec503867cb8f9501c23e1a16ec2d90f5a0b7218ac3cb207a003c76f42dd85ba18545a742dd85ba185418a805b02df05bc852431580b64202183d1a7001e3c8a174cf07001e454202ac0a900aa002a16ec2dd0552008216ec2dd00b6) (q (ReplayFast.packedGroup 6 0x74602081cd03a1088e05290291eb2414482f83030092010419582bf0aaa4a3c0f881f502760aec0c881270662307210fd1ab02b641020e6c3030629069e827815b236d015e05181a700ae336c0e6405780ae218c7e341cb81be07c202bc19300ae072c303819d03f60a4c62c821b82b63fda0fdcf9f18b242720f2d1cd02b6418a0e5c0570326181c0ce81cb0307060c62c81cd81be03da0c1c1cd0306056c7ab41cd83063e720e5c193033a06e60dc8c59214e056c80141b99f52056c7ae40578146015c0d3c863276a3da202bc86300ad03de12a800680af4bd401d805704aa08c202bccdb1ee9012e00c805700964bd41f881a7045244cc07b900880af069c00c81b92266072c02b8795039a403407b910c839b015c0c1822901ee402a0e5d1330c0a449c8928871081e156c00c9131255221cc98183a310c640220dcc1a7226644940dd80a7030606e20ddd293003106e600c910d228e0c0c177832b201a227463c41a7870a02b20cec0a7051606740c894031099031e99c8bbb018e094449a419d814e0a2c0c7814305ce0bcc1bc838104d6065418d4179814e0a2c72481a902f205ca0b8c17306560a7c0f2406d80da03cc00c414d89d20cb45dd8871053618d40fd86cc824b00a41a140ab8156049200ac015034d05162f2833e81b7010c51c40cf83aa107a065c3490289027e0bb809e818f0a6c0674037805200da059c0a3117502460dd80b281170fc4065407b82ee02ca034c0690165000e0008002803300640958f5e807f178c1384031833a4aba00cc019037209f200cc019016643f401890ff070a072a018c01907e2042200cc019007e00c403d912d00fa44940a6827f225501ee00c803f053205c2018c07b225a44cc14c8031221101ee14c91092266073417b4019846a183401f807d058a014c00c807b0446087c063844d029a0304045407b80fa00f4889913b01b63c0c10d82ed048220248a68d5d0c0a452200cc07d058a014c01e8871065a040420783d50122088c11e844d15be0b6c437931d24f601ec559801904fe3c0211ec32d07aa014c11e42db90e2103c01e836d15bd0246781809122910b1603e82a1836e0c4c00a423d84460cb41e08efd226e24441c49138846b00fc306823505320a8411e82d30002031c5d9821b0645031e88c8053018d08f689f823d22290a8643882a1085644ec018910a854310ac89f423587e202b609580ac82e3442430583cb2261038e00783f4807f077c01f409180564c7c1fb408ba23e003c780403f811602440b8803f0d6a103c1f880e303ea230c0564171a2460bec1f883388123022c0b8823501223c14015931f07ee181c8a54235811605c411a803f0bfe1ad4015844d081e4c7c4268f0307ee31048a442358c1a05c60459133007e0952045c2a10372022c0b8913d22320bec26093b5064905c60cb812b20d5022e1508145046a442a043c60d02e20b14303808b010e0e0c3a442a1866e0a84123914f05b6013483f42dba5ea0b6c80a43378c1a091c899426d8fda1fc4136432598f203d217bc60b22610a8689f8247807a0c920dcc029094202cc19b912d21fa02a41a6913300fa44940dc913106aa4424150824705b60bda1aac02906a906e601481b886ab03b4837434d815200a41a6433781660cda191c73b06450cde305833682470aa4091434d843600f41cb802b0aea442219bc02921fa44c40dcc3cb0372442217bd00d0052402216fc6132479027604e8b3c84af0b4c4798fc8848704ac85e40b38166065c0c98109825604220f6c5c70afd079617c826a810f4bcc04381ec82eb0aec20a855502e906f602381bd0816103423283948167079430a9109016644cc7bd80310c1e44b211ec38502da448a0f2c12b0c2a426430a81e503e704ac7b341ef9c0a2e841fc41e58c2a02cc01e812b037e05fa059c615016604ac84c414d889a088401e81ef03ea05ac5748819081e238c0a68afc833b340c19140b38166095c0ce80b38c2a02cc9e780a51ecd02ce30a93cf016602a489382fb03e6445a059d3cf0c2a064c16f860904860c2400482f7016615dc0f2840d088623140a3823d21810c2617d830885bf4f3c30a861303e60b7c004860f05ee15dc2ed874d08190bde46791d885bf0bec8f091e30b220bec19b82f681cf039c86141f3801231bc21581f3081504960a88124857b0c0c96441bba52602a4034c61500d1052e0fc864880d301a4605929280d301a4522929280d3052c949825700d1052e9498613145e0bec0a591e316c606ec51584f502df12ec0b741bb805620cc59881bb165d0a1e0fc82de84074c0c17c8202816f12ec26080b6840709d411c41ed857a1b8497940698c2a4a4c05380692526316486f909d0c26245418183a5244d01a630a860f00d1060e020825480d3060c034929305f6029406f8286830701a494980a5034d01a694980a7069a4a4c17d814b014a14e484b860f05f6060c0f284c90862119c2c180690b42080c32986090925060e85881f900561e840f881ed0002083c0c1434d945e4a4a1a1c09f249d0a1e003802704aa42ca0d3c02721e5060e1618287259a0a7c0d3818280e313d403840af815e091a069c2a901a50cfe381838a8563029483642a187e215ec009427d825641ca139c8c319da0aea038c30300e1091e28a84b88463336c003422f808e) (ReplayFast.packedGroup 6 0x45e1998fb481ff0394079802b05b23dca072c0a50afa01340d98d5b08ee174463d40db8796478a05fc00f16323cda047c605013e00ac07982d91fa101be2aa800f05763cdc188837d15c500e60798fce801b00e40ef800c80730c2c03780bf00720ae404780db0c1618348d78f17236a06d40729099113a4092047c053011d036e03780bf00720ae462c829d24f6060c84f40bf80de00e430382b9011f316484c406f811e0ae40378053007218340a6408f8c0e01be01c82b923561eb47cd403980de31640478863007101be1858333011e0c9c154806f01e63d6a037c08f017e336c3068007008203cc03740bf817e036a02cc43d0412070c9be865700b20782036c06d01dd036e04780c9805603cc16c8fc4811f0c2c3058611011d027e01587a1053a49ec02087ad169a3f02047c09f011d02fe4318c590143056c7f9409f8256010414e802b24f61e845a690c2811f0ae4079821f10c63ee201cc19300720c9a025c04b09d200bc568406b819200b4035407f81e63d8a036c43d011d012e1968631177500560798f66801b1cfc00a8c930019005600a822f00190056025806d001a005404f838901b60284078843d10c64afc05f807f0606099c96482a920bd01fe84e824f00fd028605080db8256037c05f83ad1f3e006c8e340bf824a48a2056c04106a501fe8e5808d1e350056006807f015a0e1c25d80150177316400340158ce6316400a40ad80fe027c00680a19b3e0e1c21e838909be0cec306869b07da4a4c05f80da80ff012c036807f0256037c00a83ad022d01fe006806d013e020c1c384bb0ce61834919801b1f8d00ce019807e8097003411780a100da1e54095804b1ed2006c86b404b801a0e1c25d8d9f00da04ac05383bb030a3b1c1eb804a81430034117809f82560582025c5df01e900360068177009602b2006c0a1030203fc04f800d028a052a050c06d0142060407f80bb013e07f40a0802b263e20cc0fd825b0eae0d241298f46828308a400d814081ff01b4006809f0142060407f81fd03ce07dc0a2d2d50856036c05f930a81ff07e401592ed11ce07341968871092a103c1f682870e5a051407f4181832e027a065c03d03dd02860508d87013d0286050809f001a032c0364141841a3b52050c0a1013e00340368d8703f200ac97688e70c0a03fa050c09f00da361c05080a725aa0792065cf350196023491a40a1814206041f288231956103c26f81f9014e0b0c46c864702821a140d4860505e218da0c0c0a725aa07e416192cd11ce079c0958ec6813f060404f800d00da066c1118871081e086c8e49247074e49a210dc2a32562089412d801b04360eb40e891bc844b49440e8926e844701b4006809f0302066c0158833044502ee92f91c9017649a2111c1fb04b6006c10d83ad2361086e7f18887252507ee93791cf057a49b20cdc19b03f613a419688710782103c0fc82c300560a1c96687f70f421cb41119267049a49120fdc1f90586079c966821b04b604cc112836b04be07ea10dd267238e0cbc931419b843621c4207832d078213a40fc82c3050e4b343fb872d0336088e0d682250c5209d437786cc8337066c909421b83f20b0c01580f103ce4b3498f930304464b94112825b04ea0dac17c825f043608e47b1422383364954929832f2375066e0f3804106d6066c10dcc59037d066e7f083031f410606036800d013e0604053922b00364a4c7df4181814e079c0a081ad17e50506161800302e64b341b5829f17fe060204fc19b00da027c1f2832d001a05020fbcfc31f360cbc7e341cd9e723c5c1978f3c81ff3c5c79e828d1e75027e07f800d00da027c0cdd293014a058204fc09f029746c47df8247247103fe05080a7001a01b407f92930283208c20782c311b2050491081e703ee052a0a0c823081e050490a82a32562074491c4141858623640f3814b02823f3c3978fd282830a8c958804103a24ab41b58d031ee903fe0539293013e086c0f78fbe813f0b0c96681f903ce239c766400d870a03fc303806d0282027c029800c813f027c923400d801a31640cd414181fe014c303806d0282088c62c81cc8447086c114801b071e088a114d1cf1fbe091c937414185864b3402981f903ce239c1118c5901be050477442239da63b5c76580bb84b60eb2006c0bb03ce068c0068ed081ff029c949806d001604ac01d81cd03f203fc30681e71edd07be07d826083cb0eec0c28ed4839b183401390ea822b156c16492b1260a07ba07bc0f31f75031e0798f9a815b0c2c15c8115015a031c0569215208e07348d840c7818e4bd444e803b01ee4362056c0ad03c9073602081cc822b0e146498114833b03cc7cf41158c0e04540c9819d03ca031c62c807514c6088c5318229062a416a114ca6301ed088e8de82552391031e063821b808200f47e541e5a0ca056c8e841d18ab64aa208acc930229060e771834f2145053614e80f324f63b2c7d2834f1f41045697a803b015a031c44e90d9113a03da063c0c701e63f5a063c25501e63f2a056c0f321da22747f1406d8032012c0568115070a44aa02bc7950031012e0368057009501be7b9806f1edd015e0c98639018e0c2c02b40c7805e0534063405780ae060c15c81e503060ae402b81d083730bcc0ca418380ae0ae40c181b883cb086c84e41d183ca088c0e8815b2371)))) (q (q (ReplayFast.packedGroup 6 0x7c042828b05fe229417c82fb04de0a7c1dd802b0f42027c96a809b0395027e14e927b053e23943068f6e810b017400f800105f64a4c17d80f31ec6021433a94171f3902160448eca80bb0ae402e40818412026459e405d80ba08ac00f405d8002031a00fc2b900ba02141f88001001a064c0298f15013e184404091a7234a007c303919f036a1c64055c8d32525007e0068001003d027e00691a1149a18448d3409b83ea06240c5409583e207d4495408f801a4662042c05d0002003404286110572469c8cd860d25aa468c17588d280bb0004006805c810b003400082b9003d017e006801e80bb0ae48cc401f81e63e62000c01f010a000402f805d042e4a4c020825d01160b2c7a283cb1da1017602f8085000200348fe83cb1f5e218c04d805d23ed021600f800100be021410b9293279e0082044d3cf00a5021600691e723fa18348fc90ad177203847d7402181e63f22000c01f0002008430888f304ba022c020800f00561e8498f860d169a0b647a440818c0e00c2010c01f000200340108c5910c6184402e90b1013642da02fc611003d017610489f701121aba010c01f0c220172000c01f000205b4000801f0102181c0c98047077217940108e271772118c09c808500be328a010c00d032618340668611011d000600f8081001a181c12e8053013e085c94980210002025401e8f56804302ac15480070042003c163821904060c12010c0211d9d02ae1658edc813f40cc8f480d31e4d023e091903b207a03847a940818146002c66d8047000d0126051829b11622b4200fc049001a064c00f80ab006202048ec9227243e4894155816313ee3cc4821810301ee0cd411d90bc8103064c024801f015600c4006808f010202dc078815b257e413482592d30556027a05bc15b208902068ed91e123c640c415584f50101023e0c98049003e02ac01880a3016e02e406080bf0f5a03c495f80c31c9e09d40ae8d3b04ca0a7c04790c681873f147e182ab0506027e17c809e8183028c96a80c8817f028c12e81932432486c0b182ab1e5e0fec700810309da306a05cd22f246202f490987ad05064c247de824b217d02de00680be8157007c05b89f7208602dc00f80a30172484402080f7217a054400691d9059602ac79840b9a5aa03da05bc01f0752003405b80b9018201040ad829d005649ec3d0860b169a4122060c15b01e641045bd8f548173056c81840b7803e012406080c3016e01043d680b901ca380472780ab052a055c06d40e585963ce4260860b0ff63cdc0988ee681733f0c26085590ff613b405c8ecc81b7081c0e781d8816f007c05e80c10092007c06182c3254203cc7dc80b7000e054415b80ab1e5d030e91780a30186484c02090bf0c1603cc91681311f79030e96a80f31f790306051800d0182475c96a80f31f550306024800d23b6007c3d6829d1f5649ec854815101563c941a7860b23bd02ae72780ab056902e67278a49015709d41c9408185b20202047c2f9015500c65dd829b0e86007436384e10502077200fc01f26722eec0d481f5053611cc0e0802b02b61e845b1808f048a06f400f933903ea03045dd81a90062056c01587a1057e202c06480c30082033c0f890c10172411a067c04109164abc46081f08187486c820800701720a0a060cbbb03524ce40fa84730056056c0e087a10c16023e5b18fc12186412496a80c3121e485a037c415008211cc01582bf102a4abc3d0880b0b5e04d41b9864680630034239802b02b63eac8548b630f4240c496a80c3121e475a00fc049006201bc00f9227244242f405294170136484200fc0f1260600ac419801f055634ec141827505f2023c04f82392189027e16187ff09821bc498483410d6e1554667408f847242fa00fc2fb247e48dc26093090ab2007c9e7921a803f15547408e7d0082105419e87e50aae431c00f8307057501be00691d923b647848f1808f040242a414180b920610176006806e8063182c02e800d053a49ec0188863013e2dec91187332085027e8ef8733206100c6024805d019e00c491192112442027c90f4031819e010c367815b018204ec06d804110c6411c824821d0061036e17d921920824c240a8813c819f00348eb80cf23bd030600390c3043a030202ec60b00ba039400a405d8c16017204fc415043a111a02ec0f3013e3ee2024c04917760a6c07f80db00922eec0d48117021e2eec14d805d0c0a075c90d8f3b008204140d24117801a01245dd860501b60a6c02e91d723ba026c8f1405d8c5e1b24270805c81ff1d0c31786c681b701243028603177606a499c81f508e6043c0e08fe68093180c02440bf8666478a047c0db1f5501be07981168093023c02492230056056c53d931f0f424b5490880411699012607f82fb25aa03fc092923b242e010402490c3209201bc91a80bf060a09d4727406f898207545a5806f07c1012607f812524760bec2ac930909da155402490c2824b0bec10a92d502490416007810482634c241258352818336b48628da9218213042ac930901820cf42ab801e824b0bec90c85592612056c2768555000e012482040ff801a477c06791d7176642a2067c00d043a04c4818804106a602e485440c382a20192024c0490186053a05cc151030d02ae02480ab02a202e2061c15106fe049c18880c3019d023e047860501fd) (q (ReplayFast.packedGroup 6 0x6d48d7403f805202a402e80810072155447e91aa807302a42bc8080802f003400380170052056c00a9030802f005401f80070002064c01c8017015202042bc8015005200ac14e82a302b61ee498f88030f22410482280251db500564318014807300544318039007f001c01480a0807300040038015113a1814014815b034e0a348264021837e4cba00ac12b000e00a400a401f8082000400380a9010215549578041000e0004054802901e6025401581f504121e8491c83cf03e1001e15c801f000e008401c8a1325a900e600f819d0043007c003802125aa056c48a4021803e000401081b11eb2091c831401f803e001c01c800d00be4b5405290968073007c003802100020034015931f00724b540ad830c807300e481f89291f6d00e6123815f05523d4a010c0a3279e001a00fcb8d000d005e1c18381052a08144914007802e2a040038001002e4ce402e81f50536007c020802b0f4207c417c803f0bf9007e01080078002005c99c820900ba2eec0d481f50536003401c8473000e00ac15f87a1262e007c02081f105f200fc29c8075082a0744853403f814a3294040806509ce07b200fc00d233608ac7ce400780024ce40fa829b001a001c020803f05f6007c022808901e200ac98187a103e20be411c90c8808b0a6c5dd80010326050c179819505963bca01fc041267207d414d801f01e200ac98187a1217207c417c8238800f000402e815b13e2001c6528233010100e60008017267208245dd81a903ea0a6c006861904f211cc01c803f0082011417d806f0ab64abc9498fa280df01bc8e84045977606a499c81f508e6000400691a9234e3e6404280aa807f46f48cd8f9d05ca46aa01cc001002e4ce4104829b04f218645dd81a903ea00e400f8041007e0ccc0379272807f4ce40fa829b0002003490782ab04ee0b6417c823f0a7100e600b933903aa0df40008209053609e468c805d177606a4006803905f6001c09d8045194a02049b784e70afe054c2e0803f00ca0c7c29b4039a3e647c418180e8803f010418e401782f2005c00f8073008200e402e8001013647241048a13012a427204dd2af213a15540528080802f01cc00b8041060603c401592bf0f4222e204ac08101ba230a039c039004302ec0104039803e005c1b0801f002e00e4727827500e647041818265105a4a3c9978fcf13ee218c82940739c9e09d417d80010982026c02e8303012a1bda01cc01f00e600e492b82e5243101ce00f82fb098201ca04dc22b023901ce02e80010135005e0008073249e00043d680171fb901ce00f809f00e6000405391d513ee419c66d90f6814f010417d800109821eb405392931f51029e01588331c9e09d4104800102b603d469d815d04ca0b2c2aa829f05f20aec87c8ef30d2609b409b4073803e027c020800100e64754938881505961eb40ad90f708863d2c7f4826920cd01ce02080010f5a0afc015928f106601cc0f881f5032209d413291d11f520b948db407380020be403991d102ea429a039c2f90f5a1304000815b01ea038c2aa82bb00e63bcc09b8f7503a60cf204fc00124b600048e282fb000203cc0ad9309000e3f4c82b8555027601149f0409b81ea02560038555010304ec0228c150575017614a82050321007e04d8041001a00040c980ad00ba02541048e4f03864df413a828b013e46741818397003e42b434a91f90102325c0f0409fa6fa01040bb8193013e03cc35a8f99081e010c1c88d6d00cd027e2ad8041060609941668831105a4ac4947934503a213bc17a871b08f608444134095801a02548fd91f7017e0ae48ce4095801a00041519305057e4a3c07880f30082064c2ad86b50bfe110c04a80a70516063c0c881a903ea07c406b82f9041e09ac11c82e71eca4a7c0a14095881e02e404a80b723420a44195818f037214e202ec0ad001a017404f91f71c9e070c14581a9233a0c0c4fb81eb206a218c7d7409f801a47ec0798faf017e46741458191013e42b205fc00d01e63ebc021830302b60cac5079035215a15549f1405d815a026c020800d017e082435a840f0342230c02e40bf813602b42ad800d017e029c1458e49035219cc25d8ca5216a05c485840bf813602b42ad81d50082003400080f3057e03c435a840f016e02e68d28877240d02de04a91a11f320cac17c853900ca230c0aa837c815b0034000802b263e02dc05691a8816f029c145818f0d820642056c001001a03cc7db815b2172227481f409b801a00048f980ad1c9e08dc04d40ad801a00048f991ef032647ac079802b1f5a20cc04d818f032207d4170840f000e065404f81ff049e24d204fcca5032a04ec052804303aa34641be815526de041c275859d024d026e13a828b01b1025618180ea810b04441d1401798b2437a000c0010232005a02ad2931f71005e000801700561e8414e927b01da0a2c06f8753053e0b4417c8094802f00040548029002e4a4c0634017800202a401480170f5a016c0ed4017800200a400b86030326182c02a92132432486c003829727b213b41248fb880ab02a426d887505361b2456887a51b79005e02a80170001017601587a1053a49ec06f8b4d21650156000805b01be03cc14e802b24f61e845a68f6e80030ae4000401f815a479a000c01f000246b430691cb00aa00ec509800a804b003c012401f80ba) (ReplayFast.packedGroup 6 0x13630a8c0a805f00bc07e4009814601340068b4f00124ee430a8ff2809b0bf4186404987e20974029812b1dc1005600a8040800b128400240478616020a016c1f5005a0632021c12b2121008625d83b3078209d435980208083393c0e18d9f087a08240358386807300041528018806f004c0024031800201f2015c00d1f6d007e006903e800b0014006800506161974307860b0c1a007c018802b22e645b40a3803719b6406201bd17905464c141d1811b22f500ae00f860d0c1e001432e830b087a45b41da84bb008203d401585550f4209cc0a340318c1e183484286030c1a183c8b8803122da007c29e860b00660b048a9403580820452019c2a3260a45e480c8093055a0b3c100884502ba1bbc48191768063007c01880050cba010401a81468063183430782b922a5007e307801f1acd00866b2818e803f0034002c60d000a007c0188005003e00043069117000a00fc01040318002445c15291e48043007c00280010c16180c901911d054a00cc902401f800a182c301801f00420a94018926724ca00ce146800280631834002801f00420a9401f92288043007c00280010bd1007e00f8005000218343058603226248c4152803f2485007e0028001053a49ec010801100060aac1ef81e9050500760009129054a48ca002c78d000a183430586030c1e19748af8147006600742aa801e803b1834307917b0c1645e48af860305f61ab401b916d057e4a3c405803922e600743a18b8b006212ec33790fd0bba194a01cc11b1236033a01bc1b3009a025c232867b0e461d14090813b035e04b2019c60d0c1e182c301801f0aaa156c8b6804d018a103423282fb25ea04ec096401fa2e203c498180f5095212ec2768093009243f407c8f0b25ea1af408980b2800b1834307803322de183c30180330c1a182c32e915f22e245e48bb86f1098200dc8bd800521fa0ae48a988a1203200e48b6801f058603d417c87ff0aaa31ac39440398a7a4212002d17722f245c426086f1000a0b5413a9153114a051a01bc60f006618348af860b22f2180c8b8803721fa457c8bb84c10de20b0c00287ff04ea1adc3978e4f22e500de17d860d0c1e1974008814727ae0b4c7c540338c1a180c0008033222e476c152803f23c900ce019860300021834897922f054a00fc9204033806e00e4021860d0c16180c307803f035a004415284c10002490c29f830103321c641e08f3d209e00cc8db404385f600040dd40398c0600dc306860b0c1e00e201fc25b075a000a01cc001224e489c0d6802b25da4c7c19488b514fe0f0443e827b208600cc8d640378c1a180c90f860d0c16180c32e82fb000206ec26082fb002248c45f9815919b641144228077112d00d6086855505760be400f402582564212011c12b1ec100768bb801d22f5000e0118039171a000a011c035007200fc0088023068a0982011c0390456000e01f8035007200440018029004646e49e7803705a62d7c7cf4023806a00e416187f700564c7c15187910f6e00fc0018029004602348e580250c06471a01fc035007200fc00882fb05461084005403f8f2a00d401c8011000600fc169802905823da201fc795006a00e400880030052095a01cc035007200340238035054a00e400691a9000600fc029861116be098c8d38607234208741a3919e807f000c01c800d006a000478a82dd035623cc0d1919b16be468201cc035000600e401f800d17ea147c130403f801a064c07d86071f6204bc1ab4039800600d45fa800d2526183401c826104b60dd201cc17b04b100d60008057001a441c0018029221a008617d81ba800700e401082fb000600fc008929305a63e6a010c003235a000c01f802b0f420a9405492931f36016c01040038072000c5c68039007e004401a82d303b6016c18c8fba806b02d405890bc800700e401f8051054a000c021921105f605a41dd8f2f1f7200d425d82b3051e06dc1a88054806b00ac976841710a2103c1e08034808702d40214055994a01740684051807219e401f400380a20a8c3c88011148219e40018059243248440d481ab19de07247974051816a19e4021c3bb00a900fe000803922120144893803f2652006201fc001224a010c89782a1007d010e000803f26121554278906e807f0004899864b225e0104899855b255e44ac13080190086003c15981b71df60d4417c8099007e018c02ec13f06350146000805122110166020803d1f7100fe01f82850216065202bc00100ad014605a81ba808f032c7cc403980720034022c0010032032c7d5403f851204ec0cf81d90416027201cc795011d00b6023842b1c6e00b40334023a35a022c78d401584120eac00a401f81e24afc0208b1706d1005e0d48022802b01b402c400784ea08b2000c007029200540038029001a4664000800d000e00a48f2824721524f647d54015802a001c00b80a9252601fa00bc05b000d005600a805d000e02a4949803902b600fc079801f1ead00560008007002a02a4949803925ea336c02280510352005a022d2f5015e145408f80af1b7214540b383c68073001c05492d50002017401c8129007f056c0798f4c802f05cc07982ab1ee500560068017000e00540149198802b001c00a8029002e000478b902500560a8c98f87a12562426401f91b1017a46ac0208b4d2366182c8da8a7f0c06))) (q (ReplayFast.packedGroup 5 0x42005c0130015006e09580548023004c008800b801601a4012401180160044013400b8026090c0058083003a00c40958033218204ac00d83a9058642a485f90c5254229e200ec03100ca00740e181c702563b9a019c031000e04ac02090c080630074003812b1ece09fc109401d8002009200dc0010069002e1f88bb311ea002a008c011003600740018001006244cc0af82a903c6402200ec20d0062000c79e803f06060a0c02b401b8002006406581f28023004401b80390002006c894801d006601447de401b8062000400d803f00a2006200dc0012266006c01d4039806e00040089213224a0a9401f921c806f020c012801300d201445d988130c1e07d40738f668023004401ac609004900460098007007200447dd8035245100460038001003200dc022801105a62e347dc40379b0e020a013c12b006e009c861400f8116003c02482e880cb04ac86040638256423a010c0210d6d016e03d802280b300bc041403b800e3f1a019c0fb006500a601d800a802700bc39f802900b2004c09590a880b300a400380588027019c01480650016016c47a802900b6001c7b380630026182401481c70386016c8618029044242fc18790c080cf183c009406585ae004a031c091002700bc014802509420004009405f8002001202ec0010641004e095801280af3ccc3028f3a80ab009c01b908e80a704ac8454005800a06ea028c00525a9013e00280d0809b001c011402b807200aa01ac247000500ce17180028027004c0b2402f800a4f3a00bc12b2129002e002800a800f4a4c002c0050c22001a004c12b2125001e0048053000e1112004c053000e00bc027804d0012080400b8042805f014c028868b000f1854002c05116aa014c026804f0942002406a80550d9e00140348032800b013c026800900aa0804002812b218900160028007001200d402980d5020200bc8b940178012013427a804f02de138a002c04f009a002402a8201055a13d401a8005059e138c0ae86ef097609d400b86c9247500be0e2802e800f001c5b4405580aa04ac863405580a62d9a01ac3090099001e002804d05f6001c8ef8057009e00240388078800f001402b805f006a01342508069009e0c0c02e82df009e001c00b4035809a1284034804f006a015202fc04d0942015c034800501dd005e0c8818f03ea005a02ec04f074a002202bc05318bd0156185921480a7003402780090552014402682fb00a604cc50140538002013417d82b080a30144304860700490016002804c80a30294006804d05f60f0a027c04f0c2a2912027c003055d0136054804d1402003400089e5014a0024856804f20e5) (q (ReplayFast.packedGroup 3 0x6415381088013002c00780090036089c009860d0c0e00040218051002e021c15f829d01e24a3c401880f003a46448cb91930de21cbc01086b8803b00040098023005a05aa004c00f0026012c00780130016000400e8c4100a60004009804307620f041da84bb004a00040098008804b0d2c59b8328803b002c207860d0002004c026801301062094000844d00c5006e43884e926720a6c030804e801f003c009c6150015003e007805d0009003e02c800500020ae4479800f0015004600880830026006c028805a803700f452083208027011c008c3f102ee006a005c00b001a002c02f800b0022001c02240118cf2) (ReplayFast.packedGroup 2 0x148003000a00040048a4102fe098418180fb000d0026001800502fa0002003c005000e00ac431801e800f001415280008007000c002c013002200060028001001e004c0038023001200543058005002600bc041800102560c5c0314009801e003400780090016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37128 : (runProg 6 (evenMask 217) (s37128,get4 s37128 0) p37128).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 44] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 58] [15] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [63] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 60] [15] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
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
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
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
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h3 h9 h13 h21 h35 h50 h51 h53 h57 h67 h70 h74 h85 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u6 := (R u70 Z247 70)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s37128 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3498,(R Z7305 u13 13),(R u1 Z4 1)⟩,⟨Z1134,Z4757,Z7755,Z1134⟩,⟨Z1906,Z5508,Z1906,Z1906⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R Z6413 u35 35),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩⟩,⟨⟨Z334,Z3679,(R Z7412 u13 13),Z334⟩,⟨(R Z1333 u10 10),Z4903,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2039 48),Z5685,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2833,(R Z6595 u35 35),Z2833,Z2833⟩⟩,⟨⟨(R Z591 u10 10),Z3853,Z7494,(R Z591 u10 10)⟩,⟨(R u21 Z1481 21),Z5109,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨Z2218,Z5859,Z2218,Z2218⟩,⟨Z3080,Z6801,Z3080,Z3080⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4359,Z7608,(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1648 96),Z5294,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2343,(R Z6258 u35 35),Z2343,Z2343⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7089,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z160,Z3525,Z7328,Z160⟩,⟨(R u21 Z1164 21),Z4782,(R Z7777 u35 35),(R u21 Z1164 21)⟩,⟨(R Z1950 u6 6),Z5545,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨Z2648,Z6436,Z2648,Z2648⟩⟩,⟨⟨Z404,Z3713,(R Z7439 u13 13),Z404⟩,⟨Z1364,Z4948,Z1364,Z1364⟩,⟨Z2083,Z5716,Z2083,Z2083⟩,⟨Z2879,Z6658,Z2879,Z2879⟩⟩,⟨⟨Z660,Z3874,Z7527,Z660⟩,⟨(R u32 Z1520 32),Z5164,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2237,Z5977,Z2237,Z2237⟩,⟨Z3147,Z6835,Z3147,Z3147⟩⟩,⟨⟨(R u115 Z969 115),Z4475,Z7692,(R u115 Z969 115)⟩,⟨Z1730,Z5336,Z1730,Z1730⟩,⟨(R u112 Z2377 112),(R Z6306 u13 13),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3328,Z7122,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z3591,(R Z7362 u35 35),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u32 Z1216 32),Z4827,(R Z7795 u35 35),(R u32 Z1216 32)⟩,⟨Z1971,Z5573,Z1971,Z1971⟩,⟨Z2754,Z6517,Z2754,Z2754⟩⟩,⟨⟨(R u74 Z495 74),Z3763,(R (R Z7456 u13 13) u35 35),(R u74 Z495 74)⟩,⟨Z1400,Z5017,Z1400,Z1400⟩,⟨Z2144,Z5751,Z2144,Z2144⟩,⟨Z2988,Z6708,Z2988,Z2988⟩⟩,⟨⟨(R u74 (R u70 Z715 70) 74),Z3995,Z7546,(R u74 (R u70 Z715 70) 74)⟩,⟨(R u32 Z1575 32),Z5200,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2269 112),(R Z6111 u13 13),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3184,Z6863,Z3184,Z3184⟩⟩,⟨⟨Z1015,Z4607,Z7709,Z1015⟩,⟨Z1818,Z5378,Z1818,Z1818⟩,⟨(R u112 Z2428 112),(R Z6328 u13 13),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3392,(R Z7141 u35 35),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u70 Z293 70),Z3641,Z7381,(R u70 Z293 70)⟩,⟨(R (R Z1275 u9 9) u17 17),Z4866,Z7819,(R (R Z1275 u9 9) u17 17)⟩,⟨Z2014,Z5652,Z2014,Z2014⟩,⟨Z2796,Z6564,Z2796,Z2796⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3818,(R Z7474 u13 13),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1431 32),Z5062,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2178 74),Z5817,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R u115 Z3030 115),(R Z6780 u13 13),(R u115 Z3030 115),(R u115 Z3030 115)⟩⟩,⟨⟨Z774,Z4251,Z7589,Z774⟩,⟨(R u96 Z1607 96),Z5255,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z2319 u13 13),Z6152,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3235,(R Z7069 u13 13),Z3235,Z3235⟩⟩,⟨⟨Z1040,Z4727,(R Z7738 u35 35),Z1040⟩,⟨Z1857,Z5413,Z1857,Z1857⟩,⟨(R u48 Z2471 48),Z6362,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3451,Z7162,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3505,(R Z7311 u35 35),(R u65 Z28 65)⟩,⟨(R u70 Z1140 70),Z4762,Z7762,(R u70 Z1140 70)⟩,⟨(R (R Z1920 u97 97) u117 117),Z5526,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u115 (R u113 Z2605 113) 115),Z6418,(R u115 (R u113 Z2605 113) 115),(R u115 (R u113 Z2605 113) 115)⟩⟩,⟨⟨(R Z351 u67 67),Z3686,(R Z7416 u13 13),(R Z351 u67 67)⟩,⟨(R u74 Z1339 74),Z4917,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u48 Z2047 48),Z5691,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2843,Z6606,Z2843,Z2843⟩⟩,⟨⟨Z600,Z3857,(R Z7513 u35 35),Z600⟩,⟨Z1499,Z5128,Z1499,Z1499⟩,⟨Z2225,Z5865,Z2225,Z2225⟩,⟨Z3101,Z6808,Z3101,Z3101⟩⟩,⟨⟨Z920,Z4379,Z7612,Z920⟩,⟨(R u96 Z1652 96),Z5303,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2349 48),Z6272,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7097,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z184,Z3553,Z7346,Z184⟩,⟨(R Z1196 u85 85),Z4795,(R Z7781 u35 35),(R Z1196 u85 85)⟩,⟨Z1956,Z5550,Z1956,Z1956⟩,⟨(R (R Z2652 u50 50) u51 51),Z6446,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3721,(R (R Z7444 u13 13) u35 35),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1374,Z4972,Z1374,Z1374⟩,⟨(R (R Z2109 u9 9) u57 57),Z5727,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z2891,Z6666,Z2891,Z2891⟩⟩,⟨⟨Z667,Z3878,(R Z7533 u35 35),Z667⟩,⟨(R u32 Z1532 32),Z5172,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2241,(R Z5996 u35 35),Z2241,Z2241⟩,⟨(R (R Z3156 u117 117) u121 121),Z6841,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z989,Z4527,Z7696,Z989⟩,⟨(R Z1737 u50 50),Z5352,(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u112 Z2388 112),(R (R Z6313 u13 13) u35 35),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3334,Z7127,Z3334,Z3334⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3613,(R Z7366 u35 35),(R u65 Z231 65)⟩,⟨(R u96 Z1229 96),Z4848,Z7799,(R u96 Z1229 96)⟩,⟨Z1987,Z5577,Z1987,Z1987⟩,⟨(R (R Z2759 u50 50) u53 53),Z6532,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R u74 Z504 74),Z3769,(R (R Z7460 u13 13) u35 35),(R u74 Z504 74)⟩,⟨Z1408,Z5034,Z1408,Z1408⟩,⟨(R Z2162 u10 10),Z5767,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R (R Z2996 u114 114) u121 121),Z6735,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z744,Z4079,Z7553,Z744⟩,⟨(R u32 Z1579 32),Z5206,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2279 112),Z6118,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3207,Z6879,Z3207,Z3207⟩⟩,⟨⟨Z1019,Z4635,Z7713,Z1019⟩,⟨(R Z1839 u35 35),Z5390,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R u112 Z2432 112),(R Z6336 u13 13),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3397,Z7145,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u70 (R Z298 u66 66) 70),Z3656,(R Z7398 u13 13),(R u70 (R Z298 u66 66) 70)⟩,⟨Z1281,Z4876,Z7826,Z1281⟩,⟨Z2019,Z5658,Z2019,Z2019⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z6570 u35 35),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z548,Z3824,(R Z7478 u13 13),Z548⟩,⟨(R u96 Z1445 96),Z5068,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u74 Z2182 74),Z5833,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3044,(R Z6785 u13 13),Z3044,Z3044⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4275,Z7595,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1632 32),Z5263,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2330,Z6162,Z2330,Z2330⟩,⟨Z3250,(R Z7075 u13 13),Z3250,Z3250⟩⟩,⟨⟨(R u21 Z1056 21),Z4736,Z7742,(R u21 Z1056 21)⟩,⟨Z1865,Z5448,Z1865,Z1865⟩,⟨(R u112 Z2475 112),(R Z6367 u35 35),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3456,Z7171,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3512,Z7315,(R u1 Z45 1)⟩,⟨(R u21 Z1149 21),Z4766,(R Z7769 u35 35),(R u21 Z1149 21)⟩,⟨Z1925,Z5533,Z1925,Z1925⟩,⟨(R u115 (R u113 Z2615 113) 115),Z6425,(R u115 (R u113 Z2615 113) 115),(R u115 (R u113 Z2615 113) 115)⟩⟩,⟨⟨Z372,Z3701,(R Z7420 u13 13),Z372⟩,⟨(R u74 Z1347 74),Z4929,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2061 112),Z5696,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2853,Z6622,Z2853,Z2853⟩⟩,⟨⟨Z645,Z3863,Z7517,Z645⟩,⟨Z1508,Z5136,Z1508,Z1508⟩,⟨Z2229,Z5870,Z2229,Z2229⟩,⟨Z3108,Z6814,Z3108,Z3108⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z4395,Z7619,(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1656 96),Z5309,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2359 48),Z6284,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3320,Z7101,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3560,(R Z7353 u35 35),(R (R Z188 u66 66) u67 67)⟩,⟨(R Z1200 u85 85),Z4811,(R Z7785 u35 35),(R Z1200 u85 85)⟩,⟨(R u70 Z1960 70),Z5562,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R u115 Z2664 115),(R Z6500 u35 35),(R u115 Z2664 115),(R u115 Z2664 115)⟩⟩,⟨⟨(R u65 Z449 65),Z3739,(R Z7448 u13 13),(R u65 Z449 65)⟩,⟨Z1378,Z4996,Z1378,Z1378⟩,⟨(R (R Z2130 u97 97) u121 121),Z5732,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z2959,Z6680,Z2959,Z2959⟩⟩,⟨⟨Z671,Z3882,(R Z7537 u35 35),Z671⟩,⟨(R u96 Z1546 96),Z5186,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2248 48),Z6012,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3164,(R Z6849 u35 35),Z3164,Z3164⟩⟩,⟨⟨Z996,Z4543,(R Z7700 u35 35),Z996⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z5359,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2404 48),(R Z6317 u13 13),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3341,Z7131,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3617,Z7370,(R u70 Z276 70)⟩,⟨(R u96 Z1238 96),Z4854,Z7803,(R u96 Z1238 96)⟩,⟨(R Z1999 u35 35),Z5582,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨Z2780,(R Z6536 u35 35),Z2780,Z2780⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z3793,(R Z7464 u13 13),(R u74 (R Z510 u66 66) 74)⟩,⟨Z1412,Z5043,Z1412,Z1412⟩,⟨Z2167,Z5787,Z2167,Z2167⟩,⟨Z3005,Z6741,Z3005,Z3005⟩⟩,⟨⟨Z761,Z4147,Z7578,Z761⟩,⟨(R u96 Z1599 96),Z5227,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2286 112),(R Z6134 u35 35),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3222,Z7057,Z3222,Z3222⟩⟩,⟨⟨Z1028,Z4659,Z7726,Z1028⟩,⟨Z1845,Z5396,Z1845,Z1845⟩,⟨(R u112 Z2436 112),(R Z6344 u13 13),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3428,Z7150,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z308,Z3665,(R Z7403 u13 13),Z308⟩,⟨(R (R Z1305 u81 81) u121 121),Z4885,Z7847,(R (R Z1305 u81 81) u121 121)⟩,⟨Z2024,Z5662,Z2024,Z2024⟩,⟨(R u115 Z2819 115),(R Z6578 u35 35),(R u115 Z2819 115),(R u115 Z2819 115)⟩⟩,⟨⟨(R Z560 u67 67),Z3828,(R Z7484 u13 13),(R Z560 u67 67)⟩,⟨(R u96 Z1452 96),Z5076,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2201,Z5838,Z2201,Z2201⟩,⟨Z3054,(R Z6791 u13 13),Z3054,Z3054⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4299,(R Z7599 u35 35),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1639 32),Z5269,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2335,(R Z6236 u13 13),Z2335,Z2335⟩,⟨Z3255,(R Z7079 u13 13),Z3255,Z3255⟩⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z4742,Z7746,(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1871,Z5459,Z1871,Z1871⟩,⟨(R u112 Z2479 112),Z6384,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3464,(R Z7297 u13 13),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨Z153,Z3519,(R Z7323 u35 35),Z153⟩,⟨(R u21 Z1159 21),Z4774,(R Z7773 u35 35),(R u21 Z1159 21)⟩,⟨Z1945,Z5539,Z1945,Z1945⟩,⟨Z2628,Z6432,Z2628,Z2628⟩⟩,⟨⟨(R u70 Z380 70),Z3707,(R (R Z7435 u13 13) u35 35),(R u70 Z380 70)⟩,⟨(R u74 Z1352 74),Z4935,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u112 Z2071 112),Z5702,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2867,Z6634,Z2867,Z2867⟩⟩,⟨⟨Z654,Z3869,Z7523,Z654⟩,⟨Z1515,Z5147,Z1515,Z1515⟩,⟨Z2233,Z5914,Z2233,Z2233⟩,⟨(R (R Z3126 u53 53) u57 57),Z6831,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4411,(R Z7688 u35 35),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5330,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 Z2363 48),(R Z6293 u13 13),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3324,Z7118,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3566,Z7357,(R Z192 u67 67)⟩,⟨(R u32 Z1209 32),Z4820,(R Z7790 u35 35),(R u32 Z1209 32)⟩,⟨Z1967,Z5566,Z1967,Z1967⟩,⟨Z2734,Z6508,Z2734,Z2734⟩⟩,⟨⟨(R u74 Z488 74),Z3759,(R Z7452 u13 13),(R u74 Z488 74)⟩,⟨Z1385,Z5007,Z1385,Z1385⟩,⟨(R (R Z2135 u97 97) u121 121),Z5746,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨(R (R Z2968 u50 50) u57 57),Z6694,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z3886,Z7541,(R (R Z697 u6 6) u10 10)⟩,⟨(R u96 Z1558 96),Z5192,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2255 48),Z6106,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3179,(R Z6853 u35 35),Z3179,Z3179⟩⟩,⟨⟨Z1005,Z4575,Z7705,Z1005⟩,⟨(R u115 Z1797 115),Z5368,(R u115 Z1797 115),(R u115 Z1797 115)⟩,⟨(R u48 Z2408 48),(R Z6321 u13 13),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3359,(R Z7137 u35 35),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u70 Z283 70),Z3632,Z7377,(R u70 Z283 70)⟩,⟨(R u96 Z1245 96),Z4860,Z7813,(R u96 Z1245 96)⟩,⟨Z2004,Z5597,Z2004,Z2004⟩,⟨(R (R Z2785 u114 114) u117 117),Z6548,(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩⟩,⟨⟨Z519,Z3810,(R Z7469 u13 13),Z519⟩,⟨(R u32 Z1420 32),Z5052,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u74 Z2171 74),Z5810,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R (R Z3020 u51 51) u57 57),Z6768,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z768,Z4223,Z7582,Z768⟩,⟨(R u96 Z1603 96),Z5234,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2306,Z6142,Z2306,Z2306⟩,⟨Z3228,Z7061,Z3228,Z3228⟩⟩,⟨⟨Z1036,Z4711,(R Z7734 u35 35),Z1036⟩,⟨Z1851,Z5402,Z1851,Z1851⟩,⟨(R u48 Z2460 48),Z6351,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3434,Z7154,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z320,Z3671,(R Z7407 u13 13),Z320⟩,⟨Z1314,Z4896,Z1314,Z1314⟩,⟨Z2030,Z5671,Z2030,Z2030⟩,⟨Z2823,(R Z6588 u35 35),Z2823,Z2823⟩⟩,⟨⟨Z565,Z3832,(R Z7488 u13 13),Z565⟩,⟨Z1466,Z5087,Z1466,Z1466⟩,⟨Z2212,Z5848,Z2212,Z2212⟩,⟨Z3061,Z6796,Z3061,Z3061⟩⟩,⟨⟨Z894,Z4331,(R Z7603 u35 35),Z894⟩,⟨(R u96 Z1644 96),Z5287,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2339,Z6250,Z2339,Z2339⟩,⟨Z3262,Z7085,Z3262,Z3262⟩⟩,⟨⟨(R u21 Z1102 21),Z4751,Z7750,(R u21 Z1102 21)⟩,⟨(R Z1896 u53 53),Z5493,(R Z1896 u53 53),(R Z1896 u53 53)⟩,⟨(R u112 Z2483 112),Z6405,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3491,(R Z7301 u13 13),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3500,(R Z7306 u13 13),(R u1 Z7 1)⟩,⟨(R u70 Z1137 70),Z4759,Z7757,(R u70 Z1137 70)⟩,⟨Z1912,Z5521,Z1912,Z1912⟩,⟨(R u115 (R u113 Z2602 113) 115),(R Z6414 u35 35),(R u115 (R u113 Z2602 113) 115),(R u115 (R u113 Z2602 113) 115)⟩⟩,⟨⟨(R Z347 u67 67),Z3680,(R Z7413 u13 13),(R Z347 u67 67)⟩,⟨Z1335,Z4904,Z1335,Z1335⟩,⟨(R u48 Z2041 48),Z5686,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2837 u117 117),(R Z6596 u35 35),(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨(R u74 Z593 74),Z3854,Z7495,(R u74 Z593 74)⟩,⟨(R u21 Z1484 21),Z5110,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2219,Z5862,Z2219,Z2219⟩,⟨Z3081,Z6802,Z3081,Z3081⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4363,Z7609,(R (R Z906 u17 17) u50 50)⟩,⟨(R u96 Z1649 96),Z5296,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2344,(R Z6260 u35 35),Z2344,Z2344⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7090,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z161,Z3528,Z7343,Z161⟩,⟨Z1167,Z4787,(R Z7778 u35 35),Z1167⟩,⟨Z1951,Z5547,Z1951,Z1951⟩,⟨(R (R Z2649 u50 50) u51 51),Z6437,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3715,(R Z7440 u13 13),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1369,Z4950,Z1369,Z1369⟩,⟨Z2084,Z5720,Z2084,Z2084⟩,⟨Z2887,Z6660,Z2887,Z2887⟩⟩,⟨⟨Z663,Z3875,Z7530,Z663⟩,⟨(R u32 Z1522 32),Z5165,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2238,Z5978,Z2238,Z2238⟩,⟨(R (R Z3152 u117 117) u121 121),Z6837,(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨(R u115 Z971 115),Z4499,Z7693,(R u115 Z971 115)⟩,⟨(R Z1733 u50 50),Z5337,(R Z1733 u50 50),(R Z1733 u50 50)⟩,⟨(R u112 Z2378 112),(R Z6308 u13 13),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3329,Z7123,Z3329,Z3329⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3593,(R Z7363 u35 35),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u32 Z1218 32),Z4842,(R Z7796 u35 35),(R u32 Z1218 32)⟩,⟨Z1977,Z5574,Z1977,Z1977⟩,⟨(R (R Z2755 u50 50) u53 53),Z6518,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨(R u74 Z497 74),Z3764,(R (R Z7457 u13 13) u35 35),(R u74 Z497 74)⟩,⟨Z1401,Z5019,Z1401,Z1401⟩,⟨Z2157,Z5752,Z2157,Z2157⟩,⟨Z2991,Z6709,Z2991,Z2991⟩⟩,⟨⟨Z724,Z4019,Z7547,Z724⟩,⟨(R u32 Z1576 32),Z5201,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2273 112),(R Z6112 u13 13),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3189,Z6865,Z3189,Z3189⟩⟩,⟨⟨Z1016,Z4619,Z7710,Z1016⟩,⟨Z1832,Z5380,Z1832,Z1832⟩,⟨(R u112 Z2429 112),(R Z6330 u13 13),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3393,(R Z7142 u35 35),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u70 (R Z294 u66 66) 70),Z3652,Z7382,(R u70 (R Z294 u66 66) 70)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4871,Z7820,(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2016,Z5653,Z2016,Z2016⟩,⟨Z2797,Z6565,Z2797,Z2797⟩⟩,⟨⟨Z541,Z3820,(R Z7475 u13 13),Z541⟩,⟨(R u32 Z1432 32),Z5065,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2179,Z5819,Z2179,Z2179⟩,⟨Z3032,(R Z6782 u13 13),Z3032,Z3032⟩⟩,⟨⟨Z775,Z4255,Z7590,Z775⟩,⟨(R u96 Z1608 96),Z5256,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2326,Z6154,Z2326,Z2326⟩,⟨Z3236,(R Z7071 u13 13),Z3236,Z3236⟩⟩,⟨⟨Z1041,Z4731,(R Z7739 u35 35),Z1041⟩,⟨Z1859,Z5414,Z1859,Z1859⟩,⟨(R u112 Z2472 112),Z6363,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3452,Z7166,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z3506,Z7312,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨(R u70 Z1141 70),Z4763,Z7763,(R u70 Z1141 70)⟩,⟨(R (R Z1922 u97 97) u117 117),Z5528,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R u115 (R u113 Z2612 113) 115),Z6420,(R u115 (R u113 Z2612 113) 115),(R u115 (R u113 Z2612 113) 115)⟩⟩,⟨⟨(R Z352 u67 67),Z3688,(R Z7417 u13 13),(R Z352 u67 67)⟩,⟨(R u74 Z1341 74),Z4920,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u48 Z2048 48),Z5692,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2844,Z6608,Z2844,Z2844⟩⟩,⟨⟨(R u74 Z605 74),Z3859,Z7514,(R u74 Z605 74)⟩,⟨Z1502,Z5131,Z1502,Z1502⟩,⟨Z2226,Z5866,Z2226,Z2226⟩,⟨Z3103,(R Z6809 u35 35),Z3103,Z3103⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4383,Z7614,(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1653 96),Z5305,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2350 48),Z6276,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7098 u35 35),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z185,Z3555,Z7347,Z185⟩,⟨(R Z1197 u85 85),Z4802,(R Z7782 u35 35),(R Z1197 u85 85)⟩,⟨(R u70 Z1957 70),Z5558,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u115 Z2659 115),Z6448,(R u115 Z2659 115),(R u115 Z2659 115)⟩⟩,⟨⟨(R u65 Z443 65),Z3724,(R Z7445 u13 13),(R u65 Z443 65)⟩,⟨Z1375,Z4973,Z1375,Z1375⟩,⟨Z2110,Z5728,Z2110,Z2110⟩,⟨Z2892,Z6668,Z2892,Z2892⟩⟩,⟨⟨Z668,Z3879,(R Z7534 u35 35),Z668⟩,⟨(R u32 Z1533 32),Z5174,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2242,Z5998,Z2242,Z2242⟩,⟨(R (R Z3157 u117 117) u121 121),Z6842,(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z992,Z4531,(R Z7697 u35 35),Z992⟩,⟨Z1749,Z5353,Z1749,Z1749⟩,⟨Z2401,(R (R Z6314 u13 13) u35 35),Z2401,Z2401⟩,⟨Z3335,(R Z7128 u35 35),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3614,(R Z7367 u35 35),(R u65 Z233 65)⟩,⟨(R u96 Z1232 96),Z4850,Z7800,(R u96 Z1232 96)⟩,⟨Z1991,Z5579,Z1991,Z1991⟩,⟨Z2774,(R Z6533 u35 35),Z2774,Z2774⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z3771,(R Z7461 u13 13),(R u74 (R Z506 u66 66) 74)⟩,⟨Z1409,Z5035,Z1409,Z1409⟩,⟨Z2164,Z5772,Z2164,Z2164⟩,⟨(R (R Z2997 u114 114) u121 121),Z6737,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨(R Z747 u13 13),Z4091,Z7556,(R Z747 u13 13)⟩,⟨(R u32 Z1580 32),Z5223,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2280 112),Z6120,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3208,Z6882,Z3208,Z3208⟩⟩,⟨⟨Z1022,Z4639,Z7714,Z1022⟩,⟨(R Z1840 u35 35),Z5391,(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u112 Z2433 112),(R Z6338 u13 13),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3399,Z7147,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u70 (R Z299 u66 66) 70),Z3658,(R Z7400 u13 13),(R u70 (R Z299 u66 66) 70)⟩,⟨(R Z1301 u81 81),Z4878,Z7827,(R Z1301 u81 81)⟩,⟨Z2021,Z5659,Z2021,Z2021⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6572 u35 35),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z554,Z3825,(R Z7479 u13 13),Z554⟩,⟨(R u96 Z1446 96),Z5069,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2183,Z5834,Z2183,Z2183⟩,⟨(R u115 Z3045 115),(R Z6786 u13 13),(R u115 Z3045 115),(R u115 Z3045 115)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4279,Z7596,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1633 32),Z5264,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2331,Z6164,Z2331,Z2331⟩,⟨Z3251,(R Z7076 u13 13),Z3251,Z3251⟩⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z4737,Z7743,(R u21 (R Z1063 u17 17) 21)⟩,⟨Z1866,Z5449,Z1866,Z1866⟩,⟨(R u112 Z2476 112),Z6370,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3460,(R Z7293 u13 13),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u6 6) u10 10),Z3514,Z7316,(R (R Z61 u6 6) u10 10)⟩,⟨(R u21 Z1151 21),Z4767,(R Z7770 u35 35),(R u21 Z1151 21)⟩,⟨Z1927,Z5534,Z1927,Z1927⟩,⟨(R u115 (R u113 Z2616 113) 115),Z6426,(R u115 (R u113 Z2616 113) 115),(R u115 (R u113 Z2616 113) 115)⟩⟩,⟨⟨(R Z377 u6 6),Z3703,(R Z7421 u13 13),(R Z377 u6 6)⟩,⟨Z1348,Z4930,Z1348,Z1348⟩,⟨(R u112 Z2064 112),Z5697,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2864,Z6624,Z2864,Z2864⟩⟩,⟨⟨Z646,Z3866,Z7518,Z646⟩,⟨Z1511,Z5137,Z1511,Z1511⟩,⟨Z2230,Z5871,Z2230,Z2230⟩,⟨Z3109,Z6816,Z3109,Z3109⟩⟩,⟨⟨Z936,Z4399,Z7623,Z936⟩,⟨(R u96 Z1657 96),Z5310,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2360 48),Z6286,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3321,Z7103,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3561,Z7354,(R (R Z189 u66 66) u67 67)⟩,⟨Z1201,Z4816,(R Z7786 u35 35),Z1201⟩,⟨Z1962,Z5563,Z1962,Z1962⟩,⟨Z2673,Z6504,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z450 65),Z3741,(R Z7449 u13 13),(R u65 Z450 65)⟩,⟨Z1380,Z4998,Z1380,Z1380⟩,⟨(R Z2131 u97 97),Z5743,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2962,Z6684,Z2962,Z2962⟩⟩,⟨⟨(R (R (R Z692 u6 6) u10 10) u13 13),Z3883,(R Z7538 u35 35),(R (R (R Z692 u6 6) u10 10) u13 13)⟩,⟨(R u96 Z1547 96),Z5188,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2249 48),Z6014,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3165,(R Z6850 u35 35),Z3165,Z3165⟩⟩,⟨⟨Z997,Z4547,(R Z7701 u35 35),Z997⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z5360,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2405 48),(R Z6318 u13 13),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3351,Z7133,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3618,Z7374,(R u70 Z277 70)⟩,⟨(R u96 Z1241 96),Z4855,Z7805,(R u96 Z1241 96)⟩,⟨Z2001,Z5583,Z2001,Z2001⟩,⟨(R (R Z2781 u114 114) u117 117),Z6538,(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3794,(R Z7465 u13 13),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1414 32),Z5046,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2168,Z5788,Z2168,Z2168⟩,⟨Z3006,Z6742,Z3006,Z3006⟩⟩,⟨⟨Z762,Z4159,(R Z7579 u35 35),Z762⟩,⟨(R u96 Z1600 96),Z5229,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2287 112),(R Z6136 u35 35),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3223,Z7058,Z3223,Z3223⟩⟩,⟨⟨Z1029,Z4671,Z7727,Z1029⟩,⟨Z1846,Z5397,Z1846,Z1846⟩,⟨(R u112 Z2437 112),(R Z6346 u13 13),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3430,Z7151,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z309,Z3666,(R Z7404 u13 13),Z309⟩,⟨(R (R Z1306 u81 81) u121 121),Z4887,Z7848,(R (R Z1306 u81 81) u121 121)⟩,⟨Z2025,Z5666,Z2025,Z2025⟩,⟨(R u115 Z2820 115),(R Z6580 u35 35),(R u115 Z2820 115),(R u115 Z2820 115)⟩⟩,⟨⟨(R Z562 u67 67),Z3829,(R Z7485 u13 13),(R Z562 u67 67)⟩,⟨(R u96 Z1456 96),Z5080,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2202,Z5839,Z2202,Z2202⟩,⟨Z3055,(R Z6792 u13 13),Z3055,Z3055⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4303,(R Z7600 u35 35),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1640 32),Z5271,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2336,Z6240,Z2336,Z2336⟩,⟨Z3258,(R Z7080 u13 13),Z3258,Z3258⟩⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z4743,Z7747,(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z1873,Z5463,Z1873,Z1873⟩,⟨(R u112 Z2480 112),Z6386,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3465,(R (R Z7298 u13 13) u35 35),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨Z155,Z3521,Z7324,Z155⟩,⟨(R u21 Z1160 21),Z4777,(R Z7774 u35 35),(R u21 Z1160 21)⟩,⟨(R Z1946 u6 6),Z5540,(R Z1946 u6 6),(R Z1946 u6 6)⟩,⟨Z2645,Z6433,Z2645,Z2645⟩⟩,⟨⟨(R u70 Z382 70),Z3708,(R Z7436 u13 13),(R u70 Z382 70)⟩,⟨(R u74 Z1353 74),Z4936,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2073 112),Z5704,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2869,Z6640,Z2869,Z2869⟩⟩,⟨⟨Z656,Z3870,Z7524,Z656⟩,⟨(R Z1516 u85 85),Z5151,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2234,Z5934,Z2234,Z2234⟩,⟨(R (R Z3130 u53 53) u57 57),Z6832,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4415,Z7689,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5332,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2364 48),(R Z6294 u13 13),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3325,(R Z7119 u35 35),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z194,Z3572,Z7358,Z194⟩,⟨(R u32 Z1210 32),Z4821,(R Z7791 u35 35),(R u32 Z1210 32)⟩,⟨(R u70 Z1968 70),Z5568,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨Z2748,Z6510,Z2748,Z2748⟩⟩,⟨⟨(R u74 Z489 74),Z3760,(R (R Z7453 u13 13) u35 35),(R u74 Z489 74)⟩,⟨Z1389,Z5010,Z1389,Z1389⟩,⟨Z2136,Z5748,Z2136,Z2136⟩,⟨(R (R Z2970 u50 50) u57 57),Z6696,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u74 (R u70 Z702 70) 74),Z3983,Z7542,(R u74 (R u70 Z702 70) 74)⟩,⟨(R u96 Z1560 96),Z5194,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2259 48),Z6108,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3180,(R Z6854 u35 35),Z3180,Z3180⟩⟩,⟨⟨Z1009,Z4579,Z7706,Z1009⟩,⟨(R u115 Z1799 115),Z5372,(R u115 Z1799 115),(R u115 Z1799 115)⟩,⟨(R u48 Z2409 48),(R Z6322 u13 13),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3384,(R Z7138 u35 35),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u70 Z287 70),Z3635,Z7378,(R u70 Z287 70)⟩,⟨(R u96 Z1247 96),Z4861,Z7816,(R u96 Z1247 96)⟩,⟨Z2006,Z5607,Z2006,Z2006⟩,⟨(R Z2786 u114 114),Z6552,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z522,Z3813,(R Z7470 u13 13),Z522⟩,⟨(R u32 Z1424 32),Z5053,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u74 Z2172 74),Z5813,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z6770 u35 35),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z771,Z4231,Z7584,Z771⟩,⟨(R u96 Z1604 96),Z5248,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2312,Z6146,Z2312,Z2312⟩,⟨Z3229,Z7066,Z3229,Z3229⟩⟩,⟨⟨Z1037,Z4715,(R Z7735 u35 35),Z1037⟩,⟨Z1852,Z5404,Z1852,Z1852⟩,⟨(R u48 Z2462 48),Z6357,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3436,Z7155,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z3672,(R Z7408 u13 13),(R Z323 u3 3)⟩,⟨Z1316,Z4897,Z1316,Z1316⟩,⟨(R u48 Z2032 48),Z5679,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u115 Z2830 115),(R Z6590 u35 35),(R u115 Z2830 115),(R u115 Z2830 115)⟩⟩,⟨⟨Z574,Z3842,Z7491,Z574⟩,⟨(R u21 Z1471 21),Z5101,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R Z2214 u35 35),Z5849,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨Z3075,(R Z6797 u35 35),Z3075,Z3075⟩⟩,⟨⟨Z895,Z4339,(R Z7604 u35 35),Z895⟩,⟨(R u96 Z1645 96),Z5288,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2340,Z6252,Z2340,Z2340⟩,⟨Z3264,(R Z7086 u35 35),Z3264,Z3264⟩⟩,⟨⟨(R u21 Z1104 21),Z4753,Z7751,(R u21 Z1104 21)⟩,⟨(R Z1897 u53 53),Z5502,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u112 Z2484 112),Z6407,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3493,(R Z7302 u13 13),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3501,Z7307,(R u1 Z14 1)⟩,⟨(R u70 Z1138 70),Z4760,Z7758,(R u70 Z1138 70)⟩,⟨(R (R Z1918 u97 97) u117 117),Z5524,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u115 (R u113 Z2603 113) 115),(R Z6415 u35 35),(R u115 (R u113 Z2603 113) 115),(R u115 (R u113 Z2603 113) 115)⟩⟩,⟨⟨(R Z348 u67 67),Z3683,(R (R Z7414 u13 13) u35 35),(R Z348 u67 67)⟩,⟨(R u74 Z1336 74),Z4907,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u48 Z2044 48),Z5687,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2840,(R Z6600 u35 35),Z2840,Z2840⟩⟩,⟨⟨(R u74 Z594 74),Z3855,Z7497,(R u74 Z594 74)⟩,⟨(R Z1489 u13 13),Z5113,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨Z2223,Z5863,Z2223,Z2223⟩,⟨Z3092,Z6805,Z3092,Z3092⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4367,Z7610,(R (R Z907 u17 17) u50 50)⟩,⟨(R u96 Z1650 96),Z5299,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2345,Z6262,Z2345,Z2345⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7091,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3531,(R Z7344 u35 35),(R Z164 u3 3)⟩,⟨Z1193,Z4789,(R Z7779 u35 35),Z1193⟩,⟨Z1953,Z5548,Z1953,Z1953⟩,⟨(R (R Z2650 u50 50) u51 51),Z6440,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3716,(R Z7442 u13 13),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1370,Z4951,Z1370,Z1370⟩,⟨(R (R Z2107 u9 9) u57 57),Z5723,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z2888,Z6664,Z2888,Z2888⟩⟩,⟨⟨Z665,Z3876,(R Z7531 u35 35),Z665⟩,⟨(R u32 Z1523 32),Z5166,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2239,Z5990,Z2239,Z2239⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z6839 u35 35),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨(R u115 Z980 115),Z4511,Z7694,(R u115 Z980 115)⟩,⟨(R Z1735 u50 50),Z5338,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u112 Z2385 112),(R Z6310 u13 13),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3331,Z7124,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3595,(R Z7364 u35 35),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u32 Z1219 32),Z4843,Z7797,(R u32 Z1219 32)⟩,⟨Z1980,Z5575,Z1980,Z1980⟩,⟨(R (R Z2756 u50 50) u53 53),Z6520,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨(R u74 Z498 74),Z3765,(R (R Z7458 u13 13) u35 35),(R u74 Z498 74)⟩,⟨Z1406,Z5028,Z1406,Z1406⟩,⟨(R Z2158 u10 10),Z5760,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R (R Z2993 u114 114) u121 121),Z6712,(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z741,Z4047,Z7548,Z741⟩,⟨(R u32 Z1577 32),Z5202,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2274 112),Z6114,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3190,Z6867,Z3190,Z3190⟩⟩,⟨⟨Z1017,Z4627,Z7711,Z1017⟩,⟨Z1834,Z5381,Z1834,Z1834⟩,⟨(R u112 Z2430 112),(R Z6332 u13 13),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3394,(R Z7143 u35 35),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u70 (R Z295 u66 66) 70),Z3653,Z7391,(R u70 (R Z295 u66 66) 70)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4874,Z7821,(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2017,Z5655,Z2017,Z2017⟩,⟨Z2807,Z6567,Z2807,Z2807⟩⟩,⟨⟨Z542,Z3821,(R Z7476 u13 13),Z542⟩,⟨(R u96 Z1440 96),Z5066,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u74 Z2180 74),Z5827,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u115 Z3033 115),(R Z6783 u13 13),(R u115 Z3033 115),(R u115 Z3033 115)⟩⟩,⟨⟨Z777,Z4259,Z7591,Z777⟩,⟨(R u32 Z1627 32),Z5257,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2327,Z6156,Z2327,Z2327⟩,⟨Z3248,(R Z7072 u13 13),Z3248,Z3248⟩⟩,⟨⟨(R u21 Z1044 21),Z4733,(R Z7740 u35 35),(R u21 Z1044 21)⟩,⟨Z1860,Z5417,Z1860,Z1860⟩,⟨(R u112 Z2473 112),(R Z6365 u35 35),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3454,Z7167,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3509,Z7313,(R u1 Z38 1)⟩,⟨(R Z1143 u85 85),Z4764,Z7765,(R Z1143 u85 85)⟩,⟨(R (R Z1923 u97 97) u117 117),Z5529,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u115 (R u113 Z2613 113) 115),Z6422,(R u115 (R u113 Z2613 113) 115),(R u115 (R u113 Z2613 113) 115)⟩⟩,⟨⟨Z353,Z3697,(R Z7418 u13 13),Z353⟩,⟨Z1342,Z4921,Z1342,Z1342⟩,⟨(R u48 Z2050 48),Z5694,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2846,Z6616,Z2846,Z2846⟩⟩,⟨⟨(R u74 Z606 74),Z3860,Z7515,(R u74 Z606 74)⟩,⟨Z1504,Z5132,Z1504,Z1504⟩,⟨Z2227,Z5867,Z2227,Z2227⟩,⟨Z3104,Z6811,Z3104,Z3104⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z4387,Z7615,(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1654 96),Z5306,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2351 48),Z6278,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3317,Z7099,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z186,Z3557,Z7348,Z186⟩,⟨(R Z1198 u85 85),Z4807,(R Z7783 u35 35),(R Z1198 u85 85)⟩,⟨Z1958,Z5560,Z1958,Z1958⟩,⟨(R u115 Z2662 115),Z6494,(R u115 Z2662 115),(R u115 Z2662 115)⟩⟩,⟨⟨(R u65 Z446 65),Z3733,(R Z7446 u13 13),(R u65 Z446 65)⟩,⟨Z1376,Z4975,Z1376,Z1376⟩,⟨Z2113,Z5730,Z2113,Z2113⟩,⟨Z2946,Z6672,Z2946,Z2946⟩⟩,⟨⟨Z669,Z3880,(R Z7535 u35 35),Z669⟩,⟨(R u32 Z1534 32),Z5177,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2243 48),Z6006,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3158,Z6844,Z3158,Z3158⟩⟩,⟨⟨Z993,Z4535,(R Z7698 u35 35),Z993⟩,⟨(R (R Z1759 u97 97) u114 114),Z5356,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u48 Z2402 48),(R (R Z6315 u13 13) u35 35),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3337,Z7129,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3615,(R Z7368 u35 35),(R u65 Z238 65)⟩,⟨(R u96 Z1235 96),Z4851,Z7801,(R u96 Z1235 96)⟩,⟨Z1993,Z5580,Z1993,Z1993⟩,⟨Z2775,(R Z6534 u35 35),Z2775,Z2775⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z3773,(R Z7462 u13 13),(R u74 (R Z507 u66 66) 74)⟩,⟨Z1410,Z5036,Z1410,Z1410⟩,⟨Z2165,Z5784,Z2165,Z2165⟩,⟨(R Z2998 u114 114),(R Z6739 u35 35),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z748 u13 13),Z4119,Z7562,(R Z748 u13 13)⟩,⟨(R u32 Z1581 32),Z5224,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2281 112),Z6126,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3210,(R Z7053 u13 13),Z3210,Z3210⟩⟩,⟨⟨Z1025,Z4643,Z7717,Z1025⟩,⟨(R Z1841 u35 35),Z5393,(R Z1841 u35 35),(R Z1841 u35 35)⟩,⟨(R u112 Z2434 112),(R Z6340 u13 13),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3424,Z7148,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z300,Z3660,(R Z7401 u13 13),Z300⟩,⟨(R (R Z1302 u81 81) u121 121),Z4881,Z7834,(R (R Z1302 u81 81) u121 121)⟩,⟨Z2022,Z5660,Z2022,Z2022⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z6574 u35 35),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z557,Z3826,(R Z7482 u13 13),Z557⟩,⟨(R u96 Z1450 96),Z5071,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2189,Z5836,Z2189,Z2189⟩,⟨(R Z3048 u121 121),(R Z6787 u13 13),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4283,(R Z7597 u35 35),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1636 32),Z5266,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2332,Z6168,Z2332,Z2332⟩,⟨Z3252,(R Z7077 u13 13),Z3252,Z3252⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z4739,Z7744,(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1869,Z5453,Z1869,Z1869⟩,⟨(R u112 Z2477 112),Z6377,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3462,(R Z7294 u13 13),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3515,Z7319,Z141⟩,⟨(R u21 Z1152 21),Z4768,(R Z7771 u35 35),(R u21 Z1152 21)⟩,⟨Z1930,Z5537,Z1930,Z1930⟩,⟨(R u115 (R u113 Z2617 113) 115),Z6427,(R u115 (R u113 Z2617 113) 115),(R u115 (R u113 Z2617 113) 115)⟩⟩,⟨⟨Z378,Z3704,(R Z7422 u13 13),Z378⟩,⟨(R u74 Z1350 74),Z4931,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2067 112),Z5700,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2865,Z6628,Z2865,Z2865⟩⟩,⟨⟨Z650,Z3867,Z7521,Z650⟩,⟨(R Z1513 u85 85),Z5143,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2231,Z5872,Z2231,Z2231⟩,⟨Z3115,Z6829,Z3115,Z3115⟩⟩,⟨⟨Z941,Z4403,Z7627,Z941⟩,⟨(R u96 Z1658 96),Z5312,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2361 48),Z6288,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3322,Z7105,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3563,Z7355,(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1203 32),Z4818,(R Z7787 u35 35),(R u32 Z1203 32)⟩,⟨(R u70 Z1963 70),Z5564,(R u70 Z1963 70),(R u70 Z1963 70)⟩,⟨Z2674,Z6505,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z452 65),Z3756,(R Z7450 u13 13),(R u65 Z452 65)⟩,⟨Z1381,Z4999,Z1381,Z1381⟩,⟨(R (R Z2133 u97 97) u121 121),Z5744,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z2965,Z6688,Z2965,Z2965⟩⟩,⟨⟨(R (R (R Z693 u6 6) u10 10) u13 13),Z3884,Z7539,(R (R (R Z693 u6 6) u10 10) u13 13)⟩,⟨(R u96 Z1549 96),Z5189,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2253 48),Z6020,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3166,(R Z6851 u35 35),Z3166,Z3166⟩⟩,⟨⟨Z999,Z4551,(R Z7703 u35 35),Z999⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z5361,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u48 Z2406 48),(R Z6319 u13 13),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3352,Z7135,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u70 Z281 70),Z3619,Z7375,(R u70 Z281 70)⟩,⟨(R u96 Z1242 96),Z4857,Z7807,(R u96 Z1242 96)⟩,⟨(R Z2002 u35 35),Z5585,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨(R (R Z2782 u114 114) u117 117),Z6541,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩⟩,⟨⟨Z512,Z3799,(R Z7466 u13 13),Z512⟩,⟨(R u32 Z1418 32),Z5049,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u74 Z2169 74),Z5796,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3009,Z6743,Z3009,Z3009⟩⟩,⟨⟨Z764,Z4199,Z7580,Z764⟩,⟨(R u96 Z1601 96),Z5230,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2295,Z6138,Z2295,Z2295⟩,⟨Z3225,(R Z7059 u35 35),Z3225,Z3225⟩⟩,⟨⟨Z1030,Z4695,Z7731,Z1030⟩,⟨Z1847,Z5399,Z1847,Z1847⟩,⟨(R u48 Z2456 48),(R Z6348 u13 13),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3432,Z7152,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z310,Z3668,(R Z7405 u13 13),Z310⟩,⟨Z1307,Z4888,Z1307,Z1307⟩,⟨Z2027,Z5668,Z2027,Z2027⟩,⟨Z2821,(R Z6584 u35 35),Z2821,Z2821⟩⟩,⟨⟨(R Z563 u67 67),Z3830,(R Z7486 u13 13),(R Z563 u67 67)⟩,⟨(R u96 Z1457 96),Z5081,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2205,Z5840,Z2205,Z2205⟩,⟨Z3056,Z6793,Z3056,Z3056⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4311,(R Z7601 u35 35),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1642 32),Z5273,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2337,Z6242,Z2337,Z2337⟩,⟨Z3260,(R Z7081 u13 13),Z3260,Z3260⟩⟩,⟨⟨Z1095,Z4744,Z7748,Z1095⟩,⟨Z1880,Z5476,Z1880,Z1880⟩,⟨(R u112 Z2481 112),Z6388,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3467,(R Z7299 u13 13),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3522,Z7325,Z158⟩,⟨(R u21 Z1161 21),Z4779,(R Z7775 u35 35),(R u21 Z1161 21)⟩,⟨(R Z1947 u6 6),Z5541,(R Z1947 u6 6),(R Z1947 u6 6)⟩,⟨Z2646,Z6434,Z2646,Z2646⟩⟩,⟨⟨(R u70 Z391 70),Z3710,(R Z7437 u13 13),(R u70 Z391 70)⟩,⟨Z1355,Z4940,Z1355,Z1355⟩,⟨(R u112 Z2074 112),Z5706,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2870,Z6648,Z2870,Z2870⟩⟩,⟨⟨Z657,Z3872,Z7525,Z657⟩,⟨(R Z1517 u85 85),Z5153,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2235,Z5958,Z2235,Z2235⟩,⟨(R (R Z3131 u53 53) u57 57),Z6833,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4419,Z7690,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1712,Z5333,Z1712,Z1712⟩,⟨(R u112 Z2375 112),(R Z6298 u13 13),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3326,Z7120,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3575,Z7360,(R u21 (R u1 Z206 1) 21)⟩,⟨(R u32 Z1212 32),Z4822,(R Z7792 u35 35),(R u32 Z1212 32)⟩,⟨(R u70 Z1969 70),Z5570,(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨Z2749,Z6512,Z2749,Z2749⟩⟩,⟨⟨(R u74 Z491 74),Z3761,(R (R Z7454 u13 13) u35 35),(R u74 Z491 74)⟩,⟨Z1397,Z5011,Z1397,Z1397⟩,⟨Z2138,Z5749,Z2138,Z2138⟩,⟨(R (R Z2971 u50 50) u57 57),Z6700,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u70 Z706 70),Z3987,Z7543,(R u70 Z706 70)⟩,⟨Z1572,Z5196,Z1572,Z1572⟩,⟨(R u48 Z2260 48),(R Z6109 u13 13),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3181,(R Z6855 u35 35),Z3181,Z3181⟩⟩,⟨⟨Z1010,Z4587,Z7707,Z1010⟩,⟨(R u115 Z1808 115),Z5374,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨(R u48 Z2410 48),(R Z6324 u13 13),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3385,(R Z7139 u35 35),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u70 Z288 70),Z3637,Z7379,(R u70 Z288 70)⟩,⟨Z1254,Z4862,Z7817,Z1254⟩,⟨Z2007,Z5624,Z2007,Z2007⟩,⟨Z2787,Z6553,Z2787,Z2787⟩⟩,⟨⟨Z531,Z3816,(R Z7472 u13 13),Z531⟩,⟨(R u32 Z1426 32),Z5056,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2176,Z5815,Z2176,Z2176⟩,⟨(R (R Z3023 u51 51) u57 57),Z6771,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z772,Z4239,Z7585,Z772⟩,⟨(R u96 Z1605 96),Z5251,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2316,Z6148,Z2316,Z2316⟩,⟨Z3232,Z7067,Z3232,Z3232⟩⟩,⟨⟨Z1038,Z4719,(R Z7736 u35 35),Z1038⟩,⟨Z1853,Z5406,Z1853,Z1853⟩,⟨(R u48 Z2465 48),Z6359,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3437,Z7157,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z3675,(R Z7409 u13 13),(R Z326 u3 3)⟩,⟨Z1322,Z4899,Z1322,Z1322⟩,⟨(R u48 Z2035 48),Z5680,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u115 Z2831 115),(R Z6593 u35 35),(R u115 Z2831 115),(R u115 Z2831 115)⟩⟩,⟨⟨(R Z588 u10 10),Z3847,(R Z7492 u35 35),(R Z588 u10 10)⟩,⟨(R u21 Z1475 21),Z5104,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R Z2215 u35 35),Z5852,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z3077,Z6798,Z3077,Z3077⟩⟩,⟨⟨Z897,Z4351,Z7605,Z897⟩,⟨(R u96 Z1646 96),Z5291,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2341,Z6254,Z2341,Z2341⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7087,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z1121 u6 6),Z4755,Z7752,(R Z1121 u6 6)⟩,⟨Z1899,Z5505,Z1899,Z1899⟩,⟨(R u112 Z2485 112),Z6408,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3495,(R Z7303 u13 13),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),Z3503,Z7309,(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17)⟩,⟨Z1139,Z4761,Z7760,Z1139⟩,⟨(R Z1919 u97 97),Z5525,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u115 (R u113 Z2604 113) 115),(R Z6416 u35 35),(R u115 (R u113 Z2604 113) 115),(R u115 (R u113 Z2604 113) 115)⟩⟩,⟨⟨(R Z349 u67 67),Z3684,(R Z7415 u13 13),(R Z349 u67 67)⟩,⟨Z1338,Z4913,Z1338,Z1338⟩,⟨(R u48 Z2045 48),Z5689,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2841,Z6602,Z2841,Z2841⟩⟩,⟨⟨(R u74 Z595 74),Z3856,Z7512,(R u74 Z595 74)⟩,⟨Z1498,Z5114,Z1498,Z1498⟩,⟨Z2224,Z5864,Z2224,Z2224⟩,⟨Z3099,Z6807,Z3099,Z3099⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4375,Z7611,(R (R Z908 u17 17) u50 50)⟩,⟨(R u96 Z1651 96),Z5302,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2348,Z6264,Z2348,Z2348⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7096,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3533,Z7345,(R Z165 u3 3)⟩,⟨(R Z1195 u85 85),Z4791,(R Z7780 u35 35),(R Z1195 u85 85)⟩,⟨(R u70 Z1954 70),Z5549,(R u70 Z1954 70),(R u70 Z1954 70)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6444,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z3719,(R Z7443 u13 13),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1373,Z4971,Z1373,Z1373⟩,⟨(R (R Z2108 u9 9) u57 57),Z5724,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z2890,Z6665,Z2890,Z2890⟩⟩,⟨⟨Z666,Z3877,(R Z7532 u35 35),Z666⟩,⟨(R u32 Z1531 32),Z5168,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2240,(R Z5994 u35 35),Z2240,Z2240⟩,⟨(R Z3155 u117 117),Z6840,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4523,Z7695,(R (R Z983 u67 67) u81 81)⟩,⟨(R Z1736 u50 50),Z5339,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u112 Z2386 112),(R Z6312 u13 13),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3333,Z7126,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3596,(R Z7365 u35 35),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u32 Z1221 32),Z4847,Z7798,(R u32 Z1221 32)⟩,⟨Z1981,Z5576,Z1981,Z1981⟩,⟨(R (R Z2757 u50 50) u53 53),Z6528,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨(R u74 Z501 74),Z3767,(R (R Z7459 u13 13) u35 35),(R u74 Z501 74)⟩,⟨Z1407,Z5032,Z1407,Z1407⟩,⟨(R Z2159 u10 10),Z5766,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z6733 u13 13),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z742,Z4067,Z7549,Z742⟩,⟨(R u32 Z1578 32),Z5204,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2275 112),Z6116,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3205,Z6874,Z3205,Z3205⟩⟩,⟨⟨Z1018,Z4631,Z7712,Z1018⟩,⟨Z1838,Z5389,Z1838,Z1838⟩,⟨(R u112 Z2431 112),(R Z6334 u13 13),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3395,(R Z7144 u35 35),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u70 (R Z296 u66 66) 70),Z3654,Z7396,(R u70 (R Z296 u66 66) 70)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4875,Z7822,(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2018,Z5657,Z2018,Z2018⟩,⟨(R (R Z2808 u51 51) u53 53),Z6568,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z545,Z3823,(R Z7477 u13 13),Z545⟩,⟨(R u96 Z1444 96),Z5067,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2181 74),Z5830,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R u115 Z3042 115),(R (R Z6784 u13 13) u35 35),(R u115 Z3042 115),(R u115 Z3042 115)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4267,Z7593,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1630 32),Z5260,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2329,Z6160,Z2329,Z2329⟩,⟨Z3249,(R (R Z7073 u13 13) u35 35),Z3249,Z3249⟩⟩,⟨⟨(R u21 Z1045 21),Z4734,Z7741,(R u21 Z1045 21)⟩,⟨Z1864,Z5438,Z1864,Z1864⟩,⟨(R u112 Z2474 112),(R Z6366 u35 35),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3455,Z7168,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3510,Z7314,(R u1 Z39 1)⟩,⟨Z1148,Z4765,Z7768,Z1148⟩,⟨Z1924,Z5531,Z1924,Z1924⟩,⟨(R u115 (R u113 Z2614 113) 115),Z6424,(R u115 (R u113 Z2614 113) 115),(R u115 (R u113 Z2614 113) 115)⟩⟩,⟨⟨Z360,Z3699,(R Z7419 u13 13),Z360⟩,⟨(R u74 Z1343 74),Z4923,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u112 Z2058 112),Z5695,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2852,Z6618,Z2852,Z2852⟩⟩,⟨⟨Z616,Z3861,Z7516,Z616⟩,⟨Z1505,Z5134,Z1505,Z1505⟩,⟨Z2228,Z5868,Z2228,Z2228⟩,⟨Z3105,Z6812,Z3105,Z3105⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z4391,Z7616,(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u96 Z1655 96),Z5308,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2352 48),Z6280,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3318,Z7100,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z187,Z3559,Z7349,Z187⟩,⟨Z1199,Z4808,(R Z7784 u35 35),Z1199⟩,⟨(R u70 Z1959 70),Z5561,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u115 Z2663 115),(R Z6498 u35 35),(R u115 Z2663 115),(R u115 Z2663 115)⟩⟩,⟨⟨(R u65 Z447 65),Z3735,(R Z7447 u13 13),(R u65 Z447 65)⟩,⟨Z1377,Z4994,Z1377,Z1377⟩,⟨Z2122,Z5731,Z2122,Z2122⟩,⟨Z2958,Z6676,Z2958,Z2958⟩⟩,⟨⟨Z670,Z3881,(R Z7536 u35 35),Z670⟩,⟨(R u32 Z1535 32),Z5183,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2247 48),Z6008,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3163,(R Z6848 u35 35),Z3163,Z3163⟩⟩,⟨⟨Z995,Z4539,(R Z7699 u35 35),Z995⟩,⟨(R (R Z1760 u66 66) u97 97),Z5357,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2403 48),(R (R Z6316 u13 13) u35 35),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3339,Z7130,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3616,(R Z7369 u35 35),(R u70 Z275 70)⟩,⟨(R u96 Z1236 96),Z4852,Z7802,(R u96 Z1236 96)⟩,⟨(R Z1998 u35 35),Z5581,(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨Z2776,(R Z6535 u35 35),Z2776,Z2776⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z3774,(R Z7463 u13 13),(R u74 (R Z509 u66 66) 74)⟩,⟨Z1411,Z5041,Z1411,Z1411⟩,⟨(R u74 Z2166 74),Z5785,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2999,Z6740,Z2999,Z2999⟩⟩,⟨⟨Z749,Z4135,Z7563,Z749⟩,⟨(R u32 Z1582 32),Z5225,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2285 112),Z6128,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3211,Z7055,Z3211,Z3211⟩⟩,⟨⟨Z1027,Z4647,Z7718,Z1027⟩,⟨(R Z1843 u35 35),Z5395,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u112 Z2435 112),(R Z6342 u13 13),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3427,Z7149,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z302,Z3663,(R (R Z7402 u13 13) u35 35),Z302⟩,⟨(R (R Z1304 u81 81) u121 121),Z4883,Z7836,(R (R Z1304 u81 81) u121 121)⟩,⟨Z2023,Z5661,Z2023,Z2023⟩,⟨(R u115 Z2818 115),(R Z6576 u35 35),(R u115 Z2818 115),(R u115 Z2818 115)⟩⟩,⟨⟨(R Z559 u67 67),Z3827,(R Z7483 u13 13),(R Z559 u67 67)⟩,⟨(R u96 Z1451 96),Z5072,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2192,Z5837,Z2192,Z2192⟩,⟨Z3052,(R Z6789 u13 13),Z3052,Z3052⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4291,(R Z7598 u35 35),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1638 32),Z5267,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2333,(R Z6234 u13 13),Z2333,Z2333⟩,⟨Z3253,(R Z7078 u13 13),Z3253,Z3253⟩⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4740,Z7745,(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1870,Z5455,Z1870,Z1870⟩,⟨(R u112 Z2478 112),Z6380,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3463,(R Z7296 u13 13),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨Z152,Z3517,Z7321,Z152⟩,⟨Z1155,Z4773,(R Z7772 u35 35),Z1155⟩,⟨Z1932,Z5538,Z1932,Z1932⟩,⟨(R u115 Z2626 115),Z6428,(R u115 Z2626 115),(R u115 Z2626 115)⟩⟩,⟨⟨(R Z379 u6 6),Z3706,(R Z7434 u13 13),(R Z379 u6 6)⟩,⟨Z1351,Z4933,Z1351,Z1351⟩,⟨(R u112 Z2070 112),Z5701,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2866,Z6632,Z2866,Z2866⟩⟩,⟨⟨Z652,Z3868,(R Z7522 u35 35),Z652⟩,⟨(R Z1514 u85 85),Z5146,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2232,(R Z5895 u13 13),Z2232,Z2232⟩,⟨Z3121,(R Z6830 u35 35),Z3121,Z3121⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4407,Z7628,(R (R Z958 u17 17) u51 51)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5328,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2362 48),Z6292,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3323,Z7106,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3564,Z7356,(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1206 32),Z4819,(R Z7789 u35 35),(R u32 Z1206 32)⟩,⟨(R u70 Z1966 70),Z5565,(R u70 Z1966 70),(R u70 Z1966 70)⟩,⟨(R Z2680 u114 114),Z6506,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨(R u74 Z486 74),Z3758,(R Z7451 u13 13),(R u74 Z486 74)⟩,⟨Z1382,Z5001,Z1382,Z1382⟩,⟨(R (R Z2134 u97 97) u121 121),Z5745,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨(R (R Z2967 u50 50) u57 57),Z6692,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z695 u6 6) u13 13),Z3885,Z7540,(R (R Z695 u6 6) u13 13)⟩,⟨(R u96 Z1556 96),Z5191,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2254 48),Z6024,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3176,(R Z6852 u35 35),Z3176,Z3176⟩⟩,⟨⟨Z1002,Z4559,(R Z7704 u35 35),Z1002⟩,⟨Z1796,Z5362,Z1796,Z1796⟩,⟨(R u48 Z2407 48),(R Z6320 u13 13),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3357,Z7136,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u70 Z282 70),Z3620,Z7376,(R u70 Z282 70)⟩,⟨(R u96 Z1244 96),Z4858,Z7809,(R u96 Z1244 96)⟩,⟨(R Z2003 u35 35),Z5586,(R Z2003 u35 35),(R Z2003 u35 35)⟩,⟨(R (R Z2783 u114 114) u117 117),Z6543,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩⟩,⟨⟨Z518,Z3800,(R Z7468 u13 13),Z518⟩,⟨(R u32 Z1419 32),Z5050,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2170,Z5801,Z2170,Z2170⟩,⟨Z3018,Z6747,Z3018,Z3018⟩⟩,⟨⟨Z767,Z4211,Z7581,Z767⟩,⟨(R u96 Z1602 96),Z5231,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2300,Z6140,Z2300,Z2300⟩,⟨Z3226,Z7060,Z3226,Z3226⟩⟩,⟨⟨Z1031,Z4707,(R Z7733 u35 35),Z1031⟩,⟨Z1848,Z5401,Z1848,Z1848⟩,⟨(R u48 Z2457 48),Z6349,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3433,Z7153,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z314,Z3670,(R Z7406 u13 13),Z314⟩,⟨Z1309,Z4894,Z1309,Z1309⟩,⟨Z2028,Z5669,Z2028,Z2028⟩,⟨Z2822,(R Z6586 u35 35),Z2822,Z2822⟩⟩,⟨⟨(R Z564 u67 67),Z3831,(R Z7487 u13 13),(R Z564 u67 67)⟩,⟨(R u96 Z1458 96),Z5086,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2211 u35 35),Z5841,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z3060,Z6795,Z3060,Z3060⟩⟩,⟨⟨Z883,Z4315,(R Z7602 u35 35),Z883⟩,⟨(R u96 Z1643 96),Z5284,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2338,Z6244,Z2338,Z2338⟩,⟨Z3261,Z7082,Z3261,Z3261⟩⟩,⟨⟨(R u21 Z1099 21),Z4746,Z7749,(R u21 Z1099 21)⟩,⟨(R Z1894 u53 53),Z5480,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u112 Z2482 112),Z6392,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3488,(R Z7300 u13 13),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3524,Z7326,Z159⟩,⟨(R u21 Z1163 21),Z4780,(R Z7776 u35 35),(R u21 Z1163 21)⟩,⟨(R Z1948 u6 6),Z5543,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨Z2647,Z6435,Z2647,Z2647⟩⟩,⟨⟨(R u70 Z392 70),Z3712,(R Z7438 u13 13),(R u70 Z392 70)⟩,⟨Z1360,Z4946,Z1360,Z1360⟩,⟨(R u112 Z2076 112),Z5707,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2878,Z6656,Z2878,Z2878⟩⟩,⟨⟨Z659,Z3873,Z7526,Z659⟩,⟨(R Z1518 u85 85),Z5156,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2236,(R Z5970 u13 13),Z2236,Z2236⟩,⟨Z3134,Z6834,Z3134,Z3134⟩⟩,⟨⟨Z967,Z4471,Z7691,Z967⟩,⟨Z1723,Z5334,Z1723,Z1723⟩,⟨(R u112 Z2376 112),(R Z6300 u13 13),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3327,Z7121,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3589,Z7361,(R u1 Z207 1)⟩,⟨(R u32 Z1215 32),Z4824,(R Z7794 u35 35),(R u32 Z1215 32)⟩,⟨(R u70 Z1970 70),Z5571,(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨Z2750,Z6516,Z2750,Z2750⟩⟩,⟨⟨(R u74 Z492 74),Z3762,(R (R Z7455 u13 13) u35 35),(R u74 Z492 74)⟩,⟨Z1398,Z5014,Z1398,Z1398⟩,⟨Z2141,Z5750,Z2141,Z2141⟩,⟨Z2984,Z6704,Z2984,Z2984⟩⟩,⟨⟨(R u74 (R u70 Z714 70) 74),Z3991,Z7545,(R u74 (R u70 Z714 70) 74)⟩,⟨(R u32 Z1574 32),Z5198,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2261 48),(R Z6110 u13 13),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3182,Z6856,Z3182,Z3182⟩⟩,⟨⟨Z1014,Z4603,Z7708,Z1014⟩,⟨(R (R Z1813 u67 67) u97 97),Z5376,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u48 Z2411 48),(R Z6326 u13 13),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3388,(R Z7140 u35 35),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u70 Z289 70),Z3639,Z7380,(R u70 Z289 70)⟩,⟨Z1255,Z4864,Z7818,Z1255⟩,⟨Z2010,Z5649,Z2010,Z2010⟩,⟨Z2795,Z6560,Z2795,Z2795⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3817,(R Z7473 u13 13),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1430 32),Z5059,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u74 Z2177 74),Z5816,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6777,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z773,Z4247,(R Z7588 u35 35),Z773⟩,⟨(R u96 Z1606 96),Z5254,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R Z2318 u13 13),Z6150,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3234,(R Z7068 u13 13),Z3234,Z3234⟩⟩,⟨⟨Z1039,Z4723,(R Z7737 u35 35),Z1039⟩,⟨Z1854,Z5407,Z1854,Z1854⟩,⟨(R u48 Z2469 48),Z6361,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3439,Z7158,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z328,Z3677,(R Z7410 u13 13),Z328⟩,⟨(R Z1330 u10 10),Z4900,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2038 48),Z5681,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u115 Z2832 115),(R Z6594 u35 35),(R u115 Z2832 115),(R u115 Z2832 115)⟩⟩,⟨⟨Z590,Z3852,Z7493,Z590⟩,⟨(R u21 Z1477 21),Z5108,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2217,Z5853,Z2217,Z2217⟩,⟨Z3078,Z6799,Z3078,Z3078⟩⟩,⟨⟨Z900,Z4355,Z7606,Z900⟩,⟨(R u96 Z1647 96),Z5292,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2342,Z6256,Z2342,Z2342⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7088,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u70 Z1133 70),Z4756,Z7753,(R u70 Z1133 70)⟩,⟨Z1901,Z5507,Z1901,Z1901⟩,⟨(R u112 Z2487 112),Z6409,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3496,(R Z7304 u13 13),Z3496,Z3496⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37128 ok37128)
