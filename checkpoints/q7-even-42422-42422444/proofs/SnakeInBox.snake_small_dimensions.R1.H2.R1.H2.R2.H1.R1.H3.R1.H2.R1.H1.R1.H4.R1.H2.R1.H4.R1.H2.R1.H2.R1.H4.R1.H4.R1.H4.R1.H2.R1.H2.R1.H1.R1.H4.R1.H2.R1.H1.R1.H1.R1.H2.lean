import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s38408 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3506559) (lf 1106053) (lf 1106053)) (node (lf 3288703019) (lf 9298276008120105762874) (lf 3288703019) (lf 3288703019)) (node (lf 112713566560397) (lf 9076437670186895654920) (lf 112713566560397) (lf 112713566560397)) (node (lf 13724918087124272185396) (lf 137452107808836) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 95118293049483) (lf 5829873772398985314328) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702859460773) (lf 17248092168) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704470319301) (lf 9076897037348888281096) (lf 134704470319301) (lf 134704470319301)) (node (lf 13946297033705831219258) (lf 1126027460527210600) (lf 13946297033705831219258) (lf 13946297033705831219258))) (node (node (lf 450585) (lf 9298239963929923944478) (lf 450585) (lf 450585)) (node (lf 12819292335) (lf 13154656324) (lf 12819292335) (lf 12819292335)) (node (lf 16980353243) (lf 945864782794768396) (lf 16980353243) (lf 16980353243)) (node (lf 3211535) (lf 8560199068592405823526) (lf 3211535) (lf 3211535))) (node (node (lf 125905692598437) (lf 8855364991469339918380) (lf 125905692598437) (lf 125905692598437)) (node (lf 963880284776317062) (lf 111061479538730) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1621361844068098088) (lf 7453376396575170412558) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3457353) (lf 1044950575827714122) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13355786375) (lf 7600743184681767469072) (lf 13355786375) (lf 13355786375)) (node (lf 26941189349415) (lf 9298239987019668127816) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912858300559) (lf 84671522488328) (lf 114912858300559) (lf 114912858300559)) (node (lf 2023543) (lf 134155988795496) (lf 2023543) (lf 2023543))) (node (node (lf 7527046286980976582794) (lf 7600815246673852039192) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8120639541) (lf 725157614727577612) (lf 8120639541) (lf 8120639541)) (node (lf 1108004270019068102) (lf 9395585036) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8389615733) (lf 115459727114276) (lf 8389615733) (lf 8389615733))) (node (node (lf 120407194837147) (lf 9150404808059149271080) (lf 120407194837147) (lf 120407194837147)) (node (lf 1548449) (lf 141298251284516) (lf 1548449) (lf 1548449)) (node (lf 14967070935) (lf 108861181181966) (lf 14967070935) (lf 14967070935)) (node (lf 3473695) (lf 1126007667169984554) (lf 3473695) (lf 3473695))) (node (node (lf 161631833489447) (lf 9371846805035894243374) (lf 161631833489447) (lf 161631833489447)) (node (lf 114912455614661) (lf 1098986072023400516) (lf 114912455614661) (lf 114912455614661)) (node (lf 2056427) (lf 9076842997451894620174) (lf 2056427) (lf 2056427)) (node (lf 3490145) (lf 9076897090125446414440) (lf 3490145) (lf 3490145)))) (node (node (node (lf 110511187370119) (lf 7600770206279531741200) (lf 110511187370119) (lf 110511187370119)) (node (lf 3288719377) (lf 9371909873022863589454) (lf 3288719377) (lf 3288719377)) (node (lf 7583965263) (lf 7231871349203642138632) (lf 7583965263) (lf 7583965263)) (node (lf 139654621749430) (lf 882796796765044774) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 113811198713999) (lf 7600770212876601507868) (lf 113811198713999) (lf 113811198713999)) (node (lf 16845873339) (lf 141301338177548) (lf 16845873339) (lf 16845873339)) (node (lf 16711885001) (lf 1098962980869931020) (lf 16711885001) (lf 16711885001)) (node (lf 14093889002893308837950) (lf 9224263839749136498724) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 121508719730843) (lf 9298077839840896450600) (lf 121508719730843) (lf 121508719730843)) (node (lf 1459212463857270853) (lf 135250266038390) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1827033) (lf 738668407033200654) (lf 1827033) (lf 1827033)) (node (lf 3162411) (lf 1099005860212703274) (lf 3162411) (lf 3162411))) (node (node (lf 57727112241161) (lf 8855337975369133785142) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560226109437932765320) (lf 1157562556744679498) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 17114685647) (lf 91270471270436) (lf 17114685647) (lf 17114685647)) (lf 3342701))) (node (node (node (lf 9597722763) (lf 7379481334988652527632) (lf 9597722763) (lf 9597722763)) (node (lf 16174686353) (lf 9372081014206750490710) (lf 16174686353) (lf 16174686353)) (node (lf 14027399313) (lf 9076680864566774104072) (lf 14027399313) (lf 14027399313)) (node (lf 9445854497302812360920) (lf 1044942876025094212) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 82209907429036952849072136) (lf 6346436652957855711262) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16980091067) (lf 1157532865903755278) (lf 16980091067) (lf 16980091067)) (node (lf 138003407790235) (lf 8560036924712169029644) (lf 138003407790235) (lf 138003407790235)) (node (lf 3187075) (lf 115459861332006) (lf 3187075) (lf 3187075))) (node (node (lf 270361) (lf 9297942734051098345516) (lf 270361) (lf 270361)) (node (lf 8412670170696942895236) (lf 1157562554194542628) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876163) (lf 9224119712466432475150) (lf 1876163) (lf 1876163)) (node (lf 3440961) (lf 1108000970208362564) (lf 3440961) (lf 3440961))) (node (node (lf 128105521160357) (lf 9150666024534118629430) (lf 128105521160357) (lf 128105521160357)) (node (lf 120410416439435) (lf 6124949611188743929864) (lf 120410416439435) (lf 120410416439435)) (node (lf 1153054011328954544) (lf 134151559610406) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3424633)))) (node (node (node (node (lf 1597575) (lf 1144026468625399884) (lf 1597575) (lf 1597575)) (node (lf 3020251149) (lf 7896125307828606435400) (lf 3020251149) (lf 3020251149)) (node (lf 990906280989769924) (lf 91268592222216) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 136905641205941) (lf 134153707094086) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 95117487743109) (lf 7895909108658213191704) (lf 95117487743109) (lf 95117487743109)) (node (lf 65425170161703) (lf 1157516372826439688) (lf 65425170161703) (lf 65425170161703)) (node (lf 1098999269854716100) (lf 693632417335984140) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 139105067163835) (lf 747687700915863588) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 5838921753) (lf 6420241649148895789096) (lf 5838921753) (lf 5838921753)) (node (lf 17114325167) (lf 13557309514) (lf 17114325167) (lf 17114325167)) (node (lf 14832803997) (lf 8560199054298754662412) (lf 14832803997) (lf 14832803997)) (node (lf 3440913) (lf 1108000968195096614) (lf 3440913) (lf 3440913))) (node (node (lf 99517413499013) (lf 8855419034664868462636) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166964805) (lf 14093918250) (lf 48933166964805) (lf 48933166964805)) (node (lf 132506789388457) (lf 9076689875064563744782) (lf 132506789388457) (lf 132506789388457)) (node (lf 3195211) (lf 9003056054142271029322) (lf 3195211) (lf 3195211)))) (node (node (node (lf 891803995215036551) (lf 6420169578360718196752) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 34637770711055) (lf 9372081006510169096264) (lf 34637770711055) (lf 34637770711055)) (node (lf 122609439695047) (lf 1044919785072951304) (lf 122609439695047) (lf 122609439695047)) (node (lf 66528440148023) (lf 137455329034356) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 25840603766799) (lf 7379481339386699038744) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416639157) (lf 738678858970333196) (lf 12416639157) (lf 12416639157)) (node (lf 8120901719) (lf 14094008332) (lf 8120901719) (lf 8120901719)) (node (lf 114852675792889672658288700) (lf 1125990074983727140) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 120409073868939) (lf 8043618178033072422952) (lf 120409073868939) (lf 120409073868939)) (node (lf 2105529) (lf 107762945310788) (lf 2105529) (lf 2105529)) (node (lf 14967038159) (lf 134149948997646) (lf 14967038159) (lf 14967038159)) (node (lf 3260709) (lf 1098987168514752554) (lf 3260709) (lf 3260709))) (node (node (lf 100616656707719) (lf 9150666020136072118318) (lf 100616656707719) (lf 100616656707719)) (node (lf 128107132035271) (lf 1157536168196784198) (lf 128107132035271) (lf 128107132035271)) (node (lf 8389533741) (lf 9224480000436622770190) (lf 8389533741) (lf 8389533741)) (lf 3195235))) (node (node (node (lf 92919001325701) (lf 7600815242275805528080) (lf 92919001325701) (lf 92919001325701)) (node (lf 3288670225) (lf 9372062995410194464846) (lf 3288670225) (lf 3288670225)) (node (lf 5436448785) (lf 891787497708011528) (lf 5436448785) (lf 5436448785)) (node (lf 2039929) (lf 1098969578879221798) (lf 2039929) (lf 2039929))) (node (node (lf 113811198697607) (lf 9371720694350722990108) (lf 113811198697607) (lf 113811198697607)) (node (lf 1126004373065261210) (lf 1157562552583929868) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 138003542139091) (lf 7231862344203410636812) (lf 138003542139091) (lf 138003542139091)) (node (lf 17114783935) (lf 9076707901557701165092) (lf 17114783935) (lf 17114783935))) (node (node (lf 4228112399) (lf 9150548923247225389096) (lf 4228112399) (lf 4228112399)) (node (lf 117111747322053) (lf 141298250367012) (lf 117111747322053) (lf 117111747322053)) (node (lf 1810649) (lf 945846091231035406) (lf 1810649) (lf 1810649)) (node (lf 3309867) (lf 1126034055449444394) (lf 3309867) (lf 3309867))) (node (node (lf 97318121824421) (lf 9371864823832450269238) (lf 97318121824421) (lf 97318121824421)) (node (lf 1663051) (lf 134154512506996) (lf 1663051) (lf 1663051)) (node (lf 139654084772046) (lf 111061680865316) (lf 139654084772046) (lf 139654084772046)) (lf 3441009))) (node (node (node (lf 13624270987) (lf 9150404794865009737744) (lf 13624270987) (lf 13624270987)) (node (lf 1523892) (lf 9298276025712291807322) (lf 1523892) (lf 1523892)) (node (lf 981902380739748034) (lf 9076689871766028861448) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 2056315) (lf 909835986715361350) (lf 2056315) (lf 2056315))) (node (node (lf 114908697059469) (lf 7895981169550786134046) (lf 114908697059469) (lf 114908697059469)) (node (lf 12684992669) (lf 1157559254183215118) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029609626) (lf 909804095509184524) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3350935) (lf 7305793449980110340134) (lf 3350935) (lf 3350935))) (node (node (lf 1319065) (lf 8043618180232095678508) (lf 1319065) (lf 1319065)) (node (lf 1468220762757857351) (lf 891803996489564198) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 15638241477) (lf 115458250719246) (lf 15638241477) (lf 15638241477)) (node (lf 3547567) (lf 9076897070334237114436) (lf 3547567) (lf 3547567))) (node (node (lf 8560118009301034123428) (lf 9372080996614564446262) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8634058123378647646346) (lf 945832896688652296) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2007157) (lf 13288128554) (lf 2007157) (lf 2007157)) (lf 3187075)))) (node (node (node (node (lf 11074084997) (lf 1144052856904466556) (lf 11074084997) (lf 11074084997)) (node (lf 103915460010125) (lf 9371864833728054919240) (lf 103915460010125) (lf 103915460010125)) (node (lf 990906280989720716) (lf 111059801817096) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 139104664330421) (lf 127556905664586) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 112711552868493) (lf 6862900447727854010392) (lf 112711552868493) (lf 112711552868493)) (node (lf 135802102669479) (lf 1157533965012746248) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804250415315) (lf 7453124193896525578252) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204578660539) (lf 945847192219074596) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 10330573028833030774792) (lf 7895990182247599030312) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 96718788214909369626001440) (lf 15570575464) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087639) (lf 1108000966450266124) (lf 6376087639) (lf 6376087639)) (node (lf 3408153) (lf 9224471006431507546150) (lf 3408153) (lf 3408153))) (node (node (lf 1026919682631073957) (lf 9298239971626505338924) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 48933166964745) (lf 141303753916458) (lf 48933166964745) (lf 48933166964745)) (node (lf 136905372803273) (lf 9002920913168100835342) (lf 136905372803273) (lf 136905372803273)) (node (lf 3359055) (lf 9224471026222716846154) (lf 3359055) (lf 3359055)))) (node (node (node (lf 40134926016521) (lf 7895909104260166680592) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879702671) (lf 9298140910026889052236) (lf 11879702671) (lf 11879702671)) (node (lf 122609439694991) (lf 7231862342004387381256) (lf 122609439694991) (lf 122609439694991)) (node (lf 13798732086666477846582) (lf 882795697253416996) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 1216014783430656015) (lf 7896125281440327368728) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12416622761) (lf 141296639754252) (lf 12416622761) (lf 12416622761)) (node (lf 8120901657) (lf 137448349712396) (lf 8120901657) (lf 8120901657)) (node (lf 1153060609606975676) (lf 8560172045895129923620) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 981886983818403978) (lf 9371783751342576058408) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 9445588753034933305504) (lf 141300801421386) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14966972575) (lf 84671925141518) (lf 14966972575) (lf 14966972575)) (node (lf 3211559) (lf 1044946171204288554) (lf 3211559) (lf 3211559))) (node (node (lf 95668787273862) (lf 9372080992216517935150) (lf 95668787273862) (lf 95668787273862)) (node (lf 128107132035269) (lf 1157552660871446598) (lf 128107132035269) (lf 128107132035269)) (node (lf 200119438671916) (lf 13154598980) (lf 200119438671916) (lf 200119438671916)) (lf 3342691))) (node (node (node (lf 110512261177481) (lf 6715389541134645952528) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879702697) (lf 9372026969911710318676) (lf 11879702697) (lf 11879702697)) (node (lf 14027448525) (lf 1098953083654062088) (lf 14027448525) (lf 14027448525)) (node (lf 113643749955258445950812216) (lf 108861986488362) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 7600842263877932630150) (lf 9150485866255372320796) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8389107771) (lf 141297580097550) (lf 8389107771) (lf 8389107771)) (node (lf 122610245066955) (lf 8560027917512914272268) (lf 122610245066955) (lf 122610245066955)) (node (lf 1056895) (lf 1108000968060878884) (lf 1056895) (lf 1056895))) (node (node (lf 122606218076303) (lf 9371927866530652176424) (lf 122606218076303) (lf 122606218076303)) (node (lf 117111478853765) (lf 1157533966891794468) (lf 117111478853765) (lf 117111478853765)) (node (lf 1777873) (lf 9224110705267177717774) (lf 1777873) (lf 1777873)) (node (lf 3391797) (lf 9076689904751377694788) (lf 3391797) (lf 3391797))) (node (node (lf 97318121824393) (lf 9150512902146787754038) (lf 97318121824393) (lf 97318121824393)) (node (lf 181425459003467) (lf 1157559260223012968) (lf 181425459003467) (lf 181425459003467)) (node (lf 139653681889454) (lf 135250937036836) (lf 139653681889454) (lf 139653681889454)) (lf 3539313))) (node (node (node (lf 24740957921293) (lf 7600977371862391160848) (lf 24740957921293) (lf 24740957921293)) (node (lf 11363716799950966136868) (lf 9372063014101892137072) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1744981) (lf 9002920909869565952008) (lf 1744981) (lf 1744981)) (node (lf 68727732068443) (lf 1107994370320023622) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 97316510998665) (lf 9150404802561591132190) (lf 97316510998665) (lf 97316510998665)) (node (lf 8523341883) (lf 1319066) (lf 8523341883) (lf 8523341883)) (node (lf 8389369947) (lf 1107962482066276364) (lf 8389369947) (lf 8389369947)) (node (lf 3514795) (lf 9002893904764476096550) (lf 3514795) (lf 3514795))) (node (node (lf 1315079681447624741) (lf 9298059827641410191404) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 179226167328839) (lf 1044926383820439590) (lf 179226167328839) (lf 179226167328839)) (node (lf 15369543845) (lf 1125977980355821582) (lf 15369543845) (lf 15369543845)) (node (lf 3293509) (lf 8560199086184591867974) (lf 3293509) (lf 3293509))) (node (node (lf 8560118009301034107016) (lf 9298077849736501100602) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 5167996997) (lf 6051171642093026263048) (lf 5167996997) (lf 5167996997)) (node (lf 68727329415253) (lf 16375513130) (lf 68727329415253) (lf 68727329415253)) (lf 3375485)))) (node (node (node (node (lf 13221798021) (lf 6346364587667236257808) (lf 13221798021) (lf 13221798021)) (node (lf 103365905588364) (lf 9150566955237920948296) (lf 103365905588364) (lf 103365905588364)) (node (lf 43435743043599) (lf 135249057988616) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135043461982617780) (lf 15570976872) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 112711552966797) (lf 8043492068447412797464) (lf 112711552966797) (lf 112711552966797)) (node (lf 135802505322663) (lf 1157552656710696968) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804116164807) (lf 9224011624975863758860) (lf 135804116164807) (lf 135804116164807)) (node (lf 1144052860663316666) (lf 9224119724561060380708) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 118759605141657) (lf 7379517376979811090472) (lf 118759605141657) (lf 118759605141657)) (node (lf 1564833) (lf 16510099574) (lf 1564833) (lf 1564833)) (node (lf 6376054863) (lf 90169483231246) (lf 6376054863) (lf 6376054863)) (node (lf 3391773) (lf 115461874810922) (lf 3391773) (lf 3391773))) (node (node (lf 1368103) (lf 9372080991117006307372) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 115461875572804) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117024664621449384) (lf 1098993767329726478) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3318163) (lf 1126027464285306984) (lf 3318163) (lf 3318163)))) (node (node (node (lf 84122371432583) (lf 6420178585559972954128) (lf 84122371432583) (lf 84122371432583)) (node (lf 12819226767) (lf 9298276018015710412876) (lf 12819226767) (lf 12819226767)) (node (lf 13893165199) (lf 8560027915313891016712) (lf 13893165199) (lf 13893165199)) (node (lf 140204444672183) (lf 1098968479367594020) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 96216999387271) (lf 9372080980121890029592) (lf 96216999387271) (lf 96216999387271)) (node (lf 16711622825) (lf 1157533965281181708) (lf 16711622825) (lf 16711622825)) (node (lf 14564384921) (lf 882790198755753996) (lf 14564384921) (lf 14564384921)) (node (lf 69827243728991) (lf 7453376408669798318116) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 10478164998020239958028) (lf 8043681228427855724584) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1728707) (lf 17248698522) (lf 1728707) (lf 1728707)) (node (lf 761937) (lf 1044919785475604494) (lf 761937) (lf 761937)) (node (lf 3326247) (lf 127557442535466) (lf 3326247) (lf 3326247))) (node (node (lf 26940786663461) (lf 9371864822732938641460) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595131529) (lf 141301338685514) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175161551) (lf 15570518120) (lf 16175161551) (lf 16175161551)) (lf 3342697))) (node (node (node (lf 7379454313395251101828) (lf 8855211853688846254096) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11879686289) (lf 9150666042126304673878) (lf 11879686289) (lf 11879686289)) (node (lf 14027432137) (lf 7453367386077380771848) (lf 14027432137) (lf 14027432137)) (node (lf 136905775456473) (lf 135250265948202) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1187857) (lf 8855419025868775440412) (lf 1187857) (lf 1187857)) (node (lf 8389107741) (lf 1157516373229092878) (lf 8389107741) (lf 8389107741)) (node (lf 122610245001371) (lf 747674506776330252) (lf 122610245001371) (lf 122610245001371)) (node (lf 2105599) (lf 9224480012531250675748) (lf 2105599) (lf 2105599))) (node (node (lf 999903581619609742) (lf 9372062974519473537064) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 125908377182341) (lf 1157552658589745188) (lf 125908377182341) (lf 125908377182341)) (node (lf 1712289) (lf 945847190742679566) (lf 1712289) (lf 1712289)) (node (lf 3506491) (lf 9002920942854914785348) (lf 3506491) (lf 3506491))) (node (node (lf 128104447402121) (lf 9150548930943806783542) (lf 128104447402121) (lf 128104447402121)) (node (lf 129207314784459) (lf 1157562559563251828) (lf 129207314784459) (lf 129207314784459)) (node (lf 13577380161131920359472) (lf 108862791794726) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 3211639))) (node (node (node (lf 1207006484530069517) (lf 9298239956233342550032) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 16443187381) (lf 141300800765985) (lf 16443187381) (lf 16443187381)) (node (lf 119311307530437) (lf 1098993766927073288) (lf 119311307530437) (lf 119311307530437)) (node (lf 69827243696187) (lf 135254024339574) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 7674638256168252850316) (lf 7896125284738862252062) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819325111) (lf 17248337958) (lf 12819325111) (lf 12819325111)) (node (lf 6241755165) (lf 8560172032700990390284) (lf 6241755165) (lf 6241755165)) (node (lf 3326217) (lf 8560181054193896308774) (lf 3326217) (lf 3326217))) (node (node (lf 160532187676709) (lf 8855355984270085161004) (lf 160532187676709) (lf 160532187676709)) (node (lf 118211393151111) (lf 1157562554328760358) (lf 118211393151111) (lf 118211393151111)) (node (lf 66528037642281) (lf 8560172033800502018062) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227975) (lf 1108000970342580294) (lf 3227975) (lf 3227975))) (node (node (lf 163830319906859) (lf 9150566947541339553850) (lf 163830319906859) (lf 163830319906859)) (node (lf 5167947789) (lf 7453124191697502322696) (lf 5167947789) (lf 5167947789)) (node (lf 66528305913909) (lf 14094467140) (lf 66528305913909) (lf 66528305913909)) (lf 3473789))))) (node (node (node (node (node (lf 1138821) (lf 3539327) (lf 1138821) (lf 1138821)) (node (lf 24741897609229) (lf 9372062984415078187066) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793849485) (lf 9224011622776840503304) (lf 121509793849485) (lf 121509793849485)) (node (lf 13724936101522781667380) (lf 111063962566726) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 112710479093899) (lf 6198808653873847435288) (lf 112710479093899) (lf 112710479093899)) (node (lf 1098981675520925860) (lf 738678858701897736) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 134704738771141) (lf 9224470989938833129480) (lf 134704738771141) (lf 134704738771141)) (node (lf 140204713140459) (lf 1108019659087462516) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 712729) (lf 9372026940224896368670) (lf 712729) (lf 712729)) (node (lf 12819292319) (lf 17248583748) (lf 12819292319) (lf 12819292319)) (node (lf 14832853149) (lf 9002902897670079692812) (lf 14832853149) (lf 14832853149)) (node (lf 3244303) (lf 9224281855247157641254) (lf 3244303) (lf 3244303))) (node (node (lf 99517145063557) (lf 9298086849239174463532) (lf 99517145063557) (lf 99517145063557)) (node (lf 963883583311200390) (lf 141300800765994) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1621357445551554600) (lf 945864782928986126) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3490121) (lf 1098993771356258378) (lf 3490121) (lf 3490121)))) (node (node (node (lf 11208351879) (lf 7895891089861657165840) (lf 11208351879) (lf 11208351879)) (node (lf 26941189349391) (lf 9372026963314640552008) (lf 26941189349391) (lf 26941189349391)) (node (lf 14027448519) (lf 882790198487318536) (lf 14027448519) (lf 14027448519)) (node (lf 69827109511283) (lf 135255500439656) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 7527046286980775231620) (lf 7527046284777389129752) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3825541145) (lf 10805673996) (lf 3825541145) (lf 3825541145)) (node (lf 1108007568621101254) (lf 107761535320076) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 8389615709) (lf 1044925280483098660) (lf 8389615709) (lf 8389615709))) (node (node (lf 102814874558603) (lf 9297978760649094119464) (lf 102814874558603) (lf 102814874558603)) (node (lf 2105533) (lf 91270270894118) (lf 2105533) (lf 2105533)) (node (lf 14967070927) (lf 111060204470286) (lf 14967070927) (lf 14967070927)) (node (lf 3178789) (lf 909835981346619434) (lf 3178789) (lf 3178789))) (node (node (lf 161631833538599) (lf 9298077843139431333934) (lf 161631833538599) (lf 161631833538599)) (node (lf 119310502125765) (lf 1157559257807093828) (lf 119310502125765) (lf 119310502125765)) (node (lf 1925323) (lf 9224416950041839468558) (lf 1925323) (lf 1925323)) (node (lf 3514795) (lf 9224471042715391262824) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110512261111943) (lf 7895918111459421437968) (lf 110512261111943) (lf 110512261111943)) (node (lf 7583703087) (lf 9150666037728258162766) (lf 7583703087) (lf 7583703087)) (node (lf 5436465169) (lf 945847190340026376) (lf 5436465169) (lf 5436465169)) (node (lf 1144050661371592886) (lf 891803996019802150) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 113811198697611) (lf 7895918118056491204636) (lf 113811198697611) (lf 113811198697611)) (node (lf 12819325083) (lf 1157552656979132428) (lf 12819325083) (lf 12819325083)) (node (lf 14564270233) (lf 1107970180124688396) (lf 14564270233) (lf 14564270233)) (node (lf 17114816759) (lf 945866983428669476) (lf 17114816759) (lf 17114816759))) (node (node (lf 990895282853224602) (lf 9371864816135868874792) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 178125984563269) (lf 141304022646906) (lf 178125984563269) (lf 178125984563269)) (node (lf 1827025) (lf 7231862345302922264590) (lf 1827025) (lf 1827025)) (node (lf 3195179) (lf 1108013059601661994) (lf 3195179) (lf 3195179))) (node (node (lf 57727112224777) (lf 9150485880549023481910) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262138234951729288) (lf 127557443002472) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 17114685615) (lf 11006197796) (lf 17114685615) (lf 17114685615)) (lf 3285391))) (node (node (node (lf 10403029131) (lf 7527055287578597376016) (lf 10403029131) (lf 10403029131)) (node (lf 12550856885) (lf 9150666044325327929434) (lf 12550856885) (lf 12550856885)) (node (lf 16174948497) (lf 9224254817156718952456) (lf 16174948497) (lf 16174948497)) (node (lf 9445854497302812229816) (lf 1098986071553638468) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 82209907429036952849055752) (lf 6715371534432717832222) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 12685058221) (lf 891801246435426318) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956933029675210) (lf 9076545758776975998988) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3219847) (lf 1044926379994726438) (lf 3219847) (lf 3219847))) (node (node (lf 270353) (lf 7896026213243641315372) (lf 270353) (lf 270353)) (node (lf 8412670172895966150788) (lf 91270269976614) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925315) (lf 882783596853936142) (lf 1925315) (lf 1925315)) (node (lf 3473729) (lf 1126015368717877316) (lf 3473729) (lf 3473729))) (node (node (lf 128104447385737) (lf 9298239977124063477814) (lf 128104447385737) (lf 128104447385737)) (node (lf 8634058124478226456770) (lf 630578717441228808) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7986913395) (lf 135251071254566) (lf 7986913395) (lf 7986913395)) (lf 3449251)))) (node (node (node (node (lf 1597579) (lf 1135039060579942512) (lf 1597579) (lf 1597579)) (node (lf 4094009381) (lf 8855355999663247949896) (lf 4094009381) (lf 4094009381)) (node (lf 936861435992506508) (lf 9127149576) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 136905641074869) (lf 135253218738246) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 112709673787525) (lf 6198817661073102192664) (lf 112709673787525) (lf 112709673787525)) (node (lf 7986405415) (lf 88519813185544) (lf 7986405415) (lf 7986405415)) (node (lf 1761367) (lf 6051171644292049518604) (lf 1761367) (lf 1761367)) (node (lf 139105067032763) (lf 7231871364596804927524) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 450591) (lf 6715389554328785485864) (lf 450591) (lf 450591)) (node (lf 17114325151) (lf 17248632906) (lf 17114325151) (lf 17114325151)) (node (lf 16980353229) (lf 9002920912068589207564) (lf 16980353229) (lf 16980353229)) (node (lf 3457297) (lf 1126015366704611366) (lf 3457297) (lf 3457297))) (node (node (lf 125906229502117) (lf 9150566939844758159404) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259987013) (lf 17248698410) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835899593) (lf 9224263827654508593166) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244363) (lf 9076843030437243453514) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122313) (lf 6715317483540607893520) (lf 1122313) (lf 1122313)) (node (lf 11142112670088899641358) (lf 8855401037858544992332) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 13893198023) (lf 1107970179856252936) (lf 13893198023) (lf 13893198023)) (node (lf 69826975260759) (lf 137455463252086) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 43432789811215) (lf 7600842268271616311320) (lf 43432789811215) (lf 43432789811215)) (node (lf 12416639145) (lf 1157515273583230988) (lf 12416639145) (lf 12416639145)) (node (lf 5973385289) (lf 127552744914956) (lf 5973385289) (lf 5973385289)) (node (lf 139105067245789) (lf 7305793448880598712356) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 837756402579759242) (lf 8855274917277769089064) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1450145) (lf 141300398768196) (lf 1450145) (lf 1450145)) (node (lf 17114587351) (lf 135249460641806) (lf 17114587351) (lf 17114587351)) (node (lf 3309861) (lf 1107994367903711274) (lf 3309861) (lf 3309861))) (node (node (lf 100617059360903) (lf 9298239972726016966702) (lf 100617059360903) (lf 100617059360903)) (node (lf 114912455614601) (lf 115462009045025) (lf 114912455614601) (lf 114912455614601)) (node (lf 7583932461) (lf 11007115300) (lf 7583932461) (lf 7583932461)) (lf 3228003))) (node (node (node (lf 110511187370117) (lf 7895963147455695224848) (lf 110511187370117) (lf 110511187370117)) (node (lf 7583703081) (lf 9372081009808703979598) (lf 7583703081) (lf 7583703081)) (node (lf 7583965257) (lf 909801896485928968) (lf 7583965257) (lf 7583965257)) (node (lf 66528440393833) (lf 1107976778133979174) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 113811198828687) (lf 7527055294175667142684) (lf 113811198828687) (lf 113811198828687)) (node (lf 1548349) (lf 10805690382) (lf 1548349) (lf 1548349)) (node (lf 121510733439131) (lf 7305649320498383061004) (lf 121510733439131) (lf 121510733439131)) (node (lf 17114587327) (lf 9224281854147646013476) (lf 17114587327) (lf 17114587327))) (node (node (lf 6375596047) (lf 8855419032465845207080) (lf 6375596047) (lf 6375596047)) (node (lf 125907840344261) (lf 882795697723179044) (lf 125907840344261) (lf 125907840344261)) (node (lf 1810641) (lf 8560027918612425900046) (lf 1810641) (lf 1810641)) (node (lf 3326251) (lf 1126035154961088554) (lf 3326251) (lf 3326251))) (node (node (lf 101716168335525) (lf 7896134305132256542774) (lf 101716168335525) (lf 101716168335525)) (node (lf 50033081294923) (lf 141303620452468) (lf 50033081294923) (lf 50033081294923)) (node (lf 139654084772014) (lf 14094204964) (lf 139654084772014) (lf 139654084772014)) (lf 3457393))) (node (node (node (lf 13624369291) (lf 9371765723749927010320) (lf 13624369291) (lf 13624369291)) (node (lf 1523894) (lf 9372063002007264231514) (lf 1523894) (lf 1523894)) (node (lf 117661972979906) (lf 9224263824355973709832) (lf 117661972979906) (lf 117661972979906)) (node (lf 69827377979507) (lf 115462009733190) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 97316511015049) (lf 9297933719155262193694) (lf 97316511015049) (lf 97316511015049)) (node (lf 16980091053) (lf 1157560353694859278) (lf 16980091053) (lf 16980091053)) (node (lf 1810525) (lf 115458116501516) (lf 1810525) (lf 1810525)) (node (lf 3416479) (lf 7453367402570055188518) (lf 3416479) (lf 3416479))) (node (node (lf 1319057) (lf 7527172396562072010796) (lf 1319057) (lf 1319057)) (node (lf 1468220762757857351) (lf 1157533967026012198) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 15638241445) (lf 1044913185855193102) (lf 15638241445) (lf 15638241445)) (node (lf 3178821) (lf 9224471022924181962820) (lf 3178821) (lf 3178821))) (node (node (lf 8560081976655523119240) (lf 8043681238323460374586) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8634058124478159274122) (lf 8559919828922833928200) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727597867123) (lf 13556596778) (lf 68727597867123) (lf 68727597867123)) (lf 3219847)))) (node (node (node (node (lf 13221568645) (lf 5756068777307456864272) (lf 13221568645) (lf 13221568645)) (node (lf 846773498580074636) (lf 8855401035659521736776) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1695823) (lf 14093975560) (lf 1695823) (lf 1695823)) (node (lf 134705544077493) (lf 134153975529546) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 95118293049477) (lf 7526983234382605828120) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819292327) (lf 1157536164036034568) (lf 12819292327) (lf 12819292327)) (node (lf 135804250415303) (lf 945833996468731916) (lf 135804250415303) (lf 135804250415303)) (node (lf 138004481663163) (lf 8560036937906308562980) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 119309428007049) (lf 8855220874082240544808) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564861) (lf 17248878696) (lf 1564861) (lf 1564861)) (node (lf 6376087631) (lf 1126015364959780876) (lf 6376087631) (lf 6376087631)) (node (lf 3424537) (lf 9224480013630762303526) (lf 3424537) (lf 3424537))) (node (node (lf 1026915284316102788) (lf 9372026947921477763116) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 57729259986953) (lf 141304022384682) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803241) (lf 9076707889463073259534) (lf 136905372803241) (lf 136905372803241)) (node (lf 3391829) (lf 9224480033421971603530) (lf 3391829) (lf 3391829)))) (node (node (node (lf 40134926082057) (lf 9371648630159615164432) (lf 40134926082057) (lf 40134926082057)) (node (lf 105015105872015) (lf 9150666036628746534988) (lf 105015105872015) (lf 105015105872015)) (node (lf 13893197967) (lf 7305649318299359805448) (lf 13893197967) (lf 13893197967)) (node (lf 13798705064518622036022) (lf 891802896508174372) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 1216014783430770703) (lf 7896134288639582126104) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12416622745) (lf 882794047046451212) (lf 12416622745) (lf 12416622745)) (node (lf 14564384981) (lf 738675010679635980) (lf 14564384981) (lf 14564384981)) (node (lf 1153060609606779068) (lf 9002893903664964468772) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 981886983952621706) (lf 7527172394363048755240) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1614019) (lf 14094123041) (lf 1614019) (lf 1614019)) (node (lf 17114587295) (lf 882790198889971726) (lf 17114587295) (lf 17114587295)) (node (lf 3227943) (lf 1098989367538040874) (lf 3227943) (lf 3227943))) (node (node (lf 100066833784966) (lf 9371765743541136310324) (lf 100066833784966) (lf 100066833784966)) (node (lf 114912455598217) (lf 1157559257941311558) (lf 114912455598217) (lf 114912455598217)) (node (lf 200118633070636) (lf 13288816710) (lf 200118633070636) (lf 200118633070636)) (lf 3178857))) (node (node (node (lf 110512261243017) (lf 7527046280379342618640) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879702673) (lf 9298276022413756923988) (lf 11879702673) (lf 11879702673)) (node (lf 14027448521) (lf 1107960283043020808) (lf 14027448521) (lf 14027448521)) (node (lf 113643749955258445145505848) (lf 14094123050) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 7600842271574581174410) (lf 7600977378459460927516) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 8389107765) (lf 738678859104550926) (lf 8389107765) (lf 8389107765)) (node (lf 138003676356819) (lf 9002749775282748817420) (lf 138003676356819) (lf 138003676356819)) (node (lf 1056893) (lf 1126015366570393636) (lf 1056893) (lf 1056893))) (node (node (lf 855771900802187406) (lf 9298239969427482083368) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 125907571875973) (lf 1157536165915082788) (lf 125907571875973) (lf 125907571875973)) (node (lf 2105561) (lf 7231871352502177021966) (lf 2105561) (lf 2105561)) (node (lf 3424565) (lf 9224263857341322543172) (lf 3424565) (lf 3424565))) (node (node (lf 128104984289447) (lf 9298086854736732602422) (lf 128104984289447) (lf 128104984289447)) (node (lf 181425459019851) (lf 1157560359734657128) (lf 181425459019851) (lf 181425459019851)) (node (lf 1974385) (lf 137449960325156) (lf 1974385) (lf 1974385)) (lf 3178869))) (node (node (node (lf 42333143965709) (lf 7896125277042280857616) (lf 42333143965709) (lf 42333143965709)) (node (lf 1387172460931514421) (lf 9372081028500401651824) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 64327672045637) (lf 9076707886164538376200) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727732068411) (lf 1126008768829538374) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 114908697043081) (lf 7600959365160463040542) (lf 114908697043081) (lf 114908697043081)) (node (lf 4228243487) (lf 1261697) (lf 4228243487) (lf 4228243487)) (node (lf 6241869853) (lf 1125976880844193804) (lf 6241869853) (lf 6241869853)) (node (lf 3547567) (lf 9076680881059448520742) (lf 3547567) (lf 3547567))) (node (node (lf 1315079681447624741) (lf 9371846803936382615596) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 118211393167559) (lf 1157552658723962918) (lf 118211393167559) (lf 118211393167559)) (node (lf 1099005867796758692) (lf 7305793436785970806798) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3342661) (lf 9076707920249398837318) (lf 3342661) (lf 3342661))) (node (node (lf 32438747504683) (lf 8855392020763685584954) (lf 32438747504683) (lf 32438747504683)) (node (lf 42336231399437) (lf 639585916695986184) (lf 42336231399437) (lf 42336231399437)) (node (lf 64329148440629) (lf 16509747242) (lf 64329148440629) (lf 64329148440629)) (lf 3391869)))) (node (node (node (node (lf 882795696314450053) (lf 6420151563962208682000) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 103365704188044) (lf 9298140907827865796680) (lf 103365704188044) (lf 103365704188044)) (node (lf 12322848423588720590862) (lf 137448081276936) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1117027413064843444) (lf 16376283252) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 6346382602072256233604) (lf 6346436649659320827928) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1107989974287311014) (lf 1157559253780561928) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 9076798002144061571270) (lf 10335911948) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135045110511911098) (lf 882795691481841700) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 972878685320454280) (lf 7600878305864728363048) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 2105535) (lf 17248993398) (lf 2105535) (lf 2105535)) (node (lf 8523604055) (lf 91268994875406) (lf 8523604055) (lf 8523604055)) (node (lf 3440925) (lf 1044942872669356074) (lf 3440925) (lf 3440925))) (node (node (lf 30239724216359) (lf 7600959373956556062766) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874249) (lf 141301338636356) (lf 57729796874249) (lf 57729796874249)) (node (lf 1080992018976014504) (lf 1108000966584483854) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3375457) (lf 1108019662845558900) (lf 3375457) (lf 3375457)))) (node (node (node (lf 92918464454791) (lf 6862900443329807499280) (lf 92918464454791) (lf 92918464454791)) (node (lf 855780697969049742) (lf 9372062994310682837068) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14966972559) (lf 9002749773083725561864) (lf 14966972559) (lf 14966972559)) (node (lf 136905775308983) (lf 1107975678622351396) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 113809185431687) (lf 6346391615862070296604) (lf 113809185431687) (lf 113809185431687)) (node (lf 1531963) (lf 909815644810723340) (lf 1531963) (lf 1531963)) (node (lf 14564368585) (lf 891797398010511372) (lf 14564368585) (lf 14564368585)) (node (lf 14093889002893577470046) (lf 945864784405381156) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 10478164998020239958028) (lf 9298059825442386935848) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1613893) (lf 141302814687336) (lf 1613893) (lf 1613893)) (node (lf 729169) (lf 1098962981004148750) (lf 729169) (lf 729169)) (node (lf 3457321) (lf 134154512400426) (lf 3457321) (lf 3457321))) (node (node (lf 31338833174565) (lf 8855419039062914973748) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107132035209) (lf 1157552661139882058) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175161519) (lf 16375824500) (lf 16175161519) (lf 16175161519)) (lf 3178861))) (node (node (node (lf 7379454317793297612932) (lf 9150359758868735950864) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16174686381) (lf 9298239994716249522262) (lf 16174686381) (lf 16174686381)) (node (lf 16174948557) (lf 945863683014688776) (lf 16174948557) (lf 16174948557)) (node (lf 136905775456441) (lf 137449289236522) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 9346855575561) (lf 9298239962830412316700) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685107381) (lf 88520215838734) (lf 12685107381) (lf 12685107381)) (node (lf 138003407855819) (lf 7231871351402665394188) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105597) (lf 882796790993469478) (lf 2105597) (lf 2105597))) (node (node (lf 1318945) (lf 9372080988917983051816) (lf 1318945) (lf 1318945)) (node (lf 8412670172896167502018) (lf 1157559255659610148) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9445732885817342951584) (lf 8560036925811680657422) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3350935) (lf 9224281871739832057924) (lf 3350935) (lf 3350935))) (node (node (lf 97318121808009) (lf 9298122883533751631926) (lf 97318121808009) (lf 97318121808009)) (node (lf 120410282221707) (lf 1157562559697469558) (lf 120410282221707) (lf 120410282221707)) (node (lf 16175145169) (lf 111061815083046) (lf 16175145169) (lf 16175145169)) (lf 3252619))) (node (node (node (lf 1207006484530167821) (lf 9372026932528314974224) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 12685058213) (lf 141304022384673) (lf 12685058213) (lf 12685058213)) (node (lf 134704738771155) (lf 1108000966181830664) (lf 134704738771155) (lf 134704738771155)) (node (lf 69827243499579) (lf 137453047595130) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 7674638256168252850312) (lf 9371864810638310735902) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12819325103) (lf 344097) (lf 12819325103) (lf 12819325103)) (node (lf 8389369885) (lf 9002893890470824935436) (lf 8389369885) (lf 8389369885)) (node (lf 3244301) (lf 9002902911963730853926) (lf 3244301) (lf 3244301))) (node (node (lf 1315079681447624741) (lf 9150503889449974857772) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 963883583378350274) (lf 141300398063658) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 62129453998121) (lf 9002893891570336563214) (lf 62129453998121) (lf 62129453998121)) (node (lf 3260743) (lf 9076897071433748742214) (lf 3260743) (lf 3260743))) (node (node (lf 163831125213227) (lf 9150666026733141884986) (lf 163831125213227) (lf 163831125213227)) (node (lf 114912724082885) (lf 945833996200296456) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727329169461) (lf 127556503011396) (lf 68727329169461) (lf 68727329169461)) (lf 3506557))))) (node (node (node (node (node (lf 1597573) (lf 1144021519950659638) (lf 1597573) (lf 1597573)) (node (lf 3020251173) (lf 9372080998813587701818) (lf 3020251173) (lf 3020251173)) (node (lf 114912724033677) (lf 10335879176) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104933028021) (lf 14094483526) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 112711552835723) (lf 6346382606463792283672) (lf 112711552835723) (lf 112711552835723)) (node (lf 1499191) (lf 1157515273314795528) (lf 1499191) (lf 1499191)) (node (lf 990910679573217476) (lf 9224479997138087886856) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 140204713140443) (lf 1126034057596977268) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 3691241497) (lf 9372062969021915398174) (lf 3691241497) (lf 3691241497)) (node (lf 17114325175) (lf 13288874054) (lf 17114325175) (lf 17114325175)) (node (lf 14832804045) (lf 9224263826554996965388) (lf 14832804045) (lf 14832804045)) (node (lf 3375377) (lf 1044950573411794982) (lf 3375377) (lf 3375377))) (node (node (lf 125906229469349) (lf 8855401020266358947884) (lf 125906229469349) (lf 125906229469349)) (node (lf 1646665) (lf 14093205537) (lf 1646665) (lf 1646665)) (node (lf 1621361843598065704) (lf 8560181040999756775438) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3539273) (lf 1108000970611015754) (lf 3539273) (lf 3539273)))) (node (node (node (lf 13355835527) (lf 5829873768000938803216) (lf 13355835527) (lf 13355835527)) (node (lf 34637770743847) (lf 9298276015816687157320) (lf 34637770743847) (lf 34637770743847)) (node (lf 114912858267791) (lf 891797397742075912) (lf 114912858267791) (lf 114912858267791)) (node (lf 69827109511255) (lf 137454523727976) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 7527046286980976582788) (lf 7895981166252251250712) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8120639529) (lf 17248124940) (lf 8120639529) (lf 8120639529)) (node (lf 1108007568553951430) (lf 108861046964236) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615677) (lf 1098968476816850980) (lf 8389615677) (lf 8389615677))) (node (node (lf 120409073885339) (lf 9371765736944066543656) (lf 120409073885339) (lf 120409073885339)) (node (lf 1515697) (lf 141298385502246) (lf 1515697) (lf 1515697)) (node (lf 17114587355) (lf 14094024718) (lf 17114587355) (lf 17114587355)) (node (lf 3195173) (lf 115462009045034) (lf 3195173) (lf 3195173))) (node (node (lf 100617059377319) (lf 8855401021365870575662) (lf 100617059377319) (lf 100617059377319)) (node (lf 128106595147973) (lf 1157560357318737988) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846250187) (lf 9076897040647423164430) (lf 16846250187) (lf 16846250187)) (lf 3539297))) (node (node (node (lf 92918464454789) (lf 6420223621556246741008) (lf 92918464454789) (lf 92918464454789)) (node (lf 3288703017) (lf 9372026966613175435342) (lf 3288703017) (lf 3288703017)) (node (lf 5436448841) (lf 9224119709167897591816) (lf 5436448841) (lf 5436448841)) (node (lf 136356019486902) (lf 115459862249510) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 96217938911367) (lf 7600833263271384809500) (lf 96217938911367) (lf 96217938911367)) (node (lf 16845889723) (lf 1157559254048997388) (lf 16845889723) (lf 16845889723)) (node (lf 1794139) (lf 6125057699778824273932) (lf 1794139) (lf 1794139)) (node (lf 17114816735) (lf 8560199067492894195748) (lf 17114816735) (lf 17114816735))) (node (node (lf 8117414157133615939724) (lf 7896134297435675148328) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 178126521434181) (lf 747687708901818404) (lf 178126521434181) (lf 178126521434181)) (node (lf 2105567) (lf 7305649321597894688782) (lf 2105567) (lf 2105567)) (node (lf 3244331) (lf 1126027458379579434) (lf 3244331) (lf 3244331))) (node (node (lf 89464347826477860678582280) (lf 9371846809433940754486) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8560262142083443769480) (lf 141302815146088) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15772278959) (lf 107763145932836) (lf 15772278959) (lf 15772278959)) (lf 3375473))) (node (node (node (lf 13624254603) (lf 7527091316375616405520) (lf 13624254603) (lf 13624254603)) (node (lf 12483739828) (lf 9298239996915272777818) (lf 12483739828) (lf 12483739828)) (node (lf 8855378520966094717072) (lf 7453376393276635529224) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9445854497302006923448) (lf 1107993270808395844) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 79724190736521) (lf 7895963155152276619294) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685058205) (lf 1157536164438687758) (lf 12685058205) (lf 12685058205)) (node (lf 8191345281055680184474) (lf 882782497342308364) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3252619) (lf 1098969576328478758) (lf 3252619) (lf 3252619))) (node (node (lf 1319071) (lf 9371765739143089799212) (lf 1319071) (lf 1319071)) (node (lf 1630279) (lf 141298384584742) (lf 1630279) (lf 1630279)) (node (lf 15705342146) (lf 891790796242894862) (lf 15705342146) (lf 15705342146)) (node (lf 3506497) (lf 9076843027138708570180) (lf 3506497) (lf 3506497))) (node (node (lf 128104984289417) (lf 9372026953419035902006) (lf 128104984289417) (lf 128104984289417)) (node (lf 8043708269824413548682) (lf 7231754255613330292744) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8255348851) (lf 137450094542886) (lf 8255348851) (lf 8255348851)) (lf 3473785)))) (node (node (node (node (lf 106661890015364) (lf 1144046259834699888) (lf 106661890015364) (lf 106661890015364)) (node (lf 3020201997) (lf 9150503904843137646664) (lf 3020201997) (lf 3020201997)) (node (lf 990906280989769868) (lf 107761266884616) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 139104664461525) (lf 137452242026566) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 95118293082253) (lf 6346391613663047041048) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416639143) (lf 141296371318792) (lf 12416639143) (lf 12416639143)) (node (lf 7986667591) (lf 639588115719241740) (lf 7986667591) (lf 7986667591)) (node (lf 140204578791643) (lf 7305658340891777351716) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 712735) (lf 8855211866882985787432) (lf 712735) (lf 712735)) (node (lf 9371806279240076607646) (lf 1720481) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14832738461) (lf 9224281840953506480140) (lf 14832738461) (lf 14832738461)) (node (lf 3490065) (lf 9003056034351061729318) (lf 3490065) (lf 3490065))) (node (node (lf 125906229436549) (lf 9298140892434703007788) (lf 125906229436549) (lf 125906229436549)) (node (lf 40136939708425) (lf 141302814277674) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835899561) (lf 945866981952274446) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293515) (lf 9224416983027188301898) (lf 3293515) (lf 3293515)))) (node (node (node (lf 22541666230281) (lf 7526974222785304559632) (lf 22541666230281) (lf 22541666230281)) (node (lf 97318524477583) (lf 8855419052257054507084) (lf 97318524477583) (lf 97318524477583)) (node (lf 113813078204559) (lf 6125057697579801018376) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826975031351) (lf 747687708432056356) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 43433863553039) (lf 9297942723055982067736) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416639129) (lf 1157516373094875148) (lf 12416639129) (lf 12416639129)) (node (lf 8120901717) (lf 134149814779916) (lf 8120901717) (lf 8120901717)) (node (lf 139105067245757) (lf 7453367401470543560740) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 981871590655615114) (lf 9150422822457658785832) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 2105521) (lf 108862456938566) (lf 2105521) (lf 2105521)) (node (lf 14967038111) (lf 137448483930126) (lf 14967038111) (lf 14967038111)) (node (lf 3326245) (lf 1126008766681628714) (lf 3326245) (lf 3326245))) (node (node (lf 819750800968704134) (lf 9372026949020989390894) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 128107668906183) (lf 115462009528390) (lf 128107668906183) (lf 128107668906183)) (node (lf 8389238829) (lf 11141333030) (lf 8389238829) (lf 8389238829)) (lf 3260771))) (node (node (node (lf 110512261111941) (lf 8855193839290336739344) (lf 110512261111941) (lf 110512261111941)) (node (lf 7583703057) (lf 9298122900026426048596) (lf 7583703057) (lf 7583703057)) (node (lf 5436416017) (lf 115457848066056) (lf 5436416017) (lf 5436416017)) (node (lf 66528440393785) (lf 1125991176643493926) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 6420178585566483398790) (lf 7600842270470639566876) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 4094124077) (lf 17248141326) (lf 4094124077) (lf 4094124077)) (node (lf 138003542139083) (lf 7453223273088327909388) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445881521099733975230) (lf 1044950573277577252) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10551960982613844549646) (lf 9150566937645734903848) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 112713432342661) (lf 1157532867380150308) (lf 112713432342661) (lf 112713432342661)) (node (lf 2105565) (lf 9002749776382260445198) (lf 2105565) (lf 2105565)) (node (lf 3359023) (lf 945864786552864836) (lf 3359023) (lf 3359023))) (node (node (lf 92919941079177) (lf 8043708257722201391158) (lf 92919941079177) (lf 92919941079177)) (node (lf 1486237360290627659) (lf 141303754670198) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 131957100495022) (lf 127554355527716) (lf 131957100495022) (lf 131957100495022)) (lf 3482023))) (node (node (node (lf 909811796654784651) (lf 7600959357463881646096) (lf 909811796654784651) (lf 909811796654784651)) (node (lf 1482805) (lf 9372081016405773746266) (lf 1482805) (lf 1482805)) (node (lf 119860996235458) (lf 945866981549621256) (lf 119860996235458) (lf 119860996235458)) (node (lf 69827377979483) (lf 1044943975536721990) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 114908697059465) (lf 7379481342685233922078) (lf 114908697059465) (lf 114908697059465)) (node (lf 16980091037) (lf 1157562552718147598) (lf 16980091037) (lf 16980091037)) (node (lf 6241869909) (lf 1044912086343565324) (lf 6241869909) (lf 6241869909)) (node (lf 3449251) (lf 945863685027954726) (lf 3449251) (lf 3449251))) (node (node (lf 1351717) (lf 8855337969871575646252) (lf 1351717) (lf 1351717)) (node (lf 179225630408775) (lf 1157536166049300518) (lf 179225630408775) (lf 179225630408775)) (node (lf 16443547845) (lf 1098956382188945422) (lf 16443547845) (lf 16443547845)) (node (lf 3195205) (lf 9224480030123436720196) (lf 3195205) (lf 3195205))) (node (node (lf 8560118005452542083208) (lf 8043699252721969889338) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1679437) (lf 78074452492296) (lf 1679437) (lf 1679437)) (node (lf 66528306159701) (lf 1720362) (lf 66528306159701) (lf 66528306159701)) (lf 3244411)))) (node (node (node (node (lf 11074117765) (lf 5829855753602429288464) (lf 11074117765) (lf 11074117765)) (node (lf 103365905588388) (lf 9150548940839411433544) (lf 103365905588388) (lf 103365905588388)) (node (lf 44535523139655) (lf 127552476479496) (lf 44535523139655) (lf 44535523139655)) (node (lf 1135043461982748884) (lf 135253487173706) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 112710479093893) (lf 7600770210677578252312) (lf 112710479093893) (lf 112710479093893)) (node (lf 16577454263) (lf 141301338144776) (lf 16577454263) (lf 16577454263)) (node (lf 122609976631495) (lf 8559928838321111941132) (lf 122609976631495) (lf 122609976631495)) (node (lf 1144052860663447770) (lf 9002758795676143108132) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 101165808427144) (lf 9150368779262130241576) (lf 101165808427144) (lf 101165808427144)) (node (lf 1564857) (lf 16375881844) (lf 1564857) (lf 1564857)) (node (lf 8523604059) (lf 9224470992137856385036) (lf 8523604059) (lf 8523604059)) (node (lf 3473689) (lf 891820483057057834) (lf 3473689) (lf 3473689))) (node (node (lf 1026919682362613892) (lf 9298276000423524368428) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 44535120437257) (lf 1157533969039278148) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789159081) (lf 9224281842053018107918) (lf 132506789159081) (lf 132506789159081)) (node (lf 3424597) (lf 1099005866521034856) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1188989886728896521) (lf 6198817656675055681552) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 12819226791) (lf 9298239989218691383372) (lf 12819226791) (lf 12819226791)) (node (lf 14966972615) (lf 7453223270889304653832) (lf 14966972615) (lf 14966972615)) (node (lf 13798732086116386258998) (lf 115459728031780) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 96216999387275) (lf 9150666008041444212760) (lf 96216999387275) (lf 96216999387275)) (node (lf 16711622837) (lf 1157532865769537548) (lf 16711622837) (lf 16711622837)) (node (lf 14564384969) (lf 747682209934393356) (lf 14564384969) (lf 14564384969)) (node (lf 1153060609204125884) (lf 9076680879959936892964) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1286173) (lf 7600959370658021179432) (lf 1286173) (lf 1286173)) (node (lf 1630403) (lf 14094180506) (lf 1630403) (lf 1630403)) (node (lf 778329) (lf 891797398144729102) (lf 778329) (lf 778329)) (node (lf 3260711) (lf 1107996566926999594) (lf 3260711) (lf 3260711))) (node (node (lf 100067236438150) (lf 7527172400960118521908) (lf 100067236438150) (lf 100067236438150)) (node (lf 128107668906181) (lf 1157560357452955718) (lf 128107668906181) (lf 128107668906181)) (node (lf 200119438377004) (lf 13557252170) (lf 200119438377004) (lf 200119438377004)) (lf 3211625))) (node (node (node (lf 6198790635083801870468) (lf 7600833256674315042832) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16174686383) (lf 9372081013107238862932) (lf 16174686383) (lf 16174686383)) (node (lf 16174948559) (lf 1125974681820938248) (lf 16174948559) (lf 16174948559)) (node (lf 113643749955257345633878072) (lf 127553684439082) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 7600842271574581174406) (lf 9371864809538799108124) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 4094009373) (lf 1157515273717448718) (lf 4094009373) (lf 4094009373)) (node (lf 122610245066907) (lf 9076536751577721241612) (lf 122610245066907) (lf 122610245066907)) (node (lf 1056889) (lf 9076897052742051069988) (lf 1056889) (lf 1056889))) (node (node (lf 999903581619609754) (lf 9372026945722454507560) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 125908377247941) (lf 141301338374180) (lf 125908377247941) (lf 125908377247941)) (node (lf 1777825) (lf 7305658328797149446158) (lf 1777825) (lf 1777825)) (node (lf 3359035) (lf 945866985576153156) (lf 3359035) (lf 3359035))) (node (node (lf 101716168335497) (lf 9371900852629469298742) (lf 101716168335497) (lf 101716168335497)) (node (lf 120410416455883) (lf 1157562558757945448) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584161873) (lf 11140415526) (lf 7584161873) (lf 7584161873)) (lf 3277173))) (node (node (node (lf 42334217707533) (lf 9150503874056812068880) (lf 42334217707533) (lf 42334217707533)) (node (lf 11363716799950966136868) (lf 9372081032898448162936) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 1531287651155116117) (lf 9224281838754483224584) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 68727731871803) (lf 127557442945128) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 114910844559501) (lf 9150485867354883948574) (lf 114910844559501) (lf 114910844559501)) (node (lf 8523341871) (lf 2105498) (lf 8523341871) (lf 8523341871)) (node (lf 8389369941) (lf 7305793435686459179020) (lf 8389369941) (lf 8389369941)) (node (lf 3211529) (lf 9224254833649393369126) (lf 3211529) (lf 3211529))) (node (node (lf 160531650773029) (lf 7600977387255553949740) (lf 160531650773029) (lf 160531650773029)) (node (lf 113812943986823) (lf 1157559255793827878) (lf 113812943986823) (lf 113812943986823)) (node (lf 1908841) (lf 7453367389375915655182) (lf 1908841) (lf 1908841)) (node (lf 3162439) (lf 1044950575559278662) (lf 3162439) (lf 3162439))) (node (node (lf 1342104577880981547) (lf 8855401027962940342330) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 6241755211) (lf 7231763262812585050120) (lf 6241755211) (lf 6241755211)) (node (lf 68727597867093) (lf 16778215466) (lf 68727597867093) (lf 68727597867093)) (lf 3416479)))) (node (node (node (node (lf 9597689991) (lf 6862873421732043227152) (lf 9597689991) (lf 9597689991)) (node (lf 846773498580074636) (lf 9371927884122838220872) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912858300615) (lf 738675010411200520) (lf 114912858300615) (lf 114912858300615)) (node (lf 1135041811574325428) (lf 16510500982) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 7526974222789667537028) (lf 6420223625954293252120) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8120639543) (lf 1157560353292206088) (lf 8120639543) (lf 8120639543)) (node (lf 999917878962176198) (lf 90169349013516) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1144052309766652090) (lf 891802890870800420) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 972878685320454280) (lf 7896026211044618059816) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1548473) (lf 16778535034) (lf 1548473) (lf 1548473)) (node (lf 8523604047) (lf 9529802766) (lf 8523604047) (lf 8523604047)) (node (lf 3490077) (lf 1098986069003108394) (lf 3490077) (lf 3490077))) (node (node (lf 1324087980348211239) (lf 8855337970971087274030) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 99135754527527676485877768) (lf 1044942876494856260) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1117020815994978472) (lf 1126015365093998606) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3408225) (lf 1126034061355073652) (lf 3408225) (lf 3408225)))) (node (node (node (lf 110510650499207) (lf 7379409277394614468624) (lf 110510650499207) (lf 110510650499207)) (node (lf 3288719405) (lf 9372081008709192351820) (lf 3288719405) (lf 3288719405)) (node (lf 8191291231262545068174) (lf 9076536749378697986056) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140204310192311) (lf 1125990077131866148) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 96217938927759) (lf 6420178592157042720796) (lf 96217938927759) (lf 96217938927759)) (node (lf 1414197357364871227) (lf 1157536164304470028) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 16711885013) (lf 115459056828428) (lf 16711885013) (lf 16711885013)) (node (lf 115457138711704186634616894) (lf 8560181053094384680996) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 103914386186381) (lf 9371846801737359360040) (lf 103914386186381) (lf 103914386186381)) (node (lf 46734412161093) (lf 141303619993716) (lf 46734412161093) (lf 46734412161093)) (node (lf 106390194915959185433296928) (lf 1107970180258906126) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3506473) (lf 135254024044586) (lf 3506473) (lf 3506473))) (node (node (lf 22542605918217) (lf 9372026952319524274228) (lf 22542605918217) (lf 22542605918217)) (node (lf 8560262142083443769540) (lf 1157559258209747018) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 17114734799) (lf 16510042230) (lf 17114734799) (lf 17114734799)) (lf 3244397))) (node (node (node (lf 7379454317793767399558) (lf 9297933711458680799248) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11879653521) (lf 9372026971011221946454) (lf 11879653521) (lf 11879653521)) (node (lf 14027432081) (lf 8560172030501967134728) (lf 14027432081) (lf 14027432081)) (node (lf 136905641238745) (lf 891820488694218820) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 44531361882121) (lf 9372026939125384740892) (lf 44531361882121) (lf 44531361882121)) (node (lf 12685107373) (lf 141296773971982) (lf 12685107373) (lf 12685107373)) (node (lf 120410684874907) (lf 7453232280287582666764) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105593) (lf 891803990382428198) (lf 2105593) (lf 2105593))) (node (node (lf 270367) (lf 7527055302971760164908) (lf 270367) (lf 270367)) (node (lf 7822338331541218279556) (lf 1157560355171254308) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2900082) (lf 9002758783581515202574) (lf 2900082) (lf 2900082)) (node (lf 3375425) (lf 1044950575425060932) (lf 3375425) (lf 3375425))) (node (node (lf 128104984289445) (lf 9371909859828724056118) (lf 128104984289445) (lf 128104984289445)) (node (lf 129206375243915) (lf 76974940848136) (lf 129206375243915) (lf 129206375243915)) (node (lf 16175145137) (lf 14094221350) (lf 16175145137) (lf 16175145137)) (lf 3277175))) (node (node (node (lf 95117487743115) (lf 9372062961325334003728) (lf 95117487743115) (lf 95117487743115)) (node (lf 16443220149) (lf 1157503178686709768) (lf 16443220149) (lf 16443220149)) (node (lf 121510330785989) (lf 1126015364691345416) (lf 121510330785989) (lf 121510330785989)) (node (lf 13946306041455445950554) (lf 1099005862762938472) (lf 13946306041455445950554) (lf 13946306041455445950554))) (node (node (lf 7674638256168252833928) (lf 7896134291938117009438) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12819325087) (lf 1318954) (lf 12819325087) (lf 12819325087)) (node (lf 14832853205) (lf 9076680866765797359628) (lf 14832853205) (lf 14832853205)) (node (lf 3293453) (lf 9076689888258703278118) (lf 3293453) (lf 3293453))) (node (node (lf 99517413531813) (lf 9298077842039919706156) (lf 99517413531813) (lf 99517413531813)) (node (lf 7896134315035445444742) (lf 108862456250410) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500509225) (lf 9076680867865308987406) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293511) (lf 9224471024023693590598) (lf 3293511) (lf 3293511))) (node (node (lf 163831125229611) (lf 9298239979323086733370) (lf 163831125229611) (lf 163831125229611)) (node (lf 114912724082829) (lf 8559928836122088685576) (lf 114912724082829) (lf 114912724082829)) (node (lf 13724936103172250681428) (lf 134153572876356) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3359103))))) (node (node (node (node (node (lf 1138823) (lf 1080973874818842696) (lf 1138823) (lf 1138823)) (node (lf 4094009387) (lf 7600977402648716738632) (lf 4094009387) (lf 4094009387)) (node (lf 121509793800333) (lf 90169080578056) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905641205973) (lf 127556637229126) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 86321394720901) (lf 7526974227183351070744) (lf 86321394720901) (lf 86321394720901)) (node (lf 65424767508519) (lf 747686057956655112) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269854716114) (lf 78074720927756) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 139105067163867) (lf 1126035157108605046) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 5838725145) (lf 9372080983420424912926) (lf 5838725145) (lf 5838725145)) (node (lf 12819226783) (lf 17248600134) (lf 12819226783) (lf 12819226783)) (node (lf 16980353237) (lf 945866981818056716) (lf 16980353237) (lf 16980353237)) (node (lf 3408145) (lf 1098993768940339238) (lf 3408145) (lf 3408145))) (node (node (lf 125905424130181) (lf 9298122878036193493036) (lf 125905424130181) (lf 125905424130181)) (node (lf 44535120453701) (lf 14094180394) (lf 44535120453701) (lf 44535120453701)) (node (lf 132506789388489) (lf 9002902898769591320590) (lf 132506789388489) (lf 132506789388489)) (node (lf 3162443) (lf 1126015369120530506) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13356032135) (lf 6346382602065745772560) (lf 13356032135) (lf 13356032135)) (node (lf 25841409253391) (lf 9372062992111659581512) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027448463) (lf 115459056795656) (lf 14027448463) (lf 14027448463)) (node (lf 69827109511223) (lf 135256305746036) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1171471) (lf 8855211858086892765208) (lf 1171471) (lf 1171471)) (node (lf 8120639513) (lf 141297580081164) (lf 8120639513) (lf 8120639513)) (node (lf 5973401685) (lf 111060070252556) (lf 5973401685) (lf 5973401685)) (node (lf 8389566525) (lf 1107975676205809700) (lf 8389566525) (lf 8389566525))) (node (node (lf 120409073901723) (lf 7379535391378320605224) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515681) (lf 17248239658) (lf 1515681) (lf 1515681)) (node (lf 14967070879) (lf 127552879132686) (lf 14967070879) (lf 14967070879)) (node (lf 3227941) (lf 1044943972181000234) (lf 3227941) (lf 3227941))) (node (node (lf 96218610196615) (lf 9150548926545760272430) (lf 96218610196615) (lf 96218610196615)) (node (lf 110514274869385) (lf 1157562556342026308) (lf 110514274869385) (lf 110514274869385)) (node (lf 8389533773) (lf 9224470993237368012814) (lf 8389533773) (lf 8389533773)) (lf 3162467))) (node (node (node (lf 110510650499205) (lf 7527028265980833103888) (lf 110510650499205) (lf 110510650499205)) (node (lf 3288702993) (lf 9298276019115222040654) (lf 3288702993) (lf 3288702993)) (node (lf 7583965261) (lf 882780298319052808) (lf 7583965261) (lf 7583965261)) (node (lf 139654554370230) (lf 1044926383350677542) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 113810124955783) (lf 8855211860285916020764) (lf 113810124955783) (lf 113810124955783)) (node (lf 16845856923) (lf 1157560353560641548) (lf 16845856923) (lf 16845856923)) (node (lf 121510733439179) (lf 738667307521572876) (lf 121510733439179) (lf 121510733439179)) (node (lf 17114816703) (lf 9002920925262728740900) (lf 17114816703) (lf 17114816703))) (node (node (lf 990895282853224588) (lf 8855401018067335692328) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 178126521466949) (lf 1157516374705487908) (lf 178126521466949) (lf 178126521466949)) (node (lf 1826977) (lf 7453223274187839537166) (lf 1826977) (lf 1826977)) (node (lf 3260715) (lf 1108019656671526954) (lf 3260715) (lf 3260715))) (node (node (lf 89464347826477860678565896) (lf 9298077847537477845046) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 8560262142083443753096) (lf 134154512400417) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 17114456239) (lf 108862657576996) (lf 17114456239) (lf 17114456239)) (lf 3408241))) (node (node (node (lf 10403045515) (lf 7896026197850478526480) (lf 10403045515) (lf 10403045515)) (node (lf 1491124) (lf 9372026973210245202010) (lf 1491124) (lf 1491124)) (node (lf 120410953392339) (lf 945864782526332936) (lf 120410953392339) (lf 120410953392339)) (node (lf 9445854496202495295672) (lf 1126007669317910596) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 97316511015053) (lf 7527046288075924013086) (lf 97316511015053) (lf 97316511015053)) (node (lf 16980091061) (lf 1157552657113350158) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956933029675162) (lf 891789696731267084) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3318163) (lf 1107976775717437478) (lf 3318163) (lf 3318163))) (node (node (lf 1319069) (lf 7527109346167288709164) (lf 1319069) (lf 1319069)) (node (lf 47834058006599) (lf 1157532867514368038) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443580645) (lf 909805195020812302) (lf 16443580645) (lf 16443580645)) (node (lf 3522881) (lf 9224416979728653418564) (lf 3522881) (lf 3522881))) (node (node (lf 6789194545579406164104) (lf 9372062982216054931510) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8634004080183119200394) (lf 7305541231908302716936) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8255365235) (lf 13153894442) (lf 8255365235) (lf 8255365235)) (lf 3506553)))) (node (node (node (node (lf 9463472261) (lf 1144050657881211000) (lf 9463472261) (lf 9463472261)) (node (lf 97318390243469) (lf 9298077857433082495048) (lf 97318390243469) (lf 97318390243469)) (node (lf 990904631520952460) (lf 108860778528776) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104664461493) (lf 14094516298) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 112710479126669) (lf 6420178589958019465240) (lf 112710479126669) (lf 112710479126669)) (node (lf 16577405111) (lf 1157532865501102088) (lf 16577405111) (lf 16577405111)) (node (lf 119311441748167) (lf 7231763265011608305676) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204578791611) (lf 7453232293481722200100) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 5838921759) (lf 7379481348182792060968) (lf 5838921759) (lf 5838921759)) (node (lf 516153) (lf 2105554) (lf 516153) (lf 516153)) (node (lf 16980353181) (lf 1044950571666964492) (lf 16980353181) (lf 16980353181)) (node (lf 3522833) (lf 9076897053841562697766) (lf 3522833) (lf 3522833))) (node (node (lf 810742502202318980) (lf 9150666019036560490540) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 44535120453641) (lf 141303619682346) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108474212521) (lf 8560199055398266290190) (lf 128108474212521) (lf 128108474212521)) (node (lf 3342667) (lf 9076897073632771997770) (lf 3342667) (lf 3342667)))) (node (node (node (lf 40133852274697) (lf 7600761199080276983824) (lf 40133852274697) (lf 40133852274697)) (node (lf 11879702695) (lf 9150566957436944203852) (lf 11879702695) (lf 11879702695)) (node (lf 14966972619) (lf 738665108498317320) (lf 14966972619) (lf 14966972619)) (node (lf 13798732086666477846614) (lf 90170288586788) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 43433863667727) (lf 9371765728147973521432) (lf 43433863667727) (lf 43433863667727)) (node (lf 16711622839) (lf 88520081621004) (lf 16711622839) (lf 16711622839)) (node (lf 8120901705) (lf 135249326424076) (lf 8120901705) (lf 8120901705)) (node (lf 1153060609606975708) (lf 945863684893736996) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 981886983952629915) (lf 9297996775047603634216) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 2105505) (lf 141300532985926) (lf 2105505) (lf 2105505)) (node (lf 17114587343) (lf 738675010813853710) (lf 17114587343) (lf 17114587343)) (node (lf 3162407) (lf 115462277513258) (lf 3162407) (lf 3162407))) (node (node (lf 100067236446375) (lf 9372062977818008420398) (lf 100067236446375) (lf 100067236446375)) (node (lf 128106595147913) (lf 141301338652742) (lf 128106595147913) (lf 128106595147913)) (node (lf 200119438671948) (lf 1261610) (lf 200119438671948) (lf 200119438671948)) (lf 3309923))) (node (node (node (lf 110511187435657) (lf 6420241635954756255760) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879702701) (lf 9298239993616737894484) (lf 11879702701) (lf 11879702701)) (node (lf 7583965201) (lf 1044909887320309768) (lf 7583965201) (lf 7583965201)) (node (lf 66528306077753) (lf 107762474844202) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7600770206283894702214) (lf 9371765730346996776988) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4094124061) (lf 88521021964302) (lf 4094124061) (lf 4094124061)) (node (lf 121510733373595) (lf 945846091096817676) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105473) (lf 1098993768806121508) (lf 2105473) (lf 2105473))) (node (node (lf 105014032031887) (lf 9298140890235679752232) (lf 105014032031887) (lf 105014032031887)) (node (lf 125908377215173) (lf 891802896977936420) (lf 125908377215173) (lf 125908377215173)) (node (lf 1810593) (lf 9076536752677232869390) (lf 1810593) (lf 1810593)) (node (lf 3457327) (lf 9002902928456405270596) (lf 3457327) (lf 3457327))) (node (node (lf 128104447402149) (lf 8855364996966898057270) (lf 128104447402149) (lf 128104447402149)) (node (lf 181424653697099) (lf 141304023105658) (lf 181424653697099) (lf 181424653697099)) (node (lf 139654084542638) (lf 134151425392676) (lf 139654084542638) (lf 139654084542638)) (lf 3506545))) (node (node (node (lf 1155085) (lf 9150485859658302554128) (lf 1155085) (lf 1155085)) (node (lf 64325524299813) (lf 9298276037806919712880) (lf 64325524299813) (lf 64325524299813)) (node (lf 119861130453186) (lf 8560199052099731406856) (lf 119861130453186) (lf 119861130453186)) (node (lf 69827377979451) (lf 1098987171065266246) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 114910844559503) (lf 7896026205547059920926) (lf 114910844559503) (lf 114910844559503)) (node (lf 4228341807) (lf 1261601) (lf 4228341807) (lf 4228341807)) (node (lf 6241869901) (lf 1098955282677317644) (lf 6241869901) (lf 6241869901)) (node (lf 3482023) (lf 8560172046994641551398) (lf 3482023) (lf 3482023))) (node (node (lf 29140078370853) (lf 9150485875051465343020) (lf 29140078370853) (lf 29140078370853)) (node (lf 179226167279687) (lf 141301338390566) (lf 179226167279687) (lf 179226167279687)) (node (lf 16443547813) (lf 1107963581577904142) (lf 16443547813) (lf 16443547813)) (node (lf 3227973) (lf 945866985710370886) (lf 3227973) (lf 3227973))) (node (node (lf 8560118009301034123400) (lf 8855355991966666555450) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5436448843) (lf 693632417067548680) (lf 5436448843) (lf 5436448843)) (node (lf 66528306159669) (lf 15570108458) (lf 66528306159669) (lf 66528306159669)) (lf 3277179)))) (node (node (node (node (lf 13221601413) (lf 6198790635077291409424) (lf 13221601413) (lf 13221601413)) (node (lf 96768634421388) (lf 8855419050058031251528) (lf 96768634421388) (lf 96768634421388)) (node (lf 52232104534087) (lf 134149546344456) (lf 52232104534087) (lf 52232104534087)) (node (lf 1135043461982748852) (lf 137452510462026) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 112711552835717) (lf 7895918115857467949080) (lf 112711552835717) (lf 112711552835717)) (node (lf 16577388711) (lf 1044923633363648520) (lf 16577388711) (lf 16577388711)) (node (lf 135804653068499) (lf 9002650696090946486284) (lf 135804653068499) (lf 135804653068499)) (node (lf 1144052860663447738) (lf 9076545771971115532324) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 118757994471560) (lf 9371729708147047514152) (lf 118757994471560) (lf 118757994471560)) (node (lf 1564849) (lf 17248977012) (lf 1564849) (lf 1564849)) (node (lf 6376087583) (lf 10335928334) (lf 6376087583) (lf 6376087583)) (node (lf 3490073) (lf 909834881834975274) (lf 3490073) (lf 3490073))) (node (node (lf 1026919682631049348) (lf 9372062976718496792620) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 48933166948361) (lf 1157536168062566468) (lf 48933166948361) (lf 48933166948361)) (node (lf 1117024664621449416) (lf 1044950571801182222) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3539285) (lf 1108013065775792232) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1188989886728962057) (lf 6346391609265000529936) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11745419407) (lf 9372026965513663807564) (lf 11745419407) (lf 11745419407)) (node (lf 122609439662223) (lf 945846090828382216) (lf 122609439662223) (lf 122609439662223)) (node (lf 140204444672215) (lf 1044925283839049764) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 113809185431691) (lf 9372026936926361485336) (lf 113809185431691) (lf 113809185431691)) (node (lf 12416524441) (lf 891801246301208588) (lf 12416524441) (lf 12416524441)) (node (lf 16711885015) (lf 84671790923788) (lf 16711885015) (lf 16711885015)) (node (lf 2089087) (lf 9224254832549881741348) (lf 2089087) (lf 2089087))) (node (node (lf 1279072875734892573) (lf 7896107275837910876200) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 1663171) (lf 14094123137) (lf 1663171) (lf 1663171)) (node (lf 778321) (lf 115459056844814) (lf 778321) (lf 778321)) (node (lf 3309863) (lf 1126010965704917034) (lf 3309863) (lf 3309863))) (node (node (lf 1384489) (lf 8855355988668131672116) (lf 1384489) (lf 1384489)) (node (lf 119310502109321) (lf 1157562556476244038) (lf 119310502109321) (lf 119310502109321)) (node (lf 17114734827) (lf 1720474) (lf 17114734827) (lf 17114734827)) (lf 3309929))) (node (node (node (lf 7379382255801213173892) (lf 7895981161854204739600) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879686313) (lf 8855419057754612645974) (lf 11879686313) (lf 11879686313)) (node (lf 14027448465) (lf 7305793433487435923464) (lf 14027448465) (lf 14027448465)) (node (lf 136905775554793) (lf 134150754304042) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 7600842271574514024582) (lf 8855401011470265925660) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8389107757) (lf 747686058359308302) (lf 8389107757) (lf 8389107757)) (node (lf 138003676356811) (lf 9224110704167666089996) (lf 138003676356811) (lf 138003676356811)) (node (lf 1056881) (lf 9224471005331995918372) (lf 1056881) (lf 1056881))) (node (node (lf 8191210140627843104910) (lf 9298275998224501112872) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 117111747289221) (lf 1044925284308811812) (lf 117111747289221) (lf 117111747289221)) (node (lf 2105553) (lf 7453232281387094294542) (lf 2105553) (lf 2105553)) (node (lf 3473723) (lf 8560199085085080240196) (lf 3473723) (lf 3473723))) (node (node (lf 128105521160359) (lf 8855401025763917086774) (lf 128105521160359) (lf 128105521160359)) (node (lf 113813212455051) (lf 1157560360539963508) (lf 113813212455051) (lf 113813212455051)) (node (lf 7584161841) (lf 107763280150566) (lf 7584161841) (lf 7584161841)) (lf 3342709))) (node (node (node (lf 42334217805837) (lf 9371864802941729341456) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416622757) (lf 141300398063649) (lf 12416622757) (lf 12416622757)) (node (lf 12544308438262711230532) (lf 1044950571398529032) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 69827243696219) (lf 134154512711796) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 7674566190327676371080) (lf 7600977379558972555294) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8523341855) (lf 11141390374) (lf 8523341855) (lf 8523341855)) (node (lf 6241820701) (lf 945863683283124236) (lf 6241820701) (lf 6241820701)) (node (lf 3293449) (lf 945864784539598886) (lf 3293449) (lf 3293449))) (node (node (lf 160532187643941) (lf 8043699245025388494892) (lf 160532187643941) (lf 160532187643941)) (node (lf 118210990497927) (lf 1157560355305472038) (lf 118210990497927) (lf 118210990497927)) (node (lf 66528037642313) (lf 945863683417341966) (lf 66528037642313) (lf 66528037642313)) (node (lf 3211591) (lf 1098993771087822918) (lf 3211591) (lf 3211591))) (node (node (lf 1342104577880981547) (lf 8855419042361449857082) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 5167996941) (lf 7305550239107557474312) (lf 5167996941) (lf 5167996941)) (node (lf 68727597867061) (lf 111063828348996) (lf 68727597867061) (lf 68727597867061)) (lf 3441021)))) (node (node (node (node (lf 11208302727) (lf 7526956208386795044880) (lf 11208302727) (lf 11208302727)) (node (lf 1433647) (lf 9150666034429723279432) (lf 1433647) (lf 1433647)) (node (lf 14027448523) (lf 747682209665957896) (lf 14027448523) (lf 14027448523)) (node (lf 9298276040562678857908) (lf 16778936442) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 7527046280383705464964) (lf 6715371531134182948888) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3825639465) (lf 1157562552315494408) (lf 3825639465) (lf 3825639465)) (node (lf 1108007568621101266) (lf 91268860657676) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2072701) (lf 909817289648717860) (lf 2072701) (lf 2072701))) (node (node (lf 102815008792731) (lf 8855256902879259574312) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548465) (lf 17249026170) (lf 1548465) (lf 1548465)) (node (lf 8523603999) (lf 107761669537806) (lf 8523603999) (lf 8523603999)) (node (lf 3522845) (lf 1107993268392067114) (lf 3522845) (lf 3522845))) (node (node (lf 161631296618535) (lf 9150485876150976970798) (lf 161631296618535) (lf 161631296618535)) (node (lf 99135754527527676485861384) (lf 1157552660737228868) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1117024664621220008) (lf 9003056021156922195982) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3440993) (lf 1126035160866701430) (lf 3440993) (lf 3440993)))) (node (node (node (lf 92919001325703) (lf 7526983229984559317008) (lf 92919001325703) (lf 92919001325703)) (node (lf 3288719401) (lf 9150548944137946316878) (lf 3288719401) (lf 3288719401)) (node (lf 5436465229) (lf 747672307753074696) (lf 5436465229) (lf 5436465229)) (node (lf 139654621749462) (lf 91269800214566) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 113810124972175) (lf 7526983236581629083676) (lf 113810124972175) (lf 113810124972175)) (node (lf 12685107355) (lf 115459526590476) (lf 12685107355) (lf 12685107355)) (node (lf 14564368537) (lf 1044919785341386764) (lf 14564368537) (lf 14564368537)) (node (lf 14093889002893577273406) (lf 9076689887159191650340) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 121506572230797) (lf 8855355982071061905448) (lf 121506572230797) (lf 121506572230797)) (node (lf 1459212463857270853) (lf 135250265948193) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1827037) (lf 1125984578768420878) (lf 1827037) (lf 1827037)) (node (lf 3522857) (lf 137453047332906) (lf 3522857) (lf 3522857))) (node (node (lf 57727112241189) (lf 9372080995515052818484) (lf 57727112241189) (lf 57727112241189)) (node (lf 7969930299079227113608) (lf 1157560357721391178) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16174932143) (lf 16778477690) (lf 16174932143) (lf 16174932143)) (lf 3309933))) (node (node (node (lf 7379454317793767399556) (lf 9371720687753653223440) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16174686377) (lf 9298276023513268551766) (lf 16174686377) (lf 16174686377)) (node (lf 16174948553) (lf 9002893888271801679880) (lf 16174948553) (lf 16174948553)) (node (lf 136905641238713) (lf 115461875515460) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 82209907429036952849072140) (lf 9372080982320913285148) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685107357) (lf 882794047180668942) (lf 12685107357) (lf 12685107357)) (node (lf 138003407855771) (lf 945847190608461836) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105585) (lf 909818389160345638) (lf 2105585) (lf 2105585))) (node (node (lf 270365) (lf 8855220876281263800364) (lf 270365) (lf 270365)) (node (lf 8412634141899923931268) (lf 1125990077601628196) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925349) (lf 9076545759876487626766) (lf 1925349) (lf 1925349)) (node (lf 3408193) (lf 1098993770953605188) (lf 3408193) (lf 3408193))) (node (node (lf 101716168319113) (lf 8855419040162426601526) (lf 101716168319113) (lf 101716168319113)) (node (lf 129207314800843) (lf 6051162634893771505672) (lf 129207314800843) (lf 129207314800843)) (node (lf 16174948529) (lf 127554489745446) (lf 16174948529) (lf 16174948529)) (lf 3408249))) (node (node (node (lf 112709673787531) (lf 9372080975723843518480) (lf 112709673787531) (lf 112709673787531)) (node (lf 16443154597) (lf 10805641224) (lf 16443154597) (lf 16443154597)) (node (lf 134705007206611) (lf 9003056017858387312648) (lf 134705007206611) (lf 134705007206611)) (node (lf 13946306041455445950522) (lf 1108013062017695848) (lf 13946306041455445950522) (lf 13946306041455445950522))) (node (node (lf 253977) (lf 9150666011339979096094) (lf 253977) (lf 253977)) (node (lf 17114325179) (lf 2105386) (lf 17114325179) (lf 17114325179)) (node (lf 14832853197) (lf 9224254819355742208012) (lf 14832853197) (lf 14832853197)) (node (lf 3326221) (lf 945866983562887206) (lf 3326221) (lf 3326221))) (node (node (lf 95119098552453) (lf 9371864818334892130348) (lf 95119098552453) (lf 95119098552453)) (node (lf 927851487757353094) (lf 141300532297770) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1621361844068098120) (lf 9224254820455253835790) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3342663) (lf 9224480031222948347974) (lf 3342663) (lf 3342663))) (node (node (lf 1417261) (lf 9372026955618059157562) (lf 1417261) (lf 1417261)) (node (lf 121509793849541) (lf 9002650693891923230728) (lf 121509793849541) (lf 121509793849541)) (node (lf 13724936103172250681396) (lf 135253084520516) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3383707))))))
set_option maxRecDepth 524288 in
private def p38408 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43440be861ea1f71b6c36c89e90dba279c4ea85f50dbe27941968323158a16a430f896502fa087287cc6d90dbe27942278161100a01bc07187070dd61c6487388cf01060032873c6db0db2432c4f4473b8db21b7c4f286db13d2155c2a685a90b4e25944e490eb0e76439c208806f0122026443588cf02c6093427d82d921c21c1c87bc6eb0e3204e2875c6d90dba279c2a98329054e43ac87ad057115d43ce042800c8e771b6436e89e713aa1b6c4f485f50e762a6454d85670c291cee36c86dd13ce275425686db13d217d436786550fca1bbc39d87e10dda1c2436f89e50b4e27242d489650aae1534196832321d24384208821d06960ee40b68bd1038e187c0be8924a1c301bc048886b02c64382878c36f21df0d14876cfdb0ee943ae15282a7124a014c45750e984960934492805110d5439e36c86df13ca1b6c4f4834921cb169c4e450e3849a438622780e28fe71fd43f950df9f6a07ea86ec557065e0cb404880fca1b743641a346e18dc21c8c0bc50d98ee6435e3968178a1ab40cc0d050d38e561dc63cc87708fef1f8c3fb50d18db61b644f486dd13ce27542fa8b16a19f0d2430a50cd8086013400650cb89f6432616c8138a18f2c6c3258b12a18b0d0c3b5c55d0ed6430e3f487a6a183154c1978329023142fe163826aa17b15bc7fd4a2f8dbe1b7451785a714c542ee0338132a1731b7436c863ea16f018c0064ff587e63fd285ac5570aa6005c00783c6a04b1b6c36c869509be40ea39cc739204a0dba859c32d0636009c012823aa163019c00650af8dbe1b642af85c8a15b1b64297855aa157164c33350a984ae05f40f3507f8622194c83f876087070cd41c1509988b24262842c5450db24212853cce5044e336a852c453001a421c19983bea1470c6c2a28156a143048c006509f80c6027a83cd0790a791e6e29e90490ffa1e6a838d0710d8142760b382df05f20cc2447c0ad0156223a84dc24f043142661a483bea12f0944031800d0256425617d907a93370ccc2298523211e266c2ad83d509760d8a2f0c6df08be178255ac1a703cd2ace5598ab50661424e2a285470661424636f85e0a11f13f427f836291570f5421e4895912a02a445550898ebe0c427d9c55d1f6607e24cdc4532112156a479c3d5081923b647980ad015623b2479c8f30152266a846c33306c141c68388310a11705f40f847598e3a0af43788758a1130e8c21e5087866a0dd40065085887a168c2e5508380c6026a840c6f30f4941fe37687e0a0fb14f438c87f50f3941ee0d3823aa0f31e7483bc7f50f251e8637887a10a7941d62a0843ca0e70dd401450718eba1ff63ff87fca0df07bc01383c4a0db15241e3506b8ad20d82834c2c520cf0a4c1354b5f96be2d84198506582d2415c2a983308ea704ec13a871b0fc61d4a831c2e304ae0cc2830c571081104560b48114a0bf12ec22c8349078d2bde57b8af9066141760b2816911152d9636385ca96c72d8c5b28330a0b7009c0064aff95fa2bfc1984ff1879e3fc40fd50598a0a122282bc1690235054e0b282fd02a51c0638087eb0f111cc62ae8731033d41567d68788a0a702cc39987038fb61c0a828c5710ac9413e36186468eab1ffc3aa504d8b421592825c33506f51b06368851d0d81412636886c0a08f1fd438c47638dae176418887cb0f9a1d8a822c7db0fd9410e19983a506f51f162b785648f231f143ff8790a0831d043ddc7e90f7540fe7f883d0a07b1b843dd85ae92c31b6c4b089a2925b17942ae492b865a0c8c00c80170439249e36f86dd125a249c2bb892aa07706643d5c6df0db61b64196831b0b421a5434b84c5057617242e58413043e08ec21987aa8efb1e643be47ab964e40bc59847458f561b963728744a073087c0fe5037844e07f281ac19f02ee40ce802872ea03b0184804474b8dbe1b7480e46e98dd21d2a818c74b06861ba43b9502f87a640b67f881fca0573f8c1b650298dd21ce2813c73906e24096374877ea04700440c9502188323fe280fc6df0dba165c2cc8385036e0db40cf877d0f321cda4f0c6df0dba15ec2be89e0a03b15ec2be8a58a037004c7e54ff99ff215723c5c7db0f151cb6374872ca0330cb41918065002e100410a80a2a02f081480ac179202740143a05011836e1602807c3a50b2d40362ae87318e621fac3d4500b891618fa804c0170019401e2408614a00b1fa439150038dce0f427d8cfb10f15400601e80fa9fff039400e8ffd80c20342524c62914913fee36e86db04fe185a7fcc7af1fa71e341e949618dbe1b6c7e989609fef0fc47fac3d11fe73f741a14ff18e921e363cc878c9fdf2d4c0df8bba9fdb0fc41e846e78f1a157437387ae9fd701847f4c02500193f9e1e98fe586e23f8e3bb87889fc30fc47efc3d1068e3f763c38fdb8fd21daa7ecc6dd0db2126431f4fd780c203940684fd58e620a140d14fd38dbe1b6c2d585ad135525864b085a712bd1b8e3a186e30e62067a7e8c28b03413f3e00785631f9b01847e5c01d00193f26030800c9f8f0fc41a34fc5840a05e27e1c55d06e23f063d487778fd61dda3a2c74503f53efe2ae8fb303f93ef63ed87449f771b947dcc7ab0ab93ede24e863e9f6b15747d9c7451f631f6c3d54faf8e863eb63f587309f572e340df8b489f530a5c3204fa78896092c2bd85d89f4b155c2a983730779) (ReplayFast.packedGroup 6 0xa6c52e81090699449636f86d90aae0cbc196837900420ddc52280fb144621ec01780ab14f9448e2b58596a243154c1978329001e047283ed07d0271447e54d838d17453f2e0348fcaa20b15ec88250fb8dbe1b6411b85ca85430a8432a49b3a1f626cc5ca8393173d447636f86dd036e15e42cf8bd0a217165c0218598927b1b7c36c893d0aee442a49ec6df0db224f4511508b865a0ca484548fb8af223ea377c6ef0e15446e2a98545065e0ca418d9057003a05623fbc7f70f29446605b800c827704443fa813a8fb31fac3ec5117850a18d288ac0632145444e4f290eaa22301f400650ff8ade185a87dc9b3073243ea875c6df0db61b6487590ff14e5443e1368616a1a70194006417182e2434c1a2510d81fa21ea885c57d12a944262b78194a1eb256c2bb90f4a20f2e941f88bbe927b15e449e510580622a62881c6db0db21b7453a86df14e6155c2a983c7145215dc0178a988c53128c36e86db0db229d43148a60900b1b6436f8804a2031b6c36c86df14e60cb4191821d21ff16ac4cc50eb8dbe1b6487550fb871a2ec287cc6df0dba167c36c8a71116e2554511857d21eb00cc54c50eb8b4e16b44c950e98dbe1b742ab8553077e165a872c24d21c3113c2ec4a3b8dbe1b742cc4a378bee2c5a508c3b906bd26e61a3897fa1a605da4a1c6df0dba07642cc46f38de61c3a47dc02d153109d613a89e521e92356007800c84eb1b6436d8a3d0dbe28dc13a90e090133f042ae4275a17a23540c586dd0db228ec36f8a3704ea250c2bc88090db628f447d897f0d4241345ea47458d2e157415d874492ff1b7446a818b0dbe09d42cc48fb91aa062c36e86d914761b7c51b8275128615e42cc8bd091ab1b7436c8a3b0dbe28dc13a89430af2434400a86db147a26e40ca85f70ade15ac5e8427582da1b6436e8a3b0db628f436f8a370d9e09d450884af0aee16a44bf817d137217dc16982a104e3195413887de8ea71b7436d861684eb1b6436d8a3d0dbe28dc87486d90ea6014443b86dd14761b6c51e85f704e91d4e36c86dd14761b6c51e86df146e43ac3a9475f8aae0cbc19680a50146018407d4753a1a20054037816d0dba1b6451d86db147a155c197832d0ebe21dc07d806111f6235405184fb05b205f44dc82a102be1d4a47dd0d10db21b6c51e86df146e0234870475f8db21b6c51e86df146e439436c8275137109c6375875104e109d636e86d914760a8436d8a3d05a61b7c51b844f049a058c868806f02da1b3c2a2832f063609d43a886eb0e0e1d7c06f8311014e05240ac88faa0df155c2a9832d0652010c83750f7804e07ba87ac6d90dbe28dc36d90e1147943ae2fb90e9a1ca26e2873c557065e0cb402880fca1cb05f4870c5a912fd43762b586df0dba073c2cc50d186460cb436c86df146e1b6c51e85a9043225fa7d8c55d1f620f3a7e5c02300192a461a190d302e91fd638c87f50e212a3e37787ca93cf0cb419189e70312003c10e49e7865a0c8c00689e502fa016403e821893cb0cb4191821493931b7c36e859900a6165a4e2c6dd0db219024d9ca91151e0e2c54c4965802a0032467c3330dbe1b6419683290aea25942bb857d119e25524b2c57506661b7c36e86d9065a0ca4538857b12b2233e39d8023001a22be00c886b802607c239dc32d065207a40f780111f950d3636f86db0db227a44f289650db21b7c4f286db13d2439436c90c1115e058436f89e521a20d3403780990122233c435824d21c21c1c375871921cd0d3686886d90dba279c36d89e90e7617dc4d990c1115e0a9c36f89e5069a27142bb84af0896155c2a6832d0646104410e833b02da05f41cf89250f0a092c0e387818de61cfa39dc6d90dba279c86088af054e1b7c4f2834d138a15dc257844b0db627a436785570a9a19542d387e513921bbc3c090d1073e1cec19d8410a1a31b6486088af069a2714015802f21ba21aa4eec1e303251cee03786d90dbe279436e89e7069a27142bb84af08961b3c15386550fc21bb439d81610e12233c046886b049a038a39dc06f0db21b7c4f286dd13ce0d344e28577095e1b6c4f4873b0b4e21ac04889c892cb16a44b2434d8db21b7c4f286db13d20d3487249d58dba1b6c2b68614900b155c197832d01f6187e05c84a98176173a1a6c6d90dbe27941a689250c3e00ac36d89e90aa60ca42d4896521ba21ac01690f4869b187c01586d90dba279c36f89e50db627a440285570aa6153419485a921d6259486e886b069a102420883c7077e01940378097013215d446784a90e7617dc4d9905b215112a636c86dd13ce201425489dd06ee003239dc6db0db227a416c84fb02c61b744f386cf0caa43dc3ef434d8db21b6c4f490eb0dba279c367833b069227542fa84ad09ea0d342ba86550fbe1bac3c98476869b1b6c36c89e9069a1b7c4f2861f005616a44b288050aae154c196832906460f140f7802721e6086230fc6d90dba279c36f89e50db627a42ab8553065a0ca439d85750af2249486883c703e216a42d3857112ca27240be83491366187c2fb8a9aa1a31b6436f89e50db627a487286d90dbe279436e89e70e7615e4492805110d6014c457804d008643a440285570a9a0cbc19190f9082210341a4834b21f643444b28071119e051487ec06b0019434636c86df13ca1b744f38579124a1b6c1968323043a)) (q (ReplayFast.packedGroup 6 0xf761028b58831306241ee8335210e1e542b686dd0db61c4430a47fb81121b6c36c85a900e2237a3fac33500260e9c1af47dfa10e1e562ab87518a9a104238ec56d13251c6e36d86d90212298238cc7fb0a6b1e8c38e41898dda0f7419a8535001a06243a9471186ae0032376c32d064615bc10e4517843e173a1eec5170dda421c1eb83dd0a211bb62ab854d15e91bae04486dd0db2280c2bc89308a6f15b42b24535865a0c8c10e4517865a0c8c10c45118dbe1b642e440cb819620cc03b885e819701cc03a88c881131b7c36c854d065e0c8c04480cb028e237223bd0c7001909ce0338fe88197032c04485570a9a09cc20690d084e70c8c044832d043243aa124cb31048f0fdc55340cb8db61b6436f8a7305b213ec36e8a710aa60cbc19482470056032c52890c9095a057c15381110fea04da065c24721f21b7c36c80cb14ce137403585530a9a121436f86d9101a154c2a2832f06520c6c009800d003a00840ac849d1206297408390c8848f1b7c36c824704922942123c6d90dba1b7c538832d06360c8c1949065116e0a9c2588557065e022407e887b0db629cc16c84fb02be1b3c2a985f5048e04dc375871b0e221f7c37681110caa1e54017857508ee288c19d83c684931b6436f832d06360c8c1949065116e43e40658a6709ba01ac40685530a8a09cc0068249093a1c6452e8107120509ce36c86df065a0c6c191832920ca22dc2ab832f011203f443d90f90196299c26e80dd144600bc54a40dd8aa615341a88484819743e403586db0db21b7c53982d9026a203436e8a710d9e154c2a2832f065a0ca4191831b098a037429a85370a26145c2888a45120629740ac80a7017e032c063842d10f626b424e84a304821884098800d08da28dc8869065116e44a415385750ca619043ef82630dd626f43a885f704e544360af86d90dba1b7c53886cf0aa6153419783290056004c070811909121c2445b85e90dda0a9c3f086508e33151418d832f02b21b7c36e86d90aa6446c0128023116e127431f912681bb022436f86d90aa60cbc1948119154a22dc36c86dd0dbe29c415384b10db629cc16c84fb02be02243678557065e0cb409b87190dd61c443ce81110a7a00ac06e910ca1f31b6436f8553065e0ca486486d90dbe0c6c2a2832f02aa03fc48150cb86460cb41099086a193046445b43618ae20d82863c5570a9a0cb4191806b200f086457ac40d210d1e4e034800c848f1b6436f8557065a0cbc04480fd10f61e4c38c86db14e613ec0af86dd14e215342fa84ad219211dc039833b08224342044c6df0db20224123880d001a018c57a4ab5a18e2c5a51bc6dd0db23ea24ffc215014904ee0b0813a93271b7436d9006847b155c197832d018203ea044c6d90dba1b7c53890c1116e00544c985e9054e12c4367832d001e0ca487c81f10aea19543f086ed0ec2159c3a9823d12060224082834c93271b6c36c86df14e61b745388329064628da11ecad9048e1b6436f880d001a005436d8a730dba29c41948323146e445485e85e90db21b7436f8a71218222dc15384b10d9e1514197832d06520c6c00790f903e215d432a87df0fc21bac37687190ec2022413581550db21b7c86088b702c201bc36d8a73023e432c46e4089956a1b6436e86df14e2430445b82a702c21b6c53986cf04c606944ff89ad05a20bbc1888241047a21ec0448992a1f3003c86086df0dba43e485a85670b31445685e8ad9048e430436f86d9101a1b7436d832d0652185c2b3800d001e42d40f890f8a147447c5d94ad9865e018488a4ab5848e1b7c36c880d15b2003436f86d9065e0cb418d806100c62ad411d90a3135a240c054887b00fe01f4843d0eb04e92b6636c86df21821b6c53986dd14e20cb41948323002a003c0f390f9216a16642b38a37850628dc4de4ab58db61b6436f8a730a9a1514191831b00c2018c0328ad920760b242748aed13fe19d4533461f8ad2165a123c6d90dbe091c30f86d90dba1b7c5388557065e0cb418d80fb003e00f401d893d0b3e2b9c5b9823b171a089c4d649558dbe1b642ab90850b9d1bc636f86dd0db20cb419485970abe15ac55a85ca8893173c138c32d063641ea124c6df0db21514197831b004a05644819125020e2972123c6d90dbe21ec00380010dba29c486088b7054e12c40b086cf0aae154c2a2824722561124221844d04ea2914511908704922554016811115021c5c00e801f0de210f43f38401224e44b41de424980021b7c36c8007210e1b6c53986dd14e2154c021906f2132163c52885f50c2a2c5a123c6d90dbe430445b832d063609041248247135a25544c981a704e22a0400e823aa25b18842ba8652a2571b6436f887b000e000436e8a71218222dc15384b100de1b6c53985530a9a0cb41948713005600bc0168a2312aa44b40f38271013e44ac2f485f514a20d24244512ba17a2c5a138c02b06520cb436c86df005a255489681e702da00bc511906f0aea1b7453882a709621b6c53986cf225642a44de85f704e144b636f86d90a8a0cbc18d8023034e2b340ac89ad0152240a895c6db0db21b7c539854d065e0ca419182d905a60b4446e89bd13fe050c854811f0046069c4818acd015226b2389c1610222038c38987e30e1144a62ab8553065a0ca40f783c521f1449e36f86d90aa61514194831b0946) (q (ReplayFast.packedGroup 6 0x93422780de81bb1b6436d804901ba21fc044824d0d9e1b6c36c86dd14ea17a486088b9054e0bcc2ba84b10caa1f843f187c921c103761978557065a03f400e80f880930bcc2ba86ed0bd21b6c36c86dd14ea1b7c367832f0a9a0c8c06e80490e221d4c0a388df0e7a22e415384b10caa1f843f1870909e6439c2cc44f382be00ac04486db0db20cb4191887f00aa093422781e309e51cf636d86d9064615341978753028e237c0af82f301ba1c441dc802b0aea1bb436e8a75065a013c029887f12b60a9439e807113323fec109473d8112113c12685570a9a0cb419180e30e1a1e8c39e81c702da087420890868ea70bcc06e8711005615d436d86d901121b3c03787531172013c43f8163049a113c07188330e191d4e03780dd00560bcc2ba85e90db61b6436e8a7501121b3c0b082a7096219543f087e30e121d4c871887e8ea71b7406e82f30e221bb436f80510b311d36083870589462982025c6dd0e09012606e802b05e615d437685e90db61b6436e8a751022022436f86cf065e1534191800f0ea6051c46f815f009628a42cf844b095e012402288b910fe0a9c12686550fc21f8c38480e300e2279c4cc404b8db61b64191854d065e003c0a388df02be004401582f30aea17a436e8a7501121b3c196804b008e22e443f82a70962093422786550fc21f8c38484f381c601c410e899881bb1c442ab85530e9a03741df818986a2275206ec74d0e221b6c36c86dd14ea17a419783290aa6047445c82a705e615d436784b10caa1f843f187610f3e05843768089065a062451d80150ea6079c30a80dd09e61c6c4f48263034a28144d8824305de0c4416782cd11be024c4cc44f381121b6c36c86cf06e6119c5258a6d0882144c29e84f309de237c04a8a3c8e9b1c4436d86d90dba29d42f4832f0652154c08e88b9054e0bcc2ba86cf096219543f087e30f3e0584376881101121534191874d03120e943ff83731496110430a848508ce29b4006851300c614f40a184f311bd1ffe179874d0e220e940c486d90db6154c37688110dba15342a286150aca1214006846f00ca018c2d084e88e9b1c4436d86d90dba154c3768557077e3fec30a8349222628f2388c6dd05e61bb4382c6df0b2d0bce36d86d90dba29d44088089065e154c2a6832906460bcc0a1814700c61c14388811d11721d345148577153200bc43f808700191d3636d86d9065e1c14191854d05e6051c0a18063102242d400647118e0a0c8c2a6832f05e6051c0a180630db61b6440888d48e0b1b6c36c86dd14ea022446e870500421b6c36c86dd14ea02242ab8553077a010c38e88048e0b1b6436d90c111721b7453a8089065e155c2a9832d0e2228a483783c512b6009447d80fb10fd0bce36d86d90dba29d4044832f0aae0cb417990c111721d343888705145203f4837887f11f6256a3a6c6db0db21b7453a82f30112008446e85570aa622dc1de47058db21b6c17990c111720004003832f0aae154c19687050e2228a41e28993004a03ec04e47118db21b6c36e8a7511920222382c6db0db20cbc2ab8553065a0f1c8818a2910fe26cc01280fa85e71b6436d8711137e1b7453a881101120cbc2ab8553065a0ca445b82f3023a0f1c45c8a29220615dc4d9887f1532062407d803300c2256c0f8818300190bce45b86d90db6237c0af85e90dba29d440880890d9e155c2a98329063600ac4d682a709622c4c2bb85791452256c1de804d00a2062443f806f049a113c07187050e1a1ffc3d1874d0fce1944310800d15b2241c083810514c227a47d2829b034a292c0cc89b101560bcc115407d801a01f403f8903920626624d6c6db0db20cbc2a98329023222e24c9c6ed0dba1b6c8674931854a0a9c4ad8053117122de38e8b0e8e2f1f9c3d18717022120164ad857917891c4637686dd0db6443a376c6db0db215bc37689e513311bb636c86db0e22184c4df856f0ace1bb4402856d0dba29d4408832f0aae154c2a6832d06520c8c4c988b70286018c0068021003e0ef40f4893093271b6c36c86dd14ea155c2a9832d065207c41e3893192b624f449848b78dda15bc2b3880503fe15b42ab854d12061024032809b0db61b6436e8a750112264c46e47118ade159c37688050e2222da4c9c56f0ace1bb440286db0db21b7453a8089007a014445b895b0c2615e44df893182de2d62481c6db0db202243efc5ab14791bb62b686ed0fbd201636d86d90dba29d4044832d065242d4890800f145222e40f890f48e23159c2b786db0db2240c0108711100a21fa481c6db0db21b7453a85670ada02242ab8553077a237651488c98aee2c4a45bc56f0db61b742b3856d0db229d440880890aae154c4f2800d133222dc1de8a290aee2d641028b8c916f22dc36d86d910220ca436e861908da157c19785530a9a15140c4806515b2018c08c890709d222e4082869704c627a245bc5670ada1b6c36c86dd14ea02242ab85530a9a121452a8b130aee15e4514895b077a0f1c0298051005622e443f8043049a022422786db0db21b7453a82a7095a0624037871287b70f6c006487b8ace159242fc6df0dba155c2a2843d06ea165a419c7a3101b1f3c2ec479581121b6c36c85570aa60cb419481f1078a256c8828a288e231b6c36c86dd14ea02241978553065a0ca4013802103d2046c4ad88fb1171) (ReplayFast.packedGroup 6 0x151418d8159120e02ac5258373020e2982041c0490dda2c5a027c0390db61b6436e8a7501120cb41948b130af2013c4ad40818db61b6436e8a75011228a42bb80811626022436d86d91452112c36e8a75095e00f41b28577073a1e0c3d187e70072012436f86cf06520c8c2cb856905061bb415089be81031b6c36c8a29065e155c2a9832d065200ac07d887f005e046c45c404b95d22b9c3258aea807300f436d86d90dba1b7c1978557065a00e443f80fb0102448c0414039807a012c04086db0db2012c008813b0112036401c86dd14ea204451480590aee078c23b8b3a827700ac044844f049a058c01e83650db61b6436e8a7500de038c38787690f0a04ec5148577095e0e7209dc03d0103012436d86d90dba29d41d7808081071b6c36c86dd14ea0124040cab51fb22c3a025c03d0072012436d86d910220cbc2a9854d0a8a0ca408e88b9010200540258a29150200b44ad807d21ba0e9457c8489161e0034236806300ca40ec274407d80921b6c36c86dd14ea0cb41948ab5146e07ba025c6d90db60cbc1948553023a020c45c403d82761b6436d8557065a0cbc01e80fb10fe1b7c36e804b0f2a15a42cb86df0db21b6c2ab832d065e00f407d887f00961e5409d85690dba0e7c2cc857500fa0224227824d14ea1b3c2a9854512aa17640d287cb13d21f3414e90cb0fca426452a84ad0ca61884314439f82761b6436d8557065a0cbc01e80fb10fe1e542b486df0dba0ca4152c1e70b31012e2ab832d007a154c18d804b078a43740e3c23b12a9012e03e86d90db6155c196832f007a03ec43f86dd14ea0224514857700962b9c54c80db1585012e09d8571009504ee03e86d90db6155c01e86df0dba154c1df813b1452448c4d9413b8aae1b6c36c854d0822440451e4081954a2a0406d8acc80fb00f401c86db0db220441978545063601f44838157010242da047c40100ca027203ec6db0db201f40378557065a0cbc01e80fb10fe1b7453a80890aa61514194811d1172023c19d813b14520f142b48acd160e02a40558a4b203e10f457c90dd203104ee258844f049a058c2bb802f01c60e7c38787690f09023e36c86db065e0ca42a9811d1172155c1df8a29010700bc540408180921b6c36c85570aa6005c00a83bf0dda428c514407d80721b6c36c881100fa003404a8093120501f636c86db0112020404187df133100f636d86d90dba29d4044802b007a15dc2bc8a2912b61bc40298051117221fc15384b1089e1c4c36c86db01121b7453a803d0aee28a42bc895b00a221fc02685570aa615d41de803900fa01bc36d86d90dba29d40248811011e237c3fd8073133228f40be8349137e29542fc8b16811f0cbc2a6832308ee051203ec0890db21b6c36e8a75007a15e44ad8575065a0ca4027c1e900921b6c36c86dd14ea28dc55a403d8db61b6436e8a7509e624c427986f1007a0ee402786d90db601f443f81630056023c3d1870d01c6071c3e887690e7e1f2c3e687e50dba29d4367813b12b6014c0f188b909621bb432a41c781121b3c2ec413b80de1b6c36c85570a9a0cb419181c702da104410e8a3d00ea2662047c4f3009e1bc404486cf101901f627980390db61b64408832f0aae0cb4023807d01f1013e01586db0db21b7453a8089065e155c196853b0a72113c223887f147a03e4028804f0122023c037895b1172266446f82a505aa04ea01ec5570aa613cc1de801300791bc604486db0db2092c126895b00a221fa376c0490db61b6436e8a750aa615341948323050612244df85f914a913ce36c86db218222e42a2831b065e05644838a2900561c12020c43d007f08ec2e7403d8db61b642a280391022155c5738bb11676003403584f280731b6c36c86dd14ea0224367832f0aa6151418d80411452112c2bb84af0dda00ac0108159120e00f45d88705117200e401f887f12b6093415285d90f961f343f286f10ca51c160ae86db0db21b7453a84af011215dc36785530a8a0a9c0838a610946188438b8652807b1b6c36c86ed004200ac04486dd14ea0104514857708961b7c367803d0b3e21fc01f824d1172176436d86d90dba29d415384af011215dc22586cf0aa615143e587cf0f9a1e8c3f287830ca60e74378c621091a1c12376c0890db61b6436e8a75008228a42bb832f0aae154c196832901f621fc08d88b9005e037454c44f3977610f420c8a4a81bb1b7c36e86f10b3d010636f855709e60dd402086ed21090106279837501121b6436d80dd10fe113c12686dd14ea1b3c19785530a8a0c6c021804102b2256c45c89070af20a9425885d90f961f343f286530c421d32376c6df0dba155c2a9832d06360f141df856920f61662279c6db0db2292c27980dd10fe1b7c19785530a8a0ca418d811b02b222e448380ab14fa00b42e7827112b513ce04484410db21b6c06e887f049a058c36e8a750d9e0cbc2a2831b0056010c0ac895b120e15e405585d901c20bce3e787a30e1903761978557065a4002024c6db0db21b7453a80890d9e17a417985750092430445c82a7096219543f087e30f92037401e90e510fd00f636f86dd065e155c19680fb007a00ec2cf40dd81ba01bc36d86d90dba29d42f48049218222e415382f30aea1b3c25886550fc21f8c3e4870902c2022405384f310fe02e405d89b11496090c22085d889e7)))) (q (q (ReplayFast.packedGroup 6 0x3ea0a1c16702850d7e199835e81f305ac07c43e7866e0f9a0acc16502b105560b2815486bb0ccc1ae436386660d8a235c33908d511a619c8468937f1b5c7d3435b86660d6a1c0c33507010df619a837c86ff0cd41bf446d867211b21f1c33707c50fae19b83ea822f05a408b411982d204621f2c33707c90fa619b83e88d6b1b6c35a46678dba199a332c6dd0cc9198e36e86628cc31b74330415782ca055a366c6d90d991ace36d86b28d631b6c35846af8db61aba1e0c16b0781037619980dc807b05a401e437b866a17341bd85d3070a15fa4dec69f0d3526c62e984130b991d9e188853d21021d9a4d6c1bf135308144ac475d86220af43aa875c934f0c443b48766934b10e44d1c0250705267e03080e5013d26762d0869c9333174c2e54993837e06824c6c3f10685250e4a190e892d31b6c1a689d30cda27324adc7770e49256639181748f4f1e9c2ae49538dce0f4c262895308df0ce42374919877a004c1e247e192321b7436c87e092a7122c7e14951a1da0dba4a6cfe307a5252e2a98545093925260df8b5e928f43bc1b6493da1da0d0a49cc00f216d24de36e86d90aa615147db493187160cfa496c6dd0db2190431f828509161ce2490d0530345247e2b5828291eb12341b848ef91ea1d32433c8ef0156219a48cc6dd0db22464524834c9233189431689d0922b1b7436d8a250cda2862489c32f0aae0cb407d800f01f123c62bc893a90d323c405588689223192c31948f591ea1c6a483c1c10341240e26e83ea91f71b6c36c84db0d291f763e187dc8fdf1f0c3f748f58c5a1e0a3d8c7b11259237e010800c91bb007c00647e18fc229023cfc6dd0f3d1d4e36f86dd0ea523260db87308ff71b743fd47a386460c6c81d82c88f3f1e7c3d189150aee243a3fdc7fb10ff25342bb89388e371b7438d887e917308140fd48b78b52276a3d4c28b16d51d2e1f890028e371b743d4874b0e3522ae47a899f015221ba43fc7a9142a15e449b486382f21c8e2ae90c30e4520ce36e86d9011229ac2bc895090231b7c36d808914ca19bc4fb480d9f5a1db2402c76b068d1fb67dd87ec8fff070454f47fb8dbe1b7450b8a630afa252a3cfc6df0dba1e7a0bdc1bf02f51f8e5d7848d17991f864e58627147d1f7e36f86dd14b2189c4eb47a98dbe1ea23e5c4850c291f2620985168e1f1b7c36e86db0e1d1eb63be83708f53251c3a58a128e9b1b7436c8089127a1d342bd8a268f2b1b7c36e87948f4715e42bd899e8f3f26a4489857d13391e564d389110af226923c2c7ad0ab91e0e36f86dd0f0627844e0857913851e0e36f86dd123e24842bb89188ec340340d0475393ae24742bc89d88ea319bc336902e8e9b1b7436c893d12b11cfe15d8fbe8e7b104c1e94739a04e068a38dc57712911c5e5eb8bcd0e3a2e9238ad00d03451c4e3d8855c8e231ea42ae470f94de254c2be8a208cf719ec33a80388cf319e4339803880fb01f41af470d8db609d44f8866d13d91c2e1f88b2a8e13179c7dc470584122ab2376c3f7041214e2124c3c90a9a0c8c0298557081a1b7c36d831b05920924376824713de1bc62d489f08ddb09242ab83c90a9a103436d81f3048e268c3378b4284930f2412483c90a9a15142748557081a17e45a146558fd63f54135462987160d0a30fd03f03f917e64b3867b12ed17664b4866f131914ee1fb8ac88a7340fc0fd44f380c20862256c86310e202bc41f4477946228b42d4897680bf15747e0836c80bb017c000805c889718342b2444785d205121e1c339026611bc29681588783118c13080fa873f0f042a883c2873b114445542a188b213fc2ad42138dae17620a3c46101f105160b38146823b0cc413b821281bb004c2b48a10807b0ab401e40838a7e150c2064049896a14a4229855a807b12e408c4039807a00e436d86d90aae154c024801d004a0efc51480dd1365012602480830072018408e4083807a0054041411d8db61b64408800c80930cb419180490432421a024c5570ea200f601c8049007a018403480538aae15341968323200d012602486db0db21b7453a832f0aae154c19683290646004c00b801901fa0a0c08e887f137e22e458b8a810bf200bc52a8351145100f636d86d9102200341948039004600f414e85690dbe1b7418d8053050a0a6c2cc8597217206dc1c2811b8916044657c8b0701031ce40d040538db21b6c19783290072154c00e811b117200f414e89e90e361b7436c85530a8a1904251403d8db61b6436e8a75102202242ab8553007a014c58985770af228a44ad90cd078901f6006801d0789014e01e8039014e1b6c36c86dd14ea022419785570aa61534191806100ce051446f815f00fa15dc2bc8a2912b60f14028802b0de2014c43f88b9089e0a9c25880e10e161f3438a811080fb01f401c404f881a0d7201ec0390db61b6436e8a7510220224012804f145215dc01e800d00fb019c59d403d8026006401e404f874e1b6436d86dd14ea0224589857900fa256a01ec6db0db21b7453a8089065a0ca40f8895b0af22c4a01cc6db0db21b7453a8089065a0ca401e8039009e020414e8ae70aee15e4514895b074e07c214ec6df0dba04ee1d2861e810301240278ae900721bb2027c03d065e154c1948081009e0ebc08d86db0db222e436c86db0aae0cb4197803d0102013c1d780fb10fe) (q (ReplayFast.packedGroup 6 0x409438887d90f5e3eb4874873d079e0f4420984c506fe0e0c1c283a307420e9c24584951b9a27dc325912715a60d24236512797be0a2c4834ad3802e27fc2ad847d06c615b46e7473d9f721e2c2d08fbd0f6626f481287111f5a0fb439e912506fe10e45698c8b002e43ba39ecfb90f163ef43d985a1137a43a41f68dcd0e221f643d78385074e45441c1848b13ee192c39e85ab0b06070461d8bdf0ada1204893473d8b421c443ec87af1f721e2c7de81fb03f20aec10f873d0d6e17342e986350336160a8a8c41306e64542536ceaf14da00946a48715844e1c52536c5a11f721c443c587af0fb229b41e7841306fe0e0c1c283a509163b344fb864b22f729047674a6d87da0fdc667801714da45e62b483a506bd29b61fb8ccf002e0fb43d387a50e221ebc7dc8fbd0b423b345208ecf0c9645e42d585ad0afe17f41c28a6ca2f307e411384471a9145de3f58dc0a2eb443c2ae84130ee22ad28b9c4df08d945c62b6848106c543be1bf843506ba0dfc23e84790846156a276c3f11f7215743d3878b0f661dc480283d10b6a16cc1a1834702f205d427682d30bf643ba8b7c1fb057609a28b6c48d1f8145ae20c9021229e0dc28b4c48b08d5459e209837122cb0f4c8a7c48b229d458e15c8662a2c30ce4826515f8992134c2ad42b788c6177c02c8057056e07a24ffc32b0642059c0b589fea2bb12d4235515b802e0d7a8acc50708d9455e23e846ca2ab3bb41138d76a2a71204235515187a6453e262846ea29b039c04d514b9fb60d0a404c80911e945262ae87ad88321eb2587cb0f1f813ede013864b1f6d451e3be836ea28b16845205143845e45060e981b0a27f04b40b3813f0ab544f6331859ea2773ef480c51398cc6166289bc027222d44d637f8772a2671ba40fc513187420dfa897c3a506fd44b60de8174a257004c4e0512988a20d7a893c01706c5449611391238516068a38ac28b0e2943467dc8fbd21a207f232ac6550e2144862e884b50d8a127a88fc4130872443c6a14fc18eee1f647e08370a237104c7dd4289844e068a143c289050e1d9a88bc3a507014456404836ea22711c41b1510f87e23ec2886c5a121d144163b5898ca20715a400b89c106be12cc282855aa203166c2cb82b921f312dc33150f5a02607e2877c9bf0d521fcc3e350eba03a09a2874c3330ad215927eecfdd079d43960e08730a1c708143ea50e19f72089c7de81f8a1a31c54867c2bb219b0a1413550cb857609924dec20907ee26f4864c4c507a1431e11381f8a187039402c50ab87260dba4dec1fb0b6a0aec4de50a9879e428e209909986fe0e144c6508f803215c40ff908f036e064a84ac5a106664142847c3ed0b560d7c1c28582a10300642b883ed14260d7c238838513d130961cc8c24a0f707340c7506f8ac242da835c64b0c013f9620c8fe5079d41961608268a0c7104c7d8505388ba03ea81fc50f05da051281dc6c50b9140763749019857607ea804c22f200f07240d85001880e0d8a7fdc30302b13fce1fb8fe981b601e258bc205162d3f8e20c88f49fab09b430d4b2b965618ba4f2c62f0b021adc2e985ab13ca17227e1c1b503620a1431a86b70ba2172c7d2c4551f493f0620986351f771adc2e84fb78c660a140d981b70b0a16041c285ab13ca0dfa7d3c5810b5217fa7d2c25f21212dae0fd81f90576087c5b54af99f723ef410281f9043e1e9c8028af896d7009c39e81b50d6e445a5a1c6311657160435b8998962f070c0ba4b0f850a06d257cc1b1036e05d257ac4c50d352b660319008959b08dc0d84ab586fe2ab61c28342954f07e41e785b3043e26c2540c1b50366087c0db81f914eb404c0ba46ab8d561a6a539c1f90b6629c610f85d30b9929b6238835c94cf1cac3a48a4a94c30fc452ecff3079d29563b787b30b6929463748a4b82ea07e40db821f036129260318017148b0ccc0064a41866614da51fc64b147b1c443ec86329477168419a87c49453175c10085b2944f1e844004a238d3e174c2d74a138ae20d8a508c2bb03f9281613f89e093ef18bc4f8c57f0d6e174c2e449ef8ae200641b149ed84120fdc2da49e98c9617f42d3857e93cb104c1e749e1858e09a24edc41906de3f8c1e749d9879e0e141f6835e93af0e9c010805693ab0fdc1e7499d802a42da481c6b70c5d225615d826a8fab07ec15d87d48e7b16844ce85d1098a1cf2447c26904da218a3f5c2050fd33ee47de81fb10c61f6e15d87da8fbf0aa414d47db84da09a23eac2690fa709b40bc47cd88320dc23e1c4c513790476171811c809f0ccc02747bd911e22523ccc06b12051da63ef80888eb71b7485546d38562418a368c2572129194e36a86528273057c09c413782be04da35ec6d10d791afe36886be8d771b4435d46518daa1942071c16301c5037e0b180de8d531b4c354471f8ed21c7a37fc75b0dfd1be63ad86f88dfb1e6437e46f78f321bda3a7c7cd0e9d1ed63e187d48f671f6c3de46fb8fb61bea3d7c7eb0f691bd63f586f48f4b1fa43e9479d8fd21eca2aec7af0ab914f63d2853c8ecb1e7429e43118eca0c42223c333203905360ae814c81c3058c07040938126111a1cec5230739051e0b58146811f005c047436180320d824e9c2dd21352736199908e939712ec84c49c3856242a24e0c33320d503f60b580fc81ef05ac07b40fb82d6) (ReplayFast.packedGroup 6 0x2a9c20981ff06fe17340c9912b84be1782877c13500f543363c38fdb1f8d428e00a8fc8a13315ac7e04fed841201e27e0c33520992dae2b581e3075e166a5a5c2091fd12c3e899878e9553428c88749d988322022306c4711f8d13b61dc912a856f141c35a40a589da276415b80a50046009c2ae877d1b8e45ac68c40a5814a0adc4ec85a109da18342ae87110efa1dc45548b6b098a11b4237847109162d2c8b58fc71a8608dc5874b6b867216842b2855d0efa3ee43c583d107a60fc42098eab22d6350c11b81b10b121732554c5a10e221f642ae87710efa2aa42388b4b22d63f1c6a18237091a3f0a5a5cfc71d552aa62d087110fb215743be8fb90f1611b423584c509160f447e183f1046e3aac8b58d428c1b02944ec84ed1f7215747de878b0f661df44de860c93ff192c5a1460d9b8e32748b584471a3102964ec84ed1f7215743c5877113fe18347038aa908e23f1c0524aa988da2d2c2628fec8c1b0adc4ec83390b4215944ff85730e221f647dc878b1f7a13b4554860d21de1a6c23782bb091607f410f8fc295533ee43c5846d098a137c1e883f11c6127fe4ec83390b4215947dc8fbd0f161ecc4de84ed155211f423c835506b20d3c877837f13fe2daa554ca730b4211b426283d107a60fb4209851106fe303c1a989ff93fe2aa2052c5a121d23712050c0a5000602825a5cb4b169a303e236846b091e457a539c423226113b610289d906720adc33486210b421594607856910f64264011802709da3ee43c58a73231211bc26284df07a6397420c8d3294e708147dc8fbd03f2087c0fd82bb0e221684310846b14e6122c8668fc094e7168410283c908d611b426284df09a6128c2a8843d1cba0fc41e887870f1e1eec3748a72a313168423384b3094614fc36291878d3a1a5417086b4a30706942cf517783b2003c02d516d85ce1ad288fc5bf0b3d43be262846707a6104c1c150c3855e198a856d01107a5381e21183a906fd303e15b89d92132008c013801f0aba1e9c802877d1c0e2c5c5f6916b181d381e3be8d2722d6381a84ccaf9056d4046262846c9f4f104c211837307a60f1c26284bb08d12f7e23f846c96d7108c2d090ef215a1b6c34a49d9856e27645b58eaf1f7215748878fbd0f161ecc3be8771082626f45ef8ccf21323aec20c8d49046e3f5c61b8cd1871a263261dc38b13192dae1998fb91f7a1e2c3d989bd199e005c2ae877d16d62f7e01180271a923f8c75d4b6ba16e38d25a7c3830702104c1c283cf0b5615fa38ac4190e2927664ec82050cd213b46fc49d9840a27647dc87111f7a07ec0fc82bb043e2d3a5a1c1b1036a06dc1428b42969f1684135828522d927662d0820521d227645a784c516d63dd43258fb90e221e9c7de878b0f5e40140fc83d3162e087c2098c670b9a007c2e9901103612d3e2d090e913b208145b58f75169e1e9c00f9005162e319a5b5c02715f11b963728726969f16843258fb90e223ef43ec81fb03f20aec10f869d036a29b635b82850c6127662d08a41040a3ddc7ca80271f721c443d38fbd0f161f648028b6b162e122c63c83a707011c564ec836c856f1c547dc878b056e0fc41e884c50aba1dc488f4715856e45dc38a87eb1d7616842ae910f0ee21c44145918306ce263215bd1770e221c543f58a6d056e2f7c75549e985162d3a15bd1770e2a1fac15b85a10e223eb487489e917bf0a2c2d08b4f891a460a4f4cebd051606840d181c1044e30cc00e8d44856f45dc3f58b4f0b4240947dc8fbd0f161ecc4de87a70f4a1c443d7855d0efa45ac15b8c8b13d22f7c8748cd097bf16843d78bdf050a09ac1338a41057609b461d8cd297bf2aa42d090251f5a06848c181b70382122c5ef846b08de004c02c847901da457a4f4caa9070a0dbc245846b08de11c423c8481098a457c66983d1076227a466842b78aba1df48b585a10f4e1e9438887af1f723ef48869187056e0a1413582671482111c15d826d1a9a30ee0fd81fd0c96066c7d342b78b4215743be916b1f721e2c8618711221a461c00b90250f4e1e943d78fad034606848c1821f0382122c235846f08e211e424084c507a20f4c1f6841306ce27fc2e689e922be0adc61d51839f5a460c0d15187888e352a861c5a106720e141b7848b08d60d3c2b24b4fa2ee1c543f58fb91f7a1e2c3d989bd19961c447d68b4f221a3af400b828b0342068c0db81c1044e30cc8618d44969f16843888fad21d23af45a785a1204a188414581a10346070410f8227186635141db83b31fae457c21d9185894611ba536d1770e223eb42ae877d1f721ecc3c58fbd0e2a1fac7578ebb137a333c8c2918114da30dc1c9910d1d9929b600e8a6c937b16844de51858fd60ccc56c8e34a307087c7e05181891a0dba8bfc3f122fb3ee42ae878b0ee245d61e89151898a447a893c48b06dd1c563f591770e2a0fc47dc855d0e221e2c3b88fad07a2131439e802514da447e2368471068d29b68928d488e7b0fc48ba4715a2ee1fac39e802514da1c546a14a6d8fd645dc39e911f0e223eb42d08a6ca23f1c447d68021004a0a2c0d081a30382089c5f84a6da1d200948928d4a93ef0ea41d6915f08de11b424a847f0ab51cf653687110fb23eb42d0873d13ee0e0c2458ad38516068c31a821f1f7527de3888fad224a447a39ecfb90f163ef43d985a1137a))) (q (ReplayFast.packedGroup 6 0x18467a8cfb0c9629b4595c6b70c5e18c4245828508de1a4413549e58b4235cc4f28a6da2ce17424f2c6b713c9066e05283390b421f144ff82270e221f643d78fb90f163ef410f8af5168635ec3258a6d057607ec5a7848b1656066c3194b438b4210e42e885cd06fe1b1436381550bc2098406a49ff9f721e2c7de87b3137a15743b8821f15ea168419c80a513fe00540088b430362061c2b24b4399b6463c5f049ff814a3be438887d90aba1dc47dc878b043e16844ff83f1221e0f4420984c50ba211bc23686b7091611c47e1862f067e192c1c2838b06fe3bea4ffc0a5067200341bd8af51df23ee43c58fbd0f6626f438887d90f5e087c2d089ff18b640240d88b43039641a43258ab300c235ea62dccdb00c2354a4ffc0a515ea3be438887d90f5e15743be821f0b4245ac7868cd118b627fc7a74cd1814a16847dc878b0e221f6457a8cdf1c8129b66688a6d04d53c367dc878b1f7a1ecc4de87110fb215743be821f15ea16840528c671e1a337c8534c8f9786319c6474f0d98ce45ac67a4ef99f723ef42b7901898b745ac77445f5840e17d40528fb91f7a1e2c3d989bd18b600546554c5b95ea089c7dc8fbd0f161ecc4de855d0ee2316c670c3f122e9316e19c8cf91f9235e22fac207014a168457a821f18b617d47dc8fbd0f161ecc4de87110fb20ce42b28ce103623f0c0c2848b04d211bc262869107a6356e20985d099c33bbc77c8ce1221e106420991a31ab517d638887d90aba1dc47dc87b30f16337c7778f0d07e2443c20985d10b9a0e0c1bf86b70ba6122c1c285af0c5e17d419f4cdf83623f0c0e68cdf09163e9c1c04f078a9e102266fc5cd22560dfa668c5a10ba2172c34e869708461324848831f0d69319e19c90b698b7168461dc3390f892f0e19c90b095eb029419c8aa98b4241424f2c48d22650e5e13b833086cf0b8c1278330840f33442d08207014a0f2484a83670ad627948a181cf21ba240c11a8397002a3ee47de878b0f6626f465449e58ad63bb48878fb90aba104c7de878b0f661dc40fc89bd03fe337c00a819303c6310c4c68385071a0dfc77b4367a12a168410380a515ea06dc7dc855d1f7a1dc40fc89e5039a2aa45e18c5b221e463c6338367083208dc61d4c5b8aba1dc45e1877d1e9a0d9c62d8419046e35da5e1d19b1ee92aa638887d90f5e15743b88fb90f1628ec5548fb71ebe463c63c4aa98aba1dc45548f5c93cb1c443ec87af0aba1dc47dc878b1e0a3bb41f8910f082627943148ef693cb168451d83831e0e122c4f24af5a12a081c0528fb90aba3ef43c587b30ee207e40fe89bd03fe0aec57a80150022343c5f4918f19ed2bd63d387a50e221f642d08193031e15bc1368fd7201206c40d98237046a0a141548af523121adc5e186310c963d7c6cc8f77232f106488751898d3a1a5c280916c97871adc2e3863509160e0a57acf5d17862f141f8833120060b9c57a4fd79e0a3c1c776864b07e217fc3e190029f6f3edc325848b169d2b065608abf06612cd659c8b3506612d962d0823516c93406325858499a3081c86846118c221a6a4f4c64b0bfd232646489e893cb192c4f24bad803215c48c4825f06be2eae22d9090954f0e9c0f749e9832607fc7d94397832a064c13b82e321360cc42a7855902ce05ac204809d001615921cac30104d50dee13d9064840f0dec1039196850f12fc08c4207843e081c14385a113d21c42143c0a5120615ac1438d59072a3bb48878fb90aba104c7de878b0f661dc44de8cdf1fae33446214395814a240c2b582871ab23ee47de878b0f6626f42238cde850f10648878eed00323ee42ae878b0efa1c52103c5a1014a087c481856b175a2eac77b82270442360c8868f4d07e2443c7dc855d0e22104c7de878b0f661dc47d685cd07a22a9c4de85d303fe081c68085af002a3f5c278819318ce06dc4c68397072a068428982868e6b1f7439a501984fe40628cccd33071a2fba8cbc37b043e029484a8fb90aba3ef43c587b30efa1dc44de85a1232e46748cc822711ea104c61d919f082616844c68cf723473ff407480e7234342442e65199a33a46641b3c7110fb21ebc2ae877d1f8606c40db81cd06ce316e8878c5b07260db28cecf5d233a443c20c8d96a32f1c443d7855d0ee2087c7ba8d011e9a443c2099197036217340db81cd0ba6319c1cc8582a33f0e2c1c98cf71fae316a8cec55d0ee23d74687919b221e104c7eb436788260d9c2e685d30b05466e7ae8cd118ed30ee6cb8c3b1aed46662ae87711dda30ec78251979dee089c6c18fd7231e319a8cac419079d46460ff8192a2ab0e346145133851618d284ad095014942062d083330ac90dee840837aa24311541bf5081a1320292481c1cf03610dee10f80a50c42168451d87110f5e1f648c88199044e420489091551b2e3664887864b08260dec2e8848b120542063d387a50e221ebc2b8801922660fb41af91890b9a10e46cb90811b3146460528a3b0e221f643d7855d0ee23ee43d985a1232a46441f8910f08260dfc1c185cd0ba20e1424585d30d6e0cfc3178fc30b5e17d47835195814a464e2d0833520a146467768f5d13fe3d7a8c7c399131940660cb826903fe40628c6c2b103dd462e13f8266a31300642b885e104be096c0c951218b4210e41bf9121070544ce00c85711f723ef43c587b3079e) (q (ReplayFast.packedGroup 6 0x233e1c2870f0aea0cb4194886b1366423c0f8486b84e221ac00e8bc300263bec1fb8ef090d71b6c36e86df14de02242ab832d0636255407c823b10f2069403a89e30c4e2b1a138c00f1f9e319c13889548da31b6c36f880b0cd20e1436e86d90aae154c2a685451fb218fc2b286d113fa19e433d87a714ca1eec8db85af10d6293c19e8efb13662e541fb90211de23f3c56f46d18dba1b643208fd9065a0ca4191831b059228dc13181e903de00440cb821918ce3f3c3688954810b28bc0428a0090fb28dc0f4480f8aba1e3438986e9207102162bb85a90d42169c042880f0cda025c33486dd0aae15342a2832d064642f410a898b12f6102438e84e2901f1b7436c832d0646265c10a90bd012f26845c740858cd20e1436e86d90aae15341968323063619e4338866b14061d34407899704ea29ac1648219042a102404b80990122021409390bd119e21f484b890515d202a44d74a01945e15dc33483850aea1b7436d85570a9a15144ab8b4f03fe16ac51c840910d628042718a690ce21c4c7dc86e90f1640e45c54a0188e2155c2a686db0dba28e420488af06761c7450087170e261e9c7dc87a50dd21e2c2fe8b8f20731b7c36c83cf07a2104c33d90390b9d280633486dd0db61b6419683290c7e19048db8a690cf628041318a37032e07a25a7c6dd0db619a42ba86d90aae15345a78a390b6a10243d9833b10d63ee4338871714d246dc31f4b4f87da0fc45a791cb915e0d7a5a7c6db0dba26541968323169e08545bd89a102fa179430c8ba293431c4c7dc86e90f1626843e4c6df0db207e43e483d2a393104c2e74b4f88e22d3c5d185e50bfa47163d287a6969f1b6c36e8995065a0c8c30b8a5382fa0852517c5770af619a41c285750dba1b6c2ab854d169e3bec5cb8409066a0e645498021070228bc51c85ab067a294c8db8a690ce21c4c3c2872d0f6a05d42fe8b53217a2ef2517c6690dba1b6c2d486a10b4e25ec5de82750cda28bc8db89e70c312d3e8e291c70aee0e142ba89570f0a1ed443584710bfa27e2457c32d065222ba435c333169e21aa8e3c5e513f1471635089f8a3830b1c5984fa98db61b648e047218bca3ea20a6c14d01c21bbc39051c3837e067a8e0c6950d2e131415d902e951b2dec1cc8a8c92af0e1436e86db0e1e15ec2bb8956a37f07340c951bd803200328ddcfdb0e8146e620987389233155c2a98918a36f15342a2846709c546d63b5833ea36740a43dc51b182f246be14291ad84da099a8d5c6970d2a0b1c2724b0f961e0f3a4fccbb90e3a2ef24a7c64b177924a63258bbe8dd724a4375492f850609a2375c6eb0cf620ca46ac02111a924a636f86dd0db624a433d866d13fa28042bc892e92531b6c40889f90af2253c337892893f31b7436d8a690cde27e238bc5e50e2d27ae36d86d913d628743378a1a8e2f179c38b51a9946e469e36f86d9065a0c6c11d84330b91469636e86d9224e18fa5e6c5e3126e2f32317c64b0c5d468e244846aa1b343641a1519f8dbe1b6421585c89f531b7436c85e71f522f5a8cec67903f924462f18910a33700841c0516b97b2178c8b551759f9e2bb28b3d16722d72f6c7ec8bcea2cf178c85e8bd894eb29d40fd4aa782ea1cac5538726a2671e341e84913866a155c19680f901f6244c03188de810f019c0958087019944ae3b58344a1e743cc31a46318c6243ce3ee8784954f1e347de83d3134319ec0fd486b8aae1534196832906c221ac0274917853a1b7436c89af01120cb419485790aee245c55389a0a1a3025c87950a7804e079a84ac2d11fe1414686a8174a0571c443d78584a033019c0aa5011a0560f3a7ebcb93171e179402f4fc98046111a7e1c3c506bd3ede26282bb0d313e9e0e68d529eeb04a40064f4f8cd619b47fc4f0d9f7a07f277dcbbb17520e2c5cb45eb9f7a17ac7dc4ef9976e2e9c1c58bd48cef19ac7dc46718ce219dc01c4ef1865a0ca4191831b15862ae41c58ab29aa7007c0d849598406256267dc72d02e91cee011873a927b0e2c49e836c95330cb4194832306362bda544ccfb153206fc5444cfb837a070c5b94cdf84ea19b41e84cd1855e1992647c007000603e407b825d00b5316e27e84e897c300641af4ba185d208625cec02703692d9625d84b320952d3e00b908c95c31ecc7dc4adf95be2b842ad45818c9616025a1c56100192cae3c583ce95eb11c48084a6d88da11bc25984890a7e128a4ffc22711912796245820788e211aa0cdc207067202942d0819b056f15ac2b2419b8336081c15b8fb91f7a07f486882bb0e221f642ae87711f721ecc3c585a113ca0fc41e884c50d3a1a6c35b869f0b5e11bc236848b08e218bc2bb833e93cb029419c85a10f8a0aec38887d915ea0dec13582690552462436c86c71656192c7788ba120120cc21cbc4df08dd0ade15b819b21a10ade0cd82070b420ce405287c5072e0fc47dc8fbd0f1607f41e882bb098a1a6c1bd82b6937b1b1c14d4397840e2bd405285a103363bbc8048fb91f7a07f41cb82350d8e2d942fac5d108aa42421cbcb9f173a0aec1bd839704d1066e1038af5014a17d47dc855d1f7a1e2c3d989bd0336005400887711946463c5ee42b7856e11b20cdcfb90f1615743b88ce1014a0ce42d087c513fe089c7dc878b1f7a1ecc4de87110fb215743be821f15ea323c006819b13ca) (ReplayFast.packedGroup 6 0xca4191802706fe048c11181f1042a255c0d8890d09e20b5c11e884d02c611343b287a10fe62004354864b0d75088e0498385004e0dfc19a851d0126009c0d88123070a0dfc209804b0aea1b7c36c85cb0b422f048b38a9f07323ec45d383ed2395048e19e83850aee024c19a802702460dfc2098089010a1454257804b0dbe1b6c36c86cf065a0ca4191831b042a147c0d8865100ae1a8c07285cb0b422f0453d8b5f17262bb4102899112be229c27882f504460a9c35f880110061e844d383ef21291a8e1968557223203e2328c323065a08540448515095e1b7c36d86cf0a9a003c0228145088a21644c8895f114e231c0b1844d048213c417a82a705b21d9a29ec6270d79147e1c28093066a009c28e837e867b0e140498335004e0dfc19e8b9d0a3b17142b24445888a2d241048aaa888b08141068ab0867b0e140498027007a0e02091c1cd0022064c4f3819481271b6409186db010a13140494123824615d402583850dba1b642ab854d17823be45db833307262a7c009835f07da10342b2863f09163f948ba4123809615d40918ef917b6192c5ec815f8e3a2f3a091c6db010a131436c80938b421a52042c5770112012c04286230246024c5ed8bb5071642045d24093824615d42bb857d00960e1436e86d90aae153431f848b0126057c77c8bb704e20e4c8db8a9f0ff6472c1f6840d1fca2bb4187c01d088d057e8b0815e840300448df415f8db21b7431f81231295024e36c86dd0c7e19041c28bc11df609c449b86df0db61c742338093177a17dc5324123866a02142bb85650112188c0258123029b16845ed413988ce127a091c0851fb20cd42be804b070a15d42a68545065a0ca42b285a109c6459c43e87fa81c70dfc85985ce810b15dc04484af070a15d436f86db0d9e155c2a9854d0a8a0cb419483230636021438787a70aba1eec3c685af0b620fb422291cb02be0534100820902720fc41fa8ab307a6104c28e853d0de6048c4d98b95005640840718adf01ca21e2091c32d0652048a09cc575070a1c3c1f691cb0dbe1b6c5328efb172e0e6419e8a93149e00841c0846717710216025857d0aee0e142ba808507da16b409c82f7029a0c3c82644ef8e261574374878d0f910c3e36d86d90ac61d1217bcbc107e22e9a0a6cb8307e22dea042d0030109048e1bf802121ed02160258bc10aee0e142ab854d010a102413889f90dba1b6432585f7177e190431f8bb901271b7c36d86d908ce1a6413189ba810b15f42bb83850aea1b7c36e86db145a24fc8e58efb172e0e64549802107022ee47ec84670c2a253c5df404b870a1b7436d8669010a0224025866f0cda19ac35080930246053417b90030c2a2ef217bc6df0aae153420487a71fb628b404486dd0db211c48db863f145618941a38ba4829b053438e9003177109c62ab854d211a0d6c00b840c829b400c5de41238dbe1b742ab854d0a8a298c4fd8a3309d2049c206840911fe005c84691b72182296408388b48127012c3508085070a1b7c36e83ed0b5a024c4c7812312560d7a091c32d0646085485e814c812715d41c2808507da012c2d6857d02720224049851d024602247a78b96824715d41c2808507da012c2d6857d0272022404986b9220e1a8436e86db0aa615341f88efb177a3f643e540938aea0e1404283ed009616b42be813902ba057c25784450d461b3c3b28093208e048a0afca7707e229e20aec70b166104e636f835f1256472c48641238cd20e140428089009619b435186a50afa048c35085750dba1b6c09c839907e23bec5de8a930c2a00848db83808273022436f86dd0db61b645cb8ba307ee185409c91b70c7e235c312910682470fb42ba86df0ff623648e5813907f20fdc5cb409380961a8c25786cf088a1e842be83ed0d420214044866d0cd20e142ba86df0aa615342a2815d0126138c3fd91cb220e189424f8a56812715f402585ad07da0214044866d070a15d436f85530a9a1514194831b0672057c09181250ff626248e591070c4e18944ef8a570536128c01380930019057e2be83ed00961a8404280890cda19bc33483850aea1b7c36e86db124e20448e591070c4a27d48db861513e60cf45d1415d8fce200404486210ca20c3c824404b810a022433483850aea1b7c36e86db0d9e15342a2870f14de12bc02584e314ca19c433d851516721e9c4fe87bb0b5e16c41f6844509de472c138862102be236c08f815d1201057e0af82d500ee41f20aec6cf02ba0bdc3cd42718dbe1b6c2a280890dba29bc2a991070c4a127c52d414d977a0fc45d1404b8db61b7c042880b0aca15d41c2870f0da219a42ab854d065a0c8c18d88cf13fa0b24025814d04e20864206899110d628d20a6c385065a0ca44d981f106762f8438b83ed207a1e9a025c6db0dba1b7c53783850a8a0cb4194831b029a07bc0f88027217a0dfc21c85c502b2244c025898b1355053636f86db01120e142a2831b005600841bf84390b8a056448989ab120221e417a851f089a02a4120814c919f1b6c36f8085101615943348575070a1c3c36e8a6f0da215342a2831b0cf219ec38887a714ca1ebc3dd84e90b5e16c41f681ff119e2414010838106fe46dc21c85c50c2a056448989610096262e48080a910f124160ff83ed070a15d4196832903de07c4013908f06fe2a342e281f312c1))))) (q (q (q (ReplayFast.packedGroup 6 0x48c587414da0221b7c36c83f715620da40a68ac88737087c7d4436987ee0da217bc6df0db2173c2e4821f0b420bdc1fb853b06d32ac42f2871113421ebc847844485ef15d42ab855305ae24641e282f715622b2419fc5e51f72400c7de867b03f90bde196832304321b7417b86a1172608244bd85eb03f10bde196832304321b7c36e86db06520c6c51c897d146a15e41048445172646fc2f2873116c5037e196832304321b6c5bf8ab9176e08241fb86a112f9025e0b880df00960bdc2ba85570aa60cfc1e2891902e2037c17a83ed07ee2b145c78bb30db61b641b48fb90e223ef43c587770e2a2ba403080e5013e07fc04b81fb0f923edc5ec43698aae15141b4830f08790da636f86d9065a0c6c2e785c90b422f64390830f04750cfe06f82f502e2012c17b83ed07ee0d7c00b8ac485ef2e3c17b8b8f17660cfc2099010867f1b7c36c85cf0b92087c2d08bd90cf219c430f42f78dbe1b647dc8fb11f7a1e2c20990390b9216845ec42f582e2037c02585750dba155c2a9854d08120ef419f848b05ea2e8c1f88275141a189485c8bd685eb155c2a684090aa615d41de86dd0db20b5c1f882f516f60bdc2f1863f220d0bde36d86d91f7213bc7de84c503f60aec33d869905ed0cfe02585570a9a10242a98575077a037c0b8833f0672113416b83f1172a2dec17a839b06d10bd636f86db05e90e6e2f285650b420bda1b4c71109de1ddc1e5836885af1b7c36e86db065a0c8c5058a0f141a0b5c2fb857912d60e6c4da444d8672154c2ab8575077a1b7c36e832d06462ecc5d183f11416283416b89db0af225ac5748933042a0864030873b12c90cfe2a985570aea0ef42a2833f17460fc424e8a08867f2f34388877706de2eba06fc171009615d436f86dd0db6155c2a9854d065a0c8c06f833f07de10245bd83bd07e2282c506896b0af20854499817d0c2d0cfe06f85750aae154c19f83ef07790cfe06f817100960cfc1f7c71d17150cfe2ab854d08122dec0afc3f105ad037e02585750dbe1b6c2ab85530a9a037c0af871d08120ef416b82f58b5616b451042d78dbe1b6c50585a9141d057e06f8205217a2d520a6c5a11f52048e10f85ca81bf05c406f812306721c742b28fb91f7a07e410f86df0db216844d085cf05ee418a091c0df0db605c436c8fb913423ef43c581fb0f920aec2628699179d037e2ba85570aa6037c1de833306761c742b281230b42057a091c9370e2d037e02586df0dba1b6c06f8123144a0fbc51041238db21b7402586db0c2e0b5c17a8bb50c7e05c4335812307de169c0a68a0c82471b7c2ab854d067e10245ca83f11415037e02586dd0db6185c16b82f50bd205c436f80df07de288433586df100e15940a68a0b0b42048a1f7c04b0dba1b6c30b82d7065a0c8c2bc83ef12e2294c49d43ef85ea1b7436d8617065a0c8c33585a7029a25ac1cdca531265053636e86d90aae153420483330aca0cfc31f814c867f1c744a540df8dbe1b7436d832d0646287c4b78a250baa175c10c866b0b4e01bc50680990122234443784fb05b21aa43f887f90ffa1bbc35d80df0a36276a17ac6df0dba1b6c2ab85530a9a1514310862b0c46285450f8a250936169c38e840914190b5e36c832d06461d34529897282e3012c2ba86df0dba1b6c2ab8553065a0c8c5c182f5177e0b5c2f18bb9177a1c7485e86170c2a2e5c1de821516a609b4238820502e225b419ec57912dd0b5e0258b8305ae104c17a8bbf0aea1b7436d832d06461c443c287af0f6a14442d08bc1067a2ef4350864b144a17fc2c2891904da06dc0ca821516a608144ca433d80962ea417a8bbf17061c443bb87af05ae104c36f86d90b9e0e6c28885a11782087c2ae87711f723ef436e86db0a9a151430a8471067a00e42d385a9067e09d40fb8b9706920aec33d871d09c627aa19ec21f177e2ea419e8b830dba1b6c2ab854d03fa07e45dc866f0b561c742048a38873702242bf833d8c4a0dba17ac2d708262ea402591a50dbe1b7436c877f205219041428a3716da145c0d142d7809615d45c18ba90aae151416b843d12aa144410f85a106da2f043bc87771f7a467438842d785ae2f0417a8b6d146e2efc2f3880885eb1b7436c836d0eee1c442f385e5177e2ef44e2863f217a0a142458fef01010b5e2d090fb16da0216812808481c73ea45bf404b8096458402585a1010b1b6c36c854d0a8a46aa025c0e3010a012c1c285750aae153477c8bb702460ccc1c98a9f00260d7c2068b93176e2f0436f86dd0db6155c2a285651f9e10f44aa8aed043e10645878a430b52291a071c38500963f040918bc10dba1b6c196832906460c6c071841305ae3ec43c3916722d640145af82230fa6185a071c6df0db2038a16bc3cf1781048e5e083ed05ee456c29d4093804e0e02042c2d70246024c2bb8089010a145402583850aea1b3c1968329073629ec8b38b79067a07bc54f895709e20bd219ecbc100420cf4831837e8737131436d86d90d320b1c3d5433d87da1fd417b42f58e2640a4257857d07361e8439881a110020bd429e42d781260e1436f86d901c6012c2bb81230aea0cb419481e90afa1b7c1918215121a088c04986df0db20cb418d84390b4208ec2e54223865a0ca4191831b16be08145c94123812615dc04480850a2a12bc2be804b070a15d436f86cf065a) (ReplayFast.packedGroup 6 0x8142f289a0859b17642af86d90dbe172420985cb043e3ea423b814d0ae215bc2b580150bfe0b3423b83f1029a02540ae8c6717350b362af86d90dbe172420985cb043e3ea436e86cf161e0f3c13a81ff0f0e1e3c3dd86e903fa0b34178861f14f62f545ec8a29030e145435f8803134e193c28e8a328c3f0aec33d82d68bff02542b0854d0a8a42dc27445eb802a41ba2ecc32906460cb418d8afe88ef157c36f86d90b96172404a85570a8a42cc064843c867b179480142d78db609d4518866f0e1908f62d585d881830c8c1968571042a005c2b6855f0dbe1b642e585c9012a155c2a9854d0a8a0c6c84f823d018208ec21e801f074e319c243835c829b157c36c86df0b92104c2e5821f029a3ea436d8697058e2c9a0c3c6df0db611da0a6c187029908761fb8ac4830f0fdc552414d86460cb40c3821d012a155c2a6840d0db2157c36f85c908261b7436d83290636053416b8b5f159208341e7897d12f60cf43c342d78d4202542ab854d081a17fa0a6c0950aae1534206827506460cb40c3821d0abe1b7c36c85c908261b6c16b814d0bd62d64561820d079e25f4309c78b0ced17ae191832d043a02542ab854d081a1b642af86df0b92104c36e85690ace2d6c5d18ac5041a0f3c4bc897b0f0e40147ed817506860e1488e42d7830e02542ab854d081a17fc16b85ea8bff0c8c196821d0db611144be42d7812a155c2a6840d04ea157c36f86d90b96087c2e484130cda1d441e68787200a0c8c196821d012a155c2a6840d0dbe1b745a4844512f225ec2bc8174830f02542ab854d081a157c36f86d90b92104c2b8856f0ad6146c13a818705ae2f445ec844d0bef19ac7d842d785ae061c04a85570a9a10342b8851b089a1a842f5c55f0dbe1b642e5821f0b92104c5c98ac904122c3a16bc5710a3615ac36c855f0dbe17242098bd50bca3ec20c3c5710a3615ac2b780950aae153420686db0302061c5e88ac317aa1a844be82091719061e0c281810ae2146c2b580950aae153420685530bd6061c0e683c705ad146e196832906460c6c1fb83f115650b5e28d82d70aee14720c3c1870ad615c42af86df0db2172c2e485570aa60cb419481ef0bee10e406480c1077a046402b45f7865a157c36f86d90b960c6c11d45eb836e15bc2b8855f0dbe1b642e5821f0b92104c5d183f1079e1e243c38fad1fb6463c54d81cd033e2dd22ebc2050bab0fc4548457f801e267a29ec175079e1e34395451f8f4e40140bb451d8dba1b6c51c85a912f5146e36f86dd0db628d451985f7136d145e1028b8e89df111c56144af804e06ca24dc79d0f4d113636f86dd0db628d44a0857914710f0e19683290042429a1b4c57b02e90cf62fb86e085eb08145ae4095812a157c36f86d9233e17242e58baf0826087c19e82f517160cb419181ff042a07e42b581810e862f144ab877706d90bd619e80950abe467c5d786d90dbe17245c585cb043e104c17a8bcd1f6608145aa85710ad62e6c5e2833f8716017a17acb8b175e1b6c2ab855305ea2f2c2ba856d0ade0ef45cd8b55071608144b8433d812a157c8cf8b8b175e1b742ab8553065a0c8c1b482f5179615d42b6856f042a0ef45cd8b55067e0e2c10285a7067a2a421b4c0950abe467c5c586df0db2172c10f86db0d422f345e7873f0d2d0cfe5c58baf0dbe155c2a982f5179615d42b6856f077a2e6c5aa838b040a25b2197c4c50d010bd65e28567179506363d985b2811302242d3803882e3087c6a9414d97aa159c5ec4123803a2f0a04ad0af02460f842af809501c623ec2b085530a8a0ca4191831b029a029c164842b12aa469c0b8826904d6128c0d5846b001a184c0c68282829b157c04a80e30299048e2af8095215e154c2a283e900d211bc21589552352128a071c06b09ba0fa204ad0af01c610cc2ab854d215e0f542368355082211bc1eb85610abe1b7c36e86d9065e154c2a2831b02b20f0c096809521420de425190850c8206ac8d340e3a15e157c36f855701c6048c0a680a7235242120b8c6df0db228dc8d385ca829b42bc2198ad08247038c2a290af07aa154c8c240e38abe467a06fc06508020f9a04bc5ab0de101f602585750dbe1b642ab855302e20bd404b80df002e038c09185cf0b92087c2d0814d07da0d7c03e83c5067e2e4c576841906da1dd43bc879d1f7a07e48478222867f1b7c36c85cf065a0c6c11d85e5067e106402f433f95ba26840ff8205237e2b520a6c6d90dbe17242d085cf043e053417b8add067e2bb217bc4192021053636c86df0b9216842e7821f0aea1b7411b814d067e2de417b85e317b642e4320848b050a3f3c3ff808085ef0cb41948323063623244a48730829b0cb4194832306362e4c5b185e50d423ee439887b3036e3eac8c885b48247038c06f82f502e2012c2ba85570a8a104c21e807d07da404203ec061002e0ccc2ab855300f9038e17a80df002e025c0b885750aae154c2a28b7f02460fb41af83c5029a104c21e806101c603945db809f0bca07fc4d0414d96fe1b7c36c85c90b422edc2f2871113421ebc102908f16a1048e5bf809702e21b7c36c81230b9216845db85e5101d048e04b817108260f3c3c580e3176e17947dc40e38dbe1b642d085cb043e038a06fc09705ea05c402586df0db2155c2a6840d05ee104c0a68b7f1572037c1fb82090b42)) (q (ReplayFast.packedGroup 6 0x3144e7891b0af22742062c34d0dba21a43128b9080a70ca418d819921720a6c2a281590dba2b9c5e987e105160d34433862510d100fe0cc805321720de419680250dbe1b6418d803e80a70cb41948199004207bc021831b05362c4c3c1828b1721010e04486df0db20cb4194831b00a603148598021004a010c2e7885f06f241cc0f790b90536031c1138ae711de2baa063cb7311de2dda021c0c5004242cc029804303fe2c2c36f86d9065a0ca40fc87490ee2031c0648b7303de0a943cf40c981121b7c36e8597053a0e144c68b66818f010c0ff81f90e863eb406280212166014c19685570aa60ca406381ef162608743cf848b078e067c0d190b9122e07043168a9c818f031401290b301121b7c36c851c818b014c021808900fa031410f81ff03f21d0c7d686dd0db2031c5b981a3050a0a2c3208bd2818f07fc0fc87431f5a0ca4191832d01121b7c36e831b0b3206dc0cf8af6818b0314044807d0dbe1b6406485cf018e02ec0e38779160e022436f86dd059a165c1c2836c859b1b7436c88f506e2402c5e941c7865a0c8c021821903fe2c2c00080070a9a3ef43c581fb0f920f3c15d84c507da42ec0a1809c81931b7c36c91c8818b0444029c323065a010c10a81ff161602242ab8553004e007c01190dd00fa2ec41e28ae70832255410f8b0f07da0fc45f08b9e8087000404480530086009c06280c9032503160448043004e01f402980c50dbe1b741ee81a78b3203260d389548087014c06280890dbe1b7436c832d06520c6c11d80c90916071c021859907ba01f485c829b05ea23bc152c3750b9d010e04486df0dba0cb419481e7008607a2064c1c700a6031404486df0dba0a9403e80c922160f72021c0430b2d0a96196831b04761b7c36c8021078603242e7837920e61c6a10ec79f06ee1e520e3c053065a0c6c11d800101121b7c36c8329032617640298111865a0c6c0e34053818a0024000800701121b7c36e86d90aa615140118025003a01f40648193036e1cec0298597070a08742518641050a044210ec6dd0db60ca418d90b905362c6c3b4821d06de1df42d4855d0072188c52f421d86520c6c85c829b0ed21b6c3d488b68193022436f86dd065a0ca415283dc80a7032400e802501121b7c36e8009000e00040c9873b0b2e008c24590b90fc6031458586d90b9e104c05d846b08de272c262809f07a61c143c480531f5a046c31681a08237082456340c9804a008c24590b90fc6007404486df0dba0024003800103261cec2cb832906360a6c062821f017211ac4e5809f0e0a09ac15d86e303f9031658580090002001c04486df0dba155c2a98329063611dc0c981b7059a008c012801d0e76165c1df833b0236087c06480c5017207e428887430e921d1c2d08fad0f1a1fbc2f5848b21720a6c3f1846b08de1c744e584c5013e0f44135853b05761c5c34086a1043917ae2a9832920ae1b7436c85450bfe190425185ea8bff0a140ce8a9882370b3400e80250aa6022436f86dd0012001c000847703261cec2cb83850652415c01181b716161b642e78413018e17fc320863f050a046a2ffc5530a8a0ca418d84a3053617ac3f1846f098a0f4c135901d0f1d17ae47488a5020a258a166c089000211dc0c986df0db20cb419482cd004e42cc2ecc02103de147642f85ce88ef022436f86dd08ee14741668ad5004e42cc01083c3168e2a142cc822716b20704484451d81121b7c36e832d0652008c012801d00fa079c2cc8b5888ef022436f86dd065a0ca423b8023004a007403e81e70b322c4a23bc0890dbe1b742a9854506520c6c166802700420f0c82b81590b322a2444d80ff11c10b3658580890dbe1b7436c832d063601f44aa821f0476069c0d581f90b3219043a18ae717622f4c3bb8fe2844702247e0414d8bce157204ac5570aa601448738447077d02260448095029a2efc1118fd91771088e04a8089029a2efc2af86df0db2172c10f85c90826155c2a2843d175243ec4968b6c829b025404486d90db6157c0a686971782179c7da809501121b642af86df04460b345c180270b96087c0fc8209040a2cc455e85eb16a50b3604a808916da1b642af86df0b961b6c0a686971782179c10f86548447022404a86d90db6157c0a686971782179c36f85cb043e17242ab8545087a43ec32a8b6c829b022404a91c1012a022436e86db065a0c8c5e0814d0ae215a42b691c716a62eec5de86a104462e0c10a8205146e24a44ca4223812a02242af86df0db2172c10f8b6d1fde1cc20a6c09501122f042af86df0db2172c10f85c908261b740a68ae5087243ec5d48b6d125a2efc2f387310aba06dc3be836d070a167c77d414d814e022404a8bc10576157c36f86d90b96087c196831b170608ec51b81fd177e3ef438440c182860282044c55f0dbe1b642e5821f0b92104c04a85570a9a17647d4808907da418406040898bb2157c36c86df0b92104c2e5821f1f520b3404480c1961e0f3c111878f0dd207f433d8679200502262ec855f0db21b7c2e484130b96087c7d48b1f06460cb416682150bb211dc0a6855f0dbe1b642e5821f0b92104c04a86dd0db603042b6856707e202240ae8b9f169a1d448378205216a26444ca857712e114561968329001e42d40f8874c818303042b483f1160503062ec82cd029a15cc0608b21167a) (q (ReplayFast.packedGroup 6 0xcd401f85570a9a0c8c18d840d069202543758ad90591043e044804b1616010401f86db06fe286c20985f6812b2c2c0208089065a0ca413883a703de025480140c994920b2204ac0890dba1b6c04a40c781122c4c0258b0b00821b7436d86d9065a0ca44198275143a0d241d3900303de025630a872080fb2c2c01f832d06520c8c18d83f700fa2b02042c04d1f7101f6196832906460c6c5248b34809b41147de81fb0b5a1a02021c00f18cd010604486df0dba1b6403e8085009a2ec45ea8043043e173c20980410f121e2c3bb8371091618fc3848bd280831b7c021821f0db2022403e804d0b9e104c5858041018e0f3a021c043011201f4026808517aa0324044807d009a2e340428bd503fa025433c86e681931b7436c87430dd23eb40d182850c822f4c062c5e70e250256585808900fa01345c6808517aa01040639038809b010402680850086022436f86dd0aae154c2a685450b32165c0f18095036e0e141df84e9018a087c597819f0e6e1df41b7848b217203242378bce81930cec38b8730818b1b7c36c91c90082013404a80890dbe1b742cb8385018a1de41b68b2e818b2c2c020804d012a022436f86dd0b2e155c2a9859903c60efc01f878b079e111c12340418086066436f86d90aae1514196831b00810136191832d042a010c0cc808900fa2c2c36f86dd0aae153419480a7009a03242cc8597018a079c01583b9081215fc28d844512ba214c4bc8243089e084c17980e081930134044807d0dbe1b645c683dd2392022403e808517aa2e3458589a10cf2031c7f8404d810a010c044807d1616087c02680c9171a2ec41ee8bd5161e26841f8892d0e2d032604486df0dba166480f81b716fe2d445db8205154d01360218199065a022403e803f0dbe1b7436c8329082617242b180c9021e1e8c033800d178a16642cb804d03cd032610f8085011201f458580c9171a0f745ea80c703f226843a48671226503260428043033200fc04486df0dba15342a2832d065216642cb81e7009a2f0c3d184e90191043e042808900fa15342a284e3178a0326191832d042a010c0cc8b0b01121b7c36e86db0d9e155c2a683290b32165c06281e713920ee4204857f0a36111442988a312ee09d44b3897b12fa25e40b18443049a12c4153851309e20bc41688766810b010c2d08084818b022436f86dd065a0ca42cc859700a2079a04ac067007e022436f86dd0aae154c2cc859703c60efc19991bc80872c2c36f86d90aae1514196832906460c6c0218413087a02542d090fb0b960e6c5b14095812a043c36e86df011203242cc81b70aae1514021843d082600fc5858b7921ba250c5b084470a7614f204ac10f01121b7c36e80c90b2e16642ab8545008610f4209803f16160cb41948323063619a406290dd128608dc04a82150666111c0888067001a03341a8818915fe0c8c19682150dbe1b6c2a9854502be0aec0938ff1146e11b425187e3130e169c4c2415f86460ca449741118aae1534206866916161514191831b059213a484382470bf1031604486df0dba03242cb85990aae1514021843d007e2c2c2a9832d06520c8c18d8b63018a078c1df8333088e006400682190186019c124410f81121b7c36e80c90b2e16642ab8545008610f401f8b0b0aa60cb419483230636043c5b18705018a005403081e32149043e04490dd1286111c22240c98086022403e8b73011201f42ab8545087a2c2c5d88413018e0f3c3c48777146e23d45e940c7807e2c2c1f883f709de2e7a021c08900fa010c5b980c7021e0324044807d171a2c2c2ab85530a9a0cb41918409077a2e7c1f88975161e281c10c821f13663ffc4aa40c9821e031c044807d171a00fc58586df0db6155c2a6832d0646032410a89831302169c4ba8b0f081a087c2238954821f022403e8bb116161b7c36c84190b9e08dc57340c98666031c044807d007e0cb41918019021e46fc0648218821f0064044807d17622e3401f8b0b0aae154c2a683c506be0fb4206844715ce255420c821f161d031e044807d171a00fc0ff83dd04122b0c00a91bf018e0ccc064cad91675031e2ab8553078a022403e8b0b0a9a10245cf89b302bd010e02186dd0dbe02242cc8b0b06360ca4191832d16c603140f185570b2e154c1df8019022200fc5b78bc31649031604486df0dba165c1c28599036e0cb41948b4703ce08141dc85d516cd010e04486df0dba165c1c2859916161b6486e89430b9e14442d0821f046e06940218b7f15ba10641f78fd68087010c2228017040a00fc5aa8c671641010e191832d042a2c2c02186df0db62c3c4c085a71305010e585803f15022d4420c8ad4807f022436f86dd065a0ca4191831b008600fc062807d16c62e3401181a6818b00fc021832d06520c8c18d802716c500fe04486df0dba1b6401f85990b2e031401283750891031604486df0dba00fc2cb83850b3206dc0218b7f00a62e4485c89c509160a140404053891a0a2c040403f8086022401f807d171900fe0cc80430aae154c2a2832d06520c6c010802520ae056407d81ef007e0dd41bb90b90536014c0628a7d15d6070414588e3123a041c44f40c586520c6c0cc90b9053603143a980c703820a2c54e40c791ca2514055884a818b0ca418d81990536154c82b80c50516043c0848a9d0382222a062c6df0dba) (ReplayFast.packedGroup 6 0x1744315c2552121189e024852906c212cc0b74623803215c450983e917c212ec29184fd08a605ba30fc37f0706145629085148c270fcc1a145ff9fba0d1a2fcc50d028917de284814483bf00440ef81948bd70e641a145d988de11b425984a28bab009c1bf45a9802207342bc45a7804608dc0da453d8a7a00d22bfc50502dd15e60c982e30329158e0e78193000206ca2adc0270705103e0e681b28817103c2a5840a8aaf004483d45538c82191c2a6c4b70ccd151616f809a8a7b1be43b9453b871a0d0a1eec3dd0b09147626d846e8a3707646a945178d220bd228ac4b5038d14461ff83a302dd13c6155844889df0c0c296815881671c04059447785fa0562226c41301b20342224c25705ba058a223c1cf0b3911161b9843c888705ac0b4801f0022073402a43ef82d605940b488b3104602ac44b43dd8efa1eda1e5c4b3078714a40b7439b8d8618fa1bcc5cb0ba23e940d8436789b60fa21a6c3f1079d0d0617e8527024e0552174c2e902850cc631d90c2865b12dc3324139896604e2194c5a110f50c8e16e826885eb14ac17a431b81aa0344296830320310bd6182863d0d990bc613080fc85af07042c291b303410b362b58190854b136c23642a18a1211b214ec4ff0a0a11b213ac0a3013a096407d42718b46019420183e6807300e41b34249807227da123c039220508f601c913e844700e4607421d8072457a0e3c0390541012601c8048823b00e408e41a78072266a0c4c0390da5061e01c909c82df00e42ad416380720cc2044c3ed08260f9a01cc039066e02240afc5a30ac905760be826682371b940bc40c984da1b82063c97f0689025e20080dc812b1034020c017081100e60208038810b137c096407d84123fc2025c46709c901061118040807f02ac0548b0e80732c7c585808507e200fc01c85570a9a0104025829d08121b6c1968323042a01f44be8095040a0bd47ec8b54812b00fc0208b911fb22e2a042c03f0dba1b7c044804b0b320cb42cb8041075e0ca401c81e7053a025201fc6dd0dbe02240258599065a165c02083af065200e40f3829d007e179c0428b4d15f22dea03ec04b00721b7436f8089065a165c0208b0b07e21a8403e85570a9a0a7420482750cda0e14334803f0db60c8c10a81870c2a11c48db834107061dbc2098b2a80fb022436f86dd0b2e0e142cc81b716b6145c54840398096437485e807d007202160258b0b0bce022436f86dd0b2e0e1488240398bce1b7436f8089009616640db859700820a7436d86d917462d9c35080390e221cc47d6821f0342173c3168627018d01f60258041053a01f45d28fd9173501f6585804b0aea010414e80890dbe1b742cb8599036e0e142ab854d081201f4020804b01121b7c36e8597075e2a747ec8a9480fb0fc44c6876d0ede1bd43c58037006a337c36f86dd0db628d451c82a70962113c126865304262a3c3f2404b80fa01040428fd91722032403e8085012e02240258b0b0dba1b6c2f38b8f0e3a18545bd847107e246d2088c1c1033d043e00c8192819301f402080851fb2025c044804b0dba1b6c19683230bca1a845c8864b144a1c443c287af0f6a16144f481b704da03240c88195216a0862064c6dd0db60cb41918215169205bc4ca40c786e6297a04bc07d171902165c5807d96262c2c03e84c50ce219ec044804b0cd202147dc87111f7a1e2c3d781fb012e005c06486eb036e160c2d59038812f2c4c03e85570a9a103402080890fea031c196832304320ca42228019032607bc843832d064608640448445032e2c2c1e585570a9a103433d84c500820cd401f86dd0db619b404b8263021e06d42b285c5148d025e36f86db012e27f2087c32d064608640448445032e010419a803f04c628dc0da8565023617143138968818f0cb419182190cf6131404486dd0db60ca413a870d0cda113451c897d115e07c40f78197146e098c08d8627138d021603e86711616021428d880e810b155c2a6840900fa131433d8b0b0cd200fc042801501921c340638c6702b902162ab854d08122c4c03e86710cf6022402586690db60cb41948fb90e223ef43d781fb010a06dc0f88583001e025c064c041066a00fc191831b216e0b22042cb1300fa1314044804b0cd2010419a803f0dbe1b6c191831b0dd60b24031800d216a145448a866d11e2288203ecb0b0cd2010401f854d0a8a01f427484e31fb2021406485e71f721e2c1e9841306fe043c28d90b518cd043e03e8669008200fc585854d0a8a138c2748fd9010a03242f38fb90f160f4c2098383236e0dfc1f6808906c6006485a8445134103265858041066a00fc1fb910715b22b1a042c0411fb22c2c1e8878f0dd2400c2f385e50cf22f5c0fd90bd05e901f658586db0aae153403e8409010a0f4413a86131461021603e8b0b010a031e1f88b9a812b28dc5d24085962600fc3348b0b00fa146c044804b010a031c40880411fb20fc42d587171341021636f86dd065a0ca485a800f002a286450b81f10af221fa03ec0410676025403e8fd90e2e032415d808481930cb404a83ed01920c8c10c86db102208f484340c98082022404a83ed0fea01f45898669007e15341918017018e1bac63381430ebe422c13440c786460c6c63382c8812b19a401f832d06460c6c04a818705ae032410c40959626031c08786690082)))) (q (q (ReplayFast.packedGroup 6 0x15cc5658901209614844868d249203157c480490d82de2416247846a916f055c68c832f116d24061d6858702de14942e448b7916e241448049098abe2b4a482c55f00ca20141f683e701c610ac69a490180ca0cec2af8d9b1b0610ac1f3857307da1b9c1a38bfb0eda06f447fcfad1fa122de2af88f100ca0cec56b8d55085609c41f58573116e122c8258d59075a13440b748b79aba2b5c6ac84d109b605bc6b086af091e2d943508a4c82af0cbc0ab88b71a3523ee1c5836e916f11c469588b71b3245a42af87850aba1c4c3ee877d20520dc42098ad2916f22dc69548f180ca107c1fe83e6916f123445b415782ae369446888f11b21055e47d890111fe157438990290efa099c14281a3043e12342af83712236055a480c8f11a5523fe4688d9291f7357c4688d5711e301942af855d100a1df41f683e7082623d23e4c5210945189646b80650c4a1f22477c4db06ce0f2c1f548b78516157c2ae871302ae1df481486b706e222dc8914625891614742378d51098a1a843c287b50fde17f4312867c8f9315742af877d0ee21f22474c4bd08d5236e27e816e91b319241cd432f91b20cbc47284711a42236c69248e591a2348a471c8d11b21238601083af0701236e24c846a91b30cbc46c8d1b11b61c4c2ae90290dd21df4238855f04ce09a414282bb0346087c470846b091618f46ad837091c3233c0fd8d6891b723446b3820521d61c4a2d6c7850e2620143da872d0c0616b40bc48d99a8e45fc6a448d79a8e23461f88804919f08146b448c9840a046a45cc6490c8922de209821f0ba122d6201816e8f3314541f5432f84ce09a414a82bb116e22d43cc84710f0a1c4c3f786e911720cba45ac6c313c222d469b4799918e21e416487991a49231e1f68804916f35243cc8d2e865f35c46b68d6908da1a8419748b580ca22d243cc31f05ba0b7c434c0650ac2157c43483e710f2028245ac4db06ce100c3cd48b38716365a3ccc0650abe13743cc87e508de10bc277849104791f261b88089068d0a9e147826682c3058415346ef85f21bba043c001010d08f6031823c89e315bc27846278666189a288c3a10a21188e31183e68f2b178c83546df85561b7a384c4fb0e1107b62b787c883d707b419281ea8e8b16843a243b5876a1e523cfc0650f3d0ab615681188273148409c43678b4a0d9a207c01f081d158e2b585628ff708240fc44478ad6111a3ccc3390f311c7618187fa8c1712f4305453380d21c72185c30b0a651ae622186b8866312dc19842f188c60bc2336c2ff0cd922be2b88be0914f0e641a248a585d6227e28386b2912f0cd42b242818ade0a040c8488b81aa099a43fc24f047521f6121821290f3115c07d80f9001e00340518021073921be3d3886b8f4a180a434c06507d1219e361869c90bf087c0694859893211ba426c4330f05212e240846c8eab1d5415e483382ca059c0978af09023159c32b8596901f159c32b8598854f0a9c258907e9017168434d4809a0ee11d23adc7fd0cc51bc6135863d08dd181614b8267052e168436186f10c8242fc82782b50c0a202434a82c50a42202c3ad86090aca0cdc004833909ca06d42a7822f02c5202e15a84b7036600242b28609123e199a302c5a10d860a5c40482c50de21904302875b035e08bc0b1854f22d91d6e14b86c30c82413c25b86670b42202416286f10b4e16343ad81d30aca17240b19093066e0cd42ac843c90130a5c13546f185821bc41738264900f140c0a142e98a060ba2401c2bf04d1200610181748cf31f9c33c47ff871644523fec3290d991fee29681548c170ad430586668ff3096407e47e78702114c1c147e587d211441f547e384f609a23f0c01306b90106050809b09fe01023e9c31f062e049c16447cb874e466a299c5330d991f2613f861c8f57137423747a9802e40023d1c269055209aa3cfc40107c91e6e2d2918687c30f7c1ea83e10c4513c617c819709e244221e5c451053a11bc1e5846c8f2b11e44e047838b460faa1b0c33306c11da6162829504d51d9e0078fcc8ecb0a3c13c82648ebf00940674753874a15a42cd4751839e166a3a6c16b02ce0c842ac854f0656102405082150e8f05ac0b3801501391d1636185c88e7f09fc884473b870a1c860db859c8e3b05ac0b28025085a033a38dd03302e91c5e32b86168e1f00242b2470d8d421794385cae10b691c2616c86a88e0b159c32b859c86230bbc18847018c821be62db85968de702a455046f185821a5a06ac2b1055206ca025c4fd0a42012a069c0d3000e0352377c2bf02c51bae095850302891b9e1d7802106fd1b96133821b85b609aa10bc217063e086a36fc325063a0aa410c818e8dbb016c02a84b508c205ba252c24d089e084a250c4a50a8212820abc5e321e5054e0ab815304d5055e18184ef02ae149c23746db836a06cc133826b05f60944158827d02c51b6625d84b30701084624a8382841f083c10881628da701a421683e68da30e0c2e685cf0b420bd2367c5e12242424235fc0270baa0e0c25a83c68d7b008c56646bb8b4610cc1f346b9839a004400f856b1206065410086a583660c0415480388d4715c40ca467b8baa0e0c25a849e8cf30f1c1c046778a021aca338c001030606c2337c45920da1042336c5250d221b3232ac52f0ca70c14366465185fe1b32327c5c90c5b) (q (ReplayFast.packedGroup 6 0x1aae26686aa93670814525460f8c1e1a5a4b5c18d068d0bae175869680a3269421c82370b4e1af4028896b063501464d28439046e169c35e831b00a20dfa4aac3eb12aa0fa24d7c3010475269e1f589a707cd26ae32486b70c7d269e1ea85d50a2a156a4d0c3f71991267e157866693370bf40aa494d883225343e645e18e8a238c2ef85e0932f3a8c2b38ea4932b11d45e48bc720f126466dc85671b75263e70985671c2126362b7856d1c61262e10481fa9313262476785711ebd26262b7856d1d5d261e70d856f1b95261689a807a9307083486b49819e7215a478c497f837e20024bbce390ae2398a38dc1bf0e36470a3f6c9770f4d1a063f686808fa301540a3805a8f03096c84841c5937e07143c087d092fb0fe4314497983de063a4bbcfdb0c5125ce27083ea92e31a7c43c496f840a299a4b6c503014525ae12e89628137039404d40b181b202c24b4c26d02ed259e2af864e92cb0e2c61c4963836206d415581f086d315747dc87a70ee21ecc802836906851f263e485b292c30edc3f0493b822a01520c6c18d0edd24561c68c769227094c0b1436986d216ca471c55f0c5b1b0c316874491af0c1c0aa4625852e169a2c7c38b200a3f6c3ce81750c52162e2d5858289870a340da4115822a04642618058890b12cc24241578136027c286814281c7038c3128157004e035469287e5067615cc49d831f05ca0b8c2c5847108d6235c24c88e30cc6244c0db858f0baa104c238846d098a09b468c81770e561e341e98d229227244c4b080a08b17162c69248698a46316a2c5c33b12760b8c1728321063e15cc01380d50fca09b42c5892b092a238c4348d191c0e245407d80a090d30ff4434493b804e0354141491f870a104c2ea48e3804e1b9c0ec8d5303660cc448f48d5870a122c04941578c4a055c0714367837e06f45fe415784da0cec2b9815706ce11c423684c511ae24ec46a800712c6104c373837f070a238c3d390051fb605dc1a181bd07e22fe24b1c26d1ff21e9c6b390051f8923560ab836708e211b426288d7127609b446a88e30f4e40140bc8177037a08145f948e38e96355a46bc46b091e1254236855f098e16b41908327050516b603283fd02de10741f3436784da235c0ab826d00ca0d9c46a88e30856157c1f383ed137206f42d68bfe91c716b46ae48d791c616b446b415784da055c6a448d58ac223524b0c3c101f60ea42cf495f84b6098404f495787d60f9c29084ff09cd255621483fc929f026c82980a292970b8c10a4949856a199a063c3990386031a4a2c16702d6026a486c38b1219250e14681ae928311b4237891789661222437c6a110dd23460eb81ae919f0a5c0d74735845e06ba312c0e31a4a189439a88cf04da1e9c8028179040a3472467c47108da131449d487982f21f5e2da87c98f661c9a39ac47108da1374697847104da11b426e87a7200a05e41028d308d031a84340462581c634943128d451b0e1cd4571826d0abe01944778d8b0d42180c6b287d7040a435a312cd2501c61f24312826d0b5a238a312c0e304da35342af86251a9e1e9c3d2893b0c06131434f86a10d2a35423e4cd2501c609b41b387c90f4e40140bc82051ad91f26071826d0b590d9e6a680650f4e3f6c3d283470c060fb435083671aa1055e467886281c7055c43c87c91a4a038c46847c981c6349419d8acb08e211ac3e4846c918f154425147c98ae609a4133828d0f920cc42a484b5122d049609288c6916b0be40b140e39596157c03280e3004e187a1fec3fd116908462148210927f0e341b740e39a4a0cec2b9847104ce11ac01e8d210f92038c25a83ed0aba1dc41a1838d17da007c8bb490985f20bec5ce48c785be050a43cc909118e349446881568fcb123c36c846a81c701941b3855f01c609a443c87e49213055c4638065004e157c48447e584d21f94133493b8e96351a49bc38d22091f9614982c887870fac3f283c2926714fc2a08488925b152c2a884888d2b1b0c34a4927803e06ca021c01f0085231e0ab8d25124e0cec2b9826904ce0a3445b8a6d08d624ac17c84fd0aaa12ec25e88c6924f249c25b84b5092215542a4833b0ae609a4133828d14da0be4463c8c7122f245c0e985dd0b3d245e17c81630dde0b0448b48c789b6137416488c710f1249e19d87c9916e1f24536491f86e6447a468c33b0ae6162c0138267051a2344489829d0b1e1024228837e91a30cec494892b04ce09a417c828d11a21b9c48f48d1867624a449589270006099c146811904d20be4013837311a2247a495c46b08de13f424449278ac2009c006800f04ce09a417c828d123f247c2a78559124d24a624783ad0125249e24a848f159605ba48fc0271c0e450c07d8163030e0b74050458b804e1264049855b0b16163c31f85c70361247610f81ae92270a7448984089237176c22c859e92331404357491789d2150429091a2922b0cec1f6829d137210240db89138aa2176c22c913c921b0e345fe49099596187a472c6c30c8123460ec805a8c3f10ac1f5861f07cd22de14b8266879b0e341a2432f89fa14141f4415782ae22dc1978d2b1a3634942388d2308d611b424584c50f0a157438987dd0f1a40a4484841307e20f3245bc15711c91cd64688d8084e30a2c0d087351221055e0ab833b0abe019447888b708e23484215827107d6) (ReplayFast.packedGroup 6 0x156419583190aca08642b590a3212221fc272c43d0b99042658484e502122bf40b2816702560aec33c41098212002458185a115f119e62628ae503fe0c8419586790a7113960b2816715d90426084816b02ca059c06680cf0b8a2bb42a3854f10821d1c272484182ca059c0958af70e8f0ce457c43cf843e46e2084c109161100c60198031103504265728321065619e45728517063221fc08483cf03fe1d1c262853905762b3c3a6c16502ce04aa3a3c16502ce04b456743cf83fe05ac0b28169079e10645b482270e8e20e407f881a8e8f431c3a4878d044e10640b28167015622f43a683d107da01cc3a38ab68e9b13140b28167025a2cb21e7c1ff02ca059c3a68ff1161e0aec11383ce8e9b0c8419586788e7f05940b388cd0152230233cc3ed0e8e08621e7c12b1645042628b85470ab210f418c887f15ca0c9c190832b17022d8c5be8adb02122df420c816b02d220840b280ff108104260b28321065605a43de8219083205ac0b38169002a02741f682f71fca0f3c1c2802f0f122a2c7d6805d036e04240d0451786420cac10c851700c21d7a28bcae506420cac10c8b071606145c8c9874c8a2f2c1c5818ae50a2e06047e0419d8e863eb40ce4517863221fc5838b031f822b94190832b0432005439f8169000e05ac02a8b0903fe15542ac854f0abe15c42b5818b091219e41e3909104ce09a41bf85cb0576104c28b846d17322e1c1f88ff09607151c190854f06322c0a583c33515fa2c2c5728b0716112c2e190832b0432018c3a64b0783fe05ac0b2816706420cac00c8571209a0864031809d15c204ac1f684c5057614e23afc16b02ca10e43af4b03859213a44194af995ca0c841958565043215c43a64af78a8e153c27282c709c51c6e113871a95db04b45784aeb8ab23c1a574c1c303822d123c9c3370f252b8641985550a8e0594190855906322b82573c18b04cd20f643080af10792b96190832b04292b8e0b58165004608dc0664ae1847a0b2256fc33520b528262b58a088f2700743c94add85fe0b2256cc27704cd2b5e2b4859c95ab14a424f4307957a06d4183816295a709fc2b7861a84b315c400c81db04b20172527c38b21e10bf617e8a4e95a32a7408c4acd80321a8c224819684370a5c10d88b6959311bc23684b30a52128a563c1af03620a5c01384a28d631ac435a84c922b12b16251892a958700040d4818e8a9b199445b860b04fe153423546658cca0cb44744ac1836a007c0f84abd836609440da4ab9803e009c1cf4ab383a208b46a94ab1804e08bc0d8825f0da12aae1708aa78d6219dc5ef86b2954b172c21a86cc953f0acc1334a9d897212fc2354a9b8c82297c54cc4b712912a5612e80fc93bb15ac4ee4a938966141c0b74a9180c601942744913866e43f240ec81b103207cc40e47f18602244a3aac7550fe12a3617c829a951315c40c94a8584a6173a287c50f0d69292e2318a4a89e309fc2784a7d84ae2e8212cc259032529ee0978a7985ca17da029c1c10726014a45ac2a9116929de1169006830f099c13482ab030d26fe4df81f894df15a41d8859a94db13f4292816e94d708bc0e981ae8d4700643514a699dd60fe466e4a3188de125c14d432f865e28c21f0ca6707c2316c4f74a6789fe0f542744a6584ee0a9a531c4ff09d1064613f856f0321297e14b86468fbf09ac3ef826894b71a8471c4a59939a139a52bc4a1093e12d41bf4a538256293e181826a949b14240a14a4b84c203e2523c00104fe099c278c4f104d1290e23580010ada28a251cc30104aa058a51bc1cf0ad6065400085bb120528d60e785bb035d28ce21a903a84eb027422b80bb04e9199e1cd904d209e0abc2b48666946312cc1e146958b421a52517c4fd096614840b74a2994524232516c3f307a128ae15482af0c2d28a61b1851508d915fe846835f096615fa512c40106bd28861068178943f3eb44834a1d8ade15ac7a049f780d638ba267c063099d263600a89f68403007c1004977931a25da477c5a511dd18be2f1862e940715ac50147178ace1c5a4fac56713e9273e01189ce93af110443e49738026275a4aac06b12e523c62d188f08d070cdc0128792899f133c26c8954838f0eb40e345ad8ace1a0a267c955099e16b250dc3351fd52866032861e942f009c4e786bd142b097c3674a13901a229a507c41107c928360df9050941710ac1c146a58ad61a92493c1d9124d28260f18a0780220652501c00500121a92299c069085a00942994a01866e3f2a4d1c42d134525ce2d2897293fb18cc1c289fb8c9216724fcc4b30c8927de0ca81970396083a394c7ef0e5127d632b861493e711841e347c98f9205d232ec3ad0cba165a299c37f0a660e0a341c6570c7e1a0c30b497184da25c24f5c6491fa927a62d283ea8403110c100479987da0f92369c6570c3514ce299842d0f321b4a4f3c6570c7d278e24589a4914b186c452861693bf3e1c2f38f84840316a47d381cd040206cc0ca824f060203540b149db88721b9a352c903039e0654352819293a3035401c49cf887208dc36885a69397187430a82b50659187e2d1861e939339e42f38e7a938f3cf42f38f3e938b1e943ca436987f208341b449bfa08216ca4ddc79712dd26e610281f8936f43341a6479787e226d238fc71f0f2d10de21b842502dd26d63b8878d2151))) (q (ReplayFast.packedGroup 6 0x2312038c139160a040c24583270ab6104c578809300d60424033806302d605940b38169021a220444c8815111a04a4038889115422abc11e81f301650c9e578809300d6042401f848b000e445c0338063000605a40b58973064e059c1958319047607bc544851702061bca049c10302d200fc0b5897309160ccc2aa875f088604243a6881706a2009c049881d0b8a42941a98564903b009c0b4803f02d625cc199832b237a258a1a8c10906560c6411d8350902f2bc401f816b02ce15642a78569074a445c0009083081a0d7a1a8c169007e05ac4b98af1064e059c19581ef06a2420c54485170de7220c40b889b113a417403886f286a300fc578816502ce00041c0812d02560d442358af68e9b04240b4803f02d625cc2458af102ca059c19583190ab608ec096874d072e11ac45e9043103a00041a8837c903b00fc193816b02ca059c195816903de2a2428b8883102e226c3de88ba8e9b05940b38af102562bdc09644438ebe122c01f855906560c6421585a32096156c1d2823b2341043e2b8810e847b0f4c55d4139919604e42218b0c836712641cb413990aa2c1457885550a8e05942ac8b09027220cc11e82bb03662a8a09cc03f161a2c2458e816902d625cc53f8afd02122bc41958319117a20c43a680030252207411d803f04d60a5c1428b190272179c58890030e220fb43ec917112222c5240ec16b02ca05a440e80ff107620e40f988368e9b042445e8aa316122bc43a682bb036522f601f85470a9e005c5488944917701c4550485595e205ac0b2806710aa0aec5828025019e0334209821f156d221e0098792827300fc89b813909e5145e28b8a97150606fc543483f8abe454c240846d0d261a1c41f826a910b001c02b483f8c761852412c06b12b900fe465803e903300444ee403f95d600fa409c81f00fa01cc042c077103101f60b5816702d2207c4428075102500fe01f8b2900fa00fc45e8b98807f232c578803f00fa042445e816b02ce028455f403f80fa021401f4321904a0c8240fc16702d2207c443408582ca059c5788067010a2c3201fcacb1612042401f8afc903f05ac0b488a300e2207a412c16b02ca059c41288bf00e220fa412c16b02ca059c03b80751049224e396896880fb01f457e46bb80d21aea1f7c893102a01cc440407d80fa2c02190c16b02ca059c47388bb00e620da03ec32111ee232c4e08b09160604241f983ef00fa21c21f7c16b02ca104c56583ef01a6131410f902d145921c60b5816710e225d403888d280fb104c03e49c1919623dc0848b09007f05940b383f3007d23de0b58167119604240508aa28643151c2a782bb106627045488aa305760c84578884f10aa2bf4580810916120fcc565816502ce00fe56388f7158e059c0b480ff007e01c44434ac782d605940b4883f01fe207a370c6e10f0d2a2e80a90c693830aec0b2816702562bc2190c8330a8e05940b3854f09ce0c84271495d82ca059c096490f88e23f7a465c8cb15e123f615d811a91ef22fc03888e691972c34427c16502ce213a439c6a110f121560b2816710a9217e084908290ab019c095484f89ba01ac09648458826217a418caa301b62b2a417c3ed115d20a60de81768ef7000484643ef82ca059c1f74747832e063c2b581ee8a2f145c5748b708e7f243c422802f11391afe3bd87dd122119e6102870a8a2f06f40e08b56895b145c81b417f9062215c03b8872815305ac0b2816702fe12b4054895d00e2232a054c0a9015a23da316c7890f1e3eb42e1c6e90a730a24867903686af0d5c23644f3874a2702190c06b025506ce3768afc83030fdc104870c82ff05ac0b2817f030206cc03b8837015e213a0d9c16b02ca059c41480af104906060b2816700ea02ac03988ba82ff0574039873e82bb05ac0b3885500ee20ba084cae50212057435e8ae303021d1a0aec15d021205fc57285550a8e0c9c2ac843d03660c842798539001218b414b854d0aca22dc322864102fa170c5634321836605742a38559087a05fc190854f0656157c2b08af90432238c33c4539836605742a38559087a05fc2798b030a722b943a3800d00322c2a316cb030a8e05940b3854f09c61d1c09645398a8e05940b3854f00160ce4271812c89e715642d0862c836704240bf8ae5039e13cc14b81b289e713cc572856b02ba04240bf81ff02d605940b383210656001c000800903564134581812b025a159415d84c5146a170c10c875114be02741c2848b07da2c2429c8adb07a214e43c48b7d0eee10641b544f395ca04240e788cf02fd0576084802702fe2b9414b815d0365110e45e8af082ff05fc190832b09e60424571817e87df019c096417f961a04241f78027066a2b94190832b02fe0864221801504d223f400644438212009c0d981b1043e2b9422185550ab2153c15d8a8b04c62c0c3518fc1147615ac24486bf08da104c2628ab7864e0c841958319161240bc57f417f82120fbc013833515ca05fc0c0874700192a2e0848ae50366098c3518b0a91fb062c3a343ef960a0fbc2468b1887df15542a384a30ab210f40b28acb07de2c2420c80ff11f923360e781ae8e8f002c3a3856491830fb429c48bd858e137c4194841a18e145e7d782888213042428b87478a8e0c842a7832b0b42086433cca9115c1145e57281090016001c28b85470642) (q (ReplayFast.packedGroup 6 0xbd42378db6938317947cf49ab9ebe17947b149a792fa2634117881d04cd2636184897d045e1f8e3f180a892fb0a3456c497584ee00e24b9c55120e920ee0ec883a87af001c001835d07ae0dfa4b4c00112cb1264047495d87061f9c29184fd0db202aa3fbc49912550b6e35487f708e90b5616d82d492a7308472883931ca913062608662878714a41e147f58ad2004c47084ed0fea1b9c25985050a52145405540cb874a15a424c83812096000427980cb08dd254632b86d30a0e185a122c56b048a15924a2c06503e5056e17c8197032a0aac0ad490f8ae20802480c4bd13f123e625e839a9077354c00f83330772004c06e805908ba237405a807f107512fe56884bf055a2a7a47bc5e3014923ce189831f047523be2f1855c91cf0fe410485b491b710641b646818bca1a02469c46d08d6131c24880aa825b137420083fb07fe01ac23c80ab025a14b43d5412d826604b416f85f891970fe429d48c584a2079c18a823a9187094411d831503dd22fe2f1864b205522f610181f88e8b1b0c2d087450c9e177c5d548bb9cd2019465d48b5916a0e2c8aa48b5984a39b2458c93f21da14ea402c3f91009227602d805508c20ef244cd0d502ed2246237846b098a11c47f04477825a11dc098488d8b9a20e42e4488391061572444c41912a5219e3b8886691071df43b8836f1103122c103834490ef11ac262890e85ef0fc417b40898efa1dc41b6808906851bd6395869f0f1a432434d40358dea1ddc1c9803506d90cbe26e832f08dd21d6074809c90e34714300408f811e11ba434c38b12a218a2433c78d19c121962ae885f8726451a197c55f09ba01ac197485b871625444be48558732070c2c7877506dd00d605680348c1f157c131860e873b148c000839d06ba114c21e846b098e0122429c46f065f0cbc236485187ee1c32427c2690f4600e23c8c25f055602a2220c6c30b42172a20dc44113ae1e4420d484d858a1a74182826a908f001c00080a2908700841d3837e9077094c07c483986121b3241bc3170d9908461f183e50abe000c1b1407d8856168c03b847d08f201f40558007042120ce2b484f3201e1d4c00082b921f2445a179c4b50155093625282f3049900fe01f918a84c3098454248318afe32cc1048e2e905b157c30a482b852e19b2413c50508b202aa038c45d00e1209631b90f8865b18dc25b852b06590936227824c9047208c102820d19cd208e66582091d391d6e22888f2865b1d6c196481f892e11ba40ec2db05f602a21f0c019004e06c425786a315120c041f0481788f202aa409c55f22011fe610489ed0fe319d40fd41398b46100409c475f83463ebc0fc432789020c9a3a6c45301551c6629585c88de737040e08dcc8ddf06fc60446dd9866259461846db8a5214ac2e846c1875202aa352c4bb22b9189e21180aa8c471254055461f841232722fec719026d17161028e568aff08341028cb68623090c188424d849a03822acc523070515562ad87e70a4602aa065c52309fa11e410780ab019644a22a7cf0d0edd151e293852d08dd07560e881d50151145e2d088668a2b1144288c3b106bd13e6294835f08a20f0a278c46b10d211ba267c48107d512c60108335001e20640f19111089104762b4835f080a0472224c3af004201621f5c3eb08d5110e813819e887f114c22f8744886f133405543fd84d6099c48482db015100fe01f84f087df00fc52343eb807e28a21f0c03f13a10f2e01f87f0878700fc2bf4353807e2a4a1a8c03f14710cbe01f832e865700fc1e14327807e290a190c03f07c10c6601f8a6c860f00fc51742d5807e22d2151c03f1599092601f8306838f00fc0e34247807e133a122c03f140508f601f898c844700fc352421d807e269a107c03f086d07ce01f88ee834f00fc1fe4189807e24020bfc03f143105be01f861e82d700fc1074169807e1bba0b3c03f0db9059601f851482c700fc36d415d807e0f2a0adc03f0891052e01f8626829300fc2884139807e188a01cc03f007104a601f8248823b00fc1234109807e088a083c03f0439012601f8048820b00fc08e40cb807e069a059c03f031102ae01f816e815300fc0b14093a31209a2047c03f0706148c3f3846b0fca236a042c6a10bca1e143da87ef0bfa26ac33e407d807e01dc1f383eb069228bc8254075807e01dc8979043000e01d203bc3a107f60f9c003837e80eb28bc1f5407380d22132038c0910ff100fe0b3816b007e2bc40388017011e217a038cb0d15e201c42ac854f109e1032038c09315962a8c038809315e215542a3816b02ca059c03a884f093a01dc03e810311f2230c039884280fb05ac0b2816702d20fba03bc16b02d203fc086882302ce05a44448073116101d62aa854702d6056c0b3855906560c64084843d064201d4054814b029202ac11d807d020a0214251862100ee214c4138851087e13e431d863d10b6032c36a84b1144e1b0203bc621010a0c8403e810502d6056c0b38077105a219416a81a50c7618f4423887510ee0a8c12286d520e101de0b5816700ee0a5c4154085864201f4083816b02ce05fa038caa302d200fc0b5897314fe0d9403884c501660424190812901b603fc03ec16b02d2207c042807c8253024c56540b3904a2bc2049c6bb021205ac0b48aa3064203fc409407582ce21c40ae807500e6) (ReplayFast.packedGroup 6 0xe4c1ee90aa8207007c58c4037820600da2c0c55f171e18c43ce86b7133216025c8c6c318b52e3e2f287a6971b158400888dc816b3e9c0e680b497170a148284b87892a11fc0554b8388da159c13486770cc92da60df8b69160622063bf888094ab06fc1458898828f2c4c5ad40b5800e000c02d8055016a094c0a349e79f8e0fc452a46f98abe1be22dbc46b08de0ce42b3887b13ce195c23d85b706320eec2cb4b81840a264c7d781fa96f70c4c18f82c10b422d62552c6b105ce41923c8c5170d2a0b04358438385ea0e0a32ac55f01522ac411781b10f222a921c1c655070529ee2af82c716f6019c53d4b7f804a2f0a5bec46d04d229e40984b7b858e137c34d903f02612de61978b3496ef179c5b04b75a2a6212c5b9c48b16e313144a64a7b88da11bc135826909de29ea45ec21f11792dbe10187d496db003c5af4b69a0521cb45804b6780460352332c46b04ce1864157863b0cc920763b98ce085630ac440e40d780ce035a5b1c2ab0562099a5a2c2ab168907560ea8d5296c340341444b5f866e434a5aecffd01a600044cd811f01392af62af918691c715b42b488e30aa2199a318c64b0bc618c2445c027157a222c1fe4b5ba0ca099c14680a896b309ac34d826905ce0aa40544431886202aa5abc8b1186d22a623d849108d121862d28a4087470e8c24783808a1f100435d442f885e02aa203c40706b90bb6176850e8db7157c2e886db0c7a295a39fcead0ade3d62018c13f081100b639f803110c200b44544b55898e02aa30bc6170c3a12f46684b538c7a17225a8c49320952d3e0138b18969b06f444c4b498bba16625a3c1dd015111162948444968b09440d281e68aab13f436c8554967b073c2574a91952209a259dc6570ace203c59cc59d08be0efa498c38b126227941b74a89838605da304c60915311c062af87008ccf0ccc3334a3f8bc628fa29ec38d0a79269e2158a888daf0aac4d343118dae0c4254dc297153509d600382748bfb0b642fe498d862a2632529c5a5112d15560138554943b0b0c529454d92fa1532190c52306410a8e2b882a2932f28744cb4051804601424a8c56712a1243e009890e8eb713fc3ad45158ad2145259ac33702bd28ce2d08a3294ef008c53b4a25802e2892533c52314cd080600882008da7159c3694b0588722c1233bc2e10ced209e25d882683130ea40c44b318cae159c30a82e70da52cbe322852b0c812cb625d84990752279c18c846e965702a40b581dd021d2b863c98337001a015c0328c8e847f0814395874902ea05e40fd81f9053e08fc13782ef0eb90c1e5708306965308348964b2788ba1034204808b21192c361028b0c9143109c450816681f303e402b4b2588aa174236ac6c30aa5058636a8160904312d423080aa8e3314a438c4167819e10ec41040f9815612e407c80f704ba059a560c637094524d621989548c3f081430f45fd8e1213ec2fe48a188c61722424c10708dd208621380aa903724d4424802f1141205645a8c228de71a6c292869680730bec01c46ef8dde2b0437947bd89fe148405544ab8f7a208440a80af10350b6e27a84ab05b52c8e5758c5d037e3102511c9f514462042590c49920952c7e8a3814c963b2a8426a80aa96371e3c3748787200a438a58cc8b7157f0a5c55f4b158d862b7214cc52109461524274429185320a440544b1384f209f40544b11801e286a308c4df22e6278416385a10c212c3e2d284db07c52c361048c8a961701a4012816e8123037427683b9103228240f1809100ba0ace1598286961307fc40c4b07815205ac0ed818e854f09e415341c58af6071229ec53d0a752c16012837e95e3150c2d18af096071dcc396876d1f5a2c060d08affa35e05da371c2270dc6431a419c027036110a626e806b07ca10a420e846d08de11dc2598509015519761d285690b2e197432c84bd10650f0e1d283c291af033c46b80d095fb000c267c56d099d2be61068ff2958306f40e18dde83d32b040f44af787c60f9c03584e6910b000c4424af1885e193a576c4b709452bae6188eb103823a2a574d1810efa0532377cc150dde301a572ce8b1d260e2c74646778d1619da571c01904452b862a1855109392b6e024835e95b316941f1411d802e047256ac3fb01552b3e0df8898959b195c2af88110b3a097c0f34acb87c60c1c1c14ac784ce2afe06a826a941f01ac26885430a7e283a55dc4d10a8614fc2378529141d01de20e8076956f462c6688ad2836b0e2c8c040d5957a06d406a881c955f0c9487c855f1026097c2ce4aa380d207ca550c46f08da2a5e24a8a9388fa02aa3cac5e3238a1e52548c15b04cd0ba604e82e9013d2a262d18a0b000e412c41383e6950f120400b856d07d52a1600c84f287af11ac24a846d000e1f941eb84c7074202aa541c45308c2033a53fc5e318a122061c5888111f50f0e2b4838106fe14542b483c294db0e0456a837e86af15b4240835b06ae4232523c55f07cd290e26a881e8273019409c4627886a189a51cc505015528be2bc8218833b089c0ce9036945309a413382bb050a12b2513c5e50ab9286629084e8940708d41bc8305036927e614b864493bb01848a649d794ca05aa4e8c0a902d607740c949a785360724054498d862e0a4c0f7482b9f3a179c7cd430992fa0c244c6822f01520afc16089a71056)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x87203ac17f02ca01ac03a807d000e282c215837f070a01942d1818d0ba617241eb82f50d9209ac37282c8831b06240c68ceb02de12d20c6ccbd040612d20c4cccf1d420624104818c896b0fe40c6421d86fe12d452b8565048e0bd410e85c8848f09ac1338b151292190210ec28f06a21b6a0e3c5a3066e21ea0c4c3f9199d05be106820519d5059621585a307ce13fc03a807d066e1c64413816f02ca06242b241658b460cdc43d83d70bba10ac10e817f1616412c290895702ca0c4c18a82c3125d05be21585a307ce13fc0b78021043a01f419d8b0b0c86136412381c70822412c22d85cd0b92231431b891a904f1c643dec5a3066e0ada321c42b0b460f9c27f821d02fe2c2c4ab84e7209614942e885c90bba16444d78642848f10ac2d184d9048e071c5a8418d831a0d0a38cc07d0e323862399c52515e11c662d1842b00fa08740b78021098a05fc58583370e3231f45fd8c43104e1ef43998fad1f7a1c442f28c790f8a30dc4dc8c4c904f089c62647bda386068c61b82850f8a31e444a86808e3301d42d1842b07ce0fb41cc85eb0eda3eb43d786ab00fa168c215821d1bb91aae0888a71177518be40685ea87af05fc21585a30b9a172438c883882cb1b3411d85d081ef0524236407d81ee10ac5b2807d000e1e0c2688467134d03de0bf842b0b4603dc2a183d706fe2c84003816507cd0f5e2a1817f0856168c22f85cd0b9211ac24c883881ef03dc236414989a22d5207bc4d1098e2414055407d8856168c1bf8a0b092a119c41383e280eb10ac2d1807501ee01dc03e80070f060f9c26884c7029202ac247904a80fb01f41eb816e81ef05fc21585a301ee0f9c1f1800700ca1344263837f141612d424c843708be223207bc17f0856168c07b8a0b2096001c22c878309a2071c41388d309271aac32740f782fe10ac2d18499092a123c07b837f000e1e0c3de816588b6223207bc49502ca209c2364075885603dc2498783000e01ac1bf8a0b1cbe01d40a4852b15e1124e07b817f0856168c27f862f09b237e403b8075029202ac327904b09261aae41c86cd0b9a0c5c5d5466f88b61042317c0f709fe05fc273852515e201d472f40f78856168c1f3806b1cbe10ac2d183e302fe0f9c0038a0b0a422bdc28084fd0a9601ac58580651772210c52c89ef01ee15b46138d37042e39ec65e8e771062036c350885c82ff05fc215800703e625546db434b8bc6386a1a4cdd704e330346fd8dff1bfa0704138417f8856168c19b817f06fe282c1c2834b0f8a18bc1a48ded0c3e19bc3a4877106860fe4654466f90c212d42d181fb03f20aec10f85cd08be1aac21b434982fe10ac1528349161d18be215837f0696168c0bf8861141612d44aa862f075610dc2668bdf1cbd18be215837f066e0d2c194817f10c225543378b0f1cbd0d2e2d1842b02fe282c1a5807515960a941bf84b51c0e10dc26683e30a1614fc34a849e886f02ac208852107c50d2e215837f141612d42d18a530c5e01dc1a5864f07c61b1421b462f88560dfc50584b50c5e0a9482c8b0e8c5f10ac1bf8a53178e17840b68a0b091625542d18bc106fe0e143178e1c930b26141a1462f9cbe0d0c3b689871c321f643d7864b13e218ba5e0c42b06fe282c25a85a307da2f041f14bc78ae6294a5e0c4d7099a2f040554bc5a0621fea5e0c43f093d2efe0de8aea977707042c14b0d961a32341068d4086930dfc1a48bba977b08241028cc897770dfc22c8bba959710ac2d180751c0e2b2c5ddc50508212ee6001800102dd1dee1d680aa8e3310ac2d187190a4a282c003878280eb10ac1d2856900ea1dec8974bb787da1aea5dac5a321d101d62d1842b00e92ece1138110976309342d94baf8392072c0544a5184061cb4528405180a22ea61d28b0491ab22fc46a8a3e974f08141f88879174a09b487587c092e31b4c4b889f4974b0fc42da465f84fe2b4c8c582690da6197c5464ba38ace009c0b19143051a0a4c0548b1304d20b8430e4ba1868e436c3b7826d1f7a45ba5cfc17921b61cac238878d219211b255fc007157d2e662028017213d183e2af82c504d609a4182860f2311266e2f1882a8c63151c4cd458f84b6172a2c0c02112c90de62f38b0082e706fc3b041158abe007c5638285052e045428d858f02e633946788ced0ada33bc31886b706f105ce05a8c9d003e2b1c14b8caf003e2b1c149811503aa02d428d81b1036e07442c78b990b0215b413681730e5a1c4c2f18cac82e708140b94581958e0a5c2b681b1036e0a141349065057632ac5cf8cd519ae16046694b9f83622e6e0db8afe973333242b98b8d840a2c4c13482bb14e9163e00f8115036207440db8ac70526075428d80b5052e0cec2b98b1304d2419440182bb1956163c6598aff840a29d22c7c1b1036e157c6638cf119e6179c1bc87a70706163c6734115845e007c563828d022a09a40b48c9a822b09b410f80b5193a328410290f502f102d600f8ac7051a2e347d381cd002202d457f827b0796045257fc55713a609a2348c26b04ce1a4454c86408aab009c2aa46bf8516123435f88fa91271db43b98fad0e5a06fc57f89928f730b5c2c282850f72224c1334b018f4e1c4c802902916012e5e134826b0fbe0aa41898282972b1344263881708d52e4e113873094f7137c53d495b9512256c85549998386) (ReplayFast.packedGroup 6 0x2e7c0bc8d3717ae1caa3aec3350aca2f8413682690d12185a11fc7111f5a02944c98e54823719a46da811b167e2d0471d8e651cf20ce4194823e823736d408d8e5f06722f442f183291cc5046e6da811b1c8a2ffc62e8e48823729545948db517b2046c3ae8e770bc60294729475d9b6a29545948bd90236322c169c3f11775046e2ba82850ace2ffc7358e53166e2ccc334820520a21d7c0dd81b9044a2e9c34f82d308e21874136811b05a21d72169c20507e226dc86d896b082a0b4c3b14bff8ace45825ecce3506720ca4575917e965336d45948bd897a739141f88e3f177708145dd4b2997fe178c5e98e7707e22ca42e28bbb96362e8457a83d0870300945dd838097ff2f4c0528b2897b30cd45ec4a5594aa38ec61c8e5894ab29546da8bff1c8239146218e2c981f029472a4bff981e36d45ff8dab187218a22ebc1bf0716175a314ce551ca20fc40df8b030c512ffe5ff8c0f9c6230e47274bff9b6a2ffc669833904ce09ac6078e5299a70ca464780a50bc6171447e4c8f9ca6322e72b8c5d90ce23ba47ec26704d609b447e4bff9c6a0ce45ecce2f06522f625eac2bb15fd29566de8bd517fe39847188e4104ce09b452a4bff97aa36d46d58bff1c8a310e1f882671c7e09b41028b9e9883081467d855497ff2ffc61cc267184b09ac607c26d057623225ffd1ad17c3295472a4bdb97b238ba5ebc0250f2d2f565e986691b6a2f5459f8b411c76399473c823f9d063964433823e97ab2f4c6da8bd51cc6178c5e84bd59b6a2f545ec83f117ae02925eccaeb01492f566da8b299cae178c2ae8bd516512f5e2f182051cee099c1368b9e97ab0fc401089b497a70cd41944bd1814a393a594cc211c5e38fc5948bcf837a1d825e6cc211c5e38fc1338b6b84da2d32594c28b1c7d051e834814695af2c4c1344acd8e1a1a841f691130c0520a60de87130ec21cb414291ad15111c8e199865710f62b3456b82ab0e011126874868f0cae1122276c019007d12c63918b288893196c14140b78022078c37384b116d6112405b8a4a877306f438887a71f5a4014159c1a1235e20a2048ca0909da0acc0f180dd07720244041881708ba01725e5c56f04fe462c13486770c2d274e0e7827f007e0fbc0c88269002a274c4814b9188de11ac323852517212a361338a8d04d12f26008803e93d726644f5895a978f16ec2cc4bc5919a00e42b14bc1856a0a0a39dc7771f5a0dbc39d81a08d1f19043478adc942727d423685010d0e13a2319c78516021f740db89fb0c65207624c8495091e15b42408827103a02aa453c37b0151203650989068223229c4068110977f17bc2c24bbb8c120dfa5dcc93318b5263613f856f2316185c4c686d705c209a25aac567112d237e19a88de96a311ec4694b2389922f7a3f3c0210156189c1d5837e89cf0e2c17b44d787e2139a1edc0130666135c26683b707b61f821dbc3b70fcd2c2e41890e08c87190c108468d8aca1a344ba4af78916454a578c6c3073612f44ba4aeb9c76178c71c4a3988a228e20e9c0a903a60a6a56dc46709092b561c9839919e92b2e8028b8e953f149432342f38a420bca0a8c151019d1826247820e8b1b1634304499f84061b8a08bca9d022d1abe357891922ad25d631f899f0c8d0e561ca8974930f26e48098b16883b261c8bc40778742107403b8a931595291e4d1842d00d2119c1f248d391a61344236489f8602173a217c06505d10f8e2d183e3083e10ba3cfc2e1113d115e032847d153e1e7c4f882e908c2115c523835e8f3f11e423e846f06561e7c0248acb8abe0d7a54fc4dd065e11bc56d879e88630ec41ad4421884210c2549c00106fd10a603584dd08520f9252cc53f0a82121a52bc4c722ad1c6623e814901561c64237496188f225821f4c5a307ce0fa420f814894a711f454b8849163a13c482548178a0a205a522c46f08d6135440b4a158026048a07ec0ab096e23a2045c25d08ba022c02280fc9417034c17e815493e311e40a449af9c1a1a8470449a785c6086246ec01311b9261e000911690c3004c52243bd88b20ef21ffc20d194d08462598a9281ef123c24a83ff01ee261c2af821081ef123c20e8a9701ed084624a848f07fe08441d088612261084624a848f07fe2a5c0a48210930f01dc0a483e292af08240b78cce9293005c5af491b87522416034814901560a741f24429885a10a244ac069004a235c410837e90ef004c00e83b301da015a430c00106bd209e2b689cb0a02212a027c013074e209c1ae829d009d217605587a9080e15a41e24407802e11f420340c1863e095c06047a988fa1ea2315d0910c56097c4194843840a1b8a40ec3a1211a0d6c000881c90730ad487c4827874200843f0881d88a244c23f3c3b301551d361ff847d161e1d341af477b874a0d5a1ffc3ff15a904661568a9f02311c7e07e8a9505e20c9489c40db98da036c6c647198a4214a41f146db8e3e04da321c3b306bd170e18083050b9d15563c7881c89cf126443b885889b311ac2aa846e88571f9c3bd838087af216424c855508d5063681485c282cb1dc4513407d96462bac5df81c31ddd01d603e842b00ea1e0c0358db680eb01d42d183370f8a05920bfc5951429059603a817f02ca01ac03e800714161484273854b0856168c19b85650ad6259c17a818c843b0fe45e2418d8dca)) (q (ReplayFast.packedGroup 6 0x1a847dc877d163e28f43868fbd0f66437c47a8391071e19341fa89b90b62105c3d083108f2f10c405288271b6e12043cb49b5962e3012218c0a5104e012c21889b50862009c2b4813b225e2cce2dc8896886310c46db49b59b6e009c26c8ac709160a1459444318ea62072052c827009636d459980a51b6e26d42188dbd0bc636ea218c9b5221a36f460784310c9623bc3be8bdb091a2cdc3e68999050a169c563801f17dd26d62b68a410902454c42584d30d0e03f625184b70c29029659988271b6a39c47358e331ca202942f18e6f0ada120452080fd13692cce0258827166636da59bcc0f147e10c2599c02709b22b1c2458285221a2074594cdbd1b7228fc6dd49bb937639624e7c023045a45020bfc027160a273c0bf86bc95e30a5c58c821b04d6007c1648315062e0bec0f888ce955b1ba42aa4a1983861cac3db8bbf1511284e2f18e6286372c8c0a38627156103be24a848f0156009c304822d01de0c6a4ddce55147e395a4c9c72d0dd226ca4bac38d15d1254e01389ba91cb009c703892909b22e1c5d148c181560ea41c04861891616da1cdc39b08d520fe1b689470ef211c43c590ac8097012c6d64829903a28622e2c32715fa218208dc81d0932216423584790a4a316a025c5c5104e046c6d58a13107e012c73a81bf1ca61f861028a5a8097171408d804b1b7206fc3f082850ec206844c9872f040a2e0480287db02f51f865c886e50922091a292c52512e91ee62f288288bdf17941dc404b8236171441385ef0f7236d455282050f2216843618691098a134c264869700960edc15d88c10fc11ee66da8e510f22131426984c9076e1a4424584910096253408387e11a62109c3a2469195e211aa316c62d07a517be08d85c5155a2a943c885a10d861a5c15d85ef18422e041428691172117be0df882915fe06fc72b89530f7219242f788e5050a2d32556caa5185206f42d086c30d2e2f5472a4a63850a2daa41fc3330ada15946db856d099e20fc425915300260d5c24b8491078a152c2744a138236209c2e28a131b6e286624c885908d611e44ba852515e2316a509c81d1b6d279e202835e9393453c3e645c58236209c6d5910d139236bc6df8dbb0bca08141dc85c50e19272619985690aca36dc240884b22a61484509444984ce09ac3728448904f209c6db47d7841a1f5c0ba48279b56209c6da49ad9ce6179473749939cb6179472b495d893211bc23584f118b625745908b650a8600841e34971840a25c2303caad16090e6e303839a92e30fc44b8847113ce436c34f826d0e2d209e6d882d31b5d046e6d6811b1b79171660283ed01b9046e6d5811b0b8a26b441389b70e223eb414589931b71209e08d85c51b5626b441389c90c5239d24fdc1b713f50d5e240835722a60d6c2908a62935b36d46df85e7018a0ee43748c0501ba0fb46d787f18aba1e343f883d08ef7179c1dc4753874a15a419384810ef644bc533835a8cbb07043b0413b8ea604ec32e9162904f12048a9884b104e28622e2cdab135a171473f8ab51cb11836142860c956b0814508ca0d11ff0a1447e44f9802600843e583a709f20dfa2e2c9ad1b5636d450888ff0bc639f40df85c51cae296e5c588fc91ff303c38881bf11fd22fe1c988be94ab0a2c5064a11a28a046a4dac46d08d61a1c4e549ada21a046a218c0a51cad03f6240856908da2c8c26284d30d0e2c6c1e8861507da10c407e481d903a454a08dc11b1b611fc610287f10e15238617c82c9063a0a6a46fc3f31369046e08d8dbc906306fc65f479788da0a64235451387e2465220dc00f11bd046e08d8db50836144c7238e4d0bce1c443bb8e2d0f2e06d472147979c9a179c389872d0aba38fc3cb8b170042307a289c5131062238473a89c91359238628982d31061144e71a8e371c7a38bc19c85e7018a1d2c3d386e91fb61eec8c787f9183a32cc00788e11c66139c28948e18516286c5b08d2e9063395472d8633837e03148148fd0883736d408d841b0c662384142833910620b4c4498e5a906338f471785e707e22d84887874b0e261e9c69784130dd23f6c3dd87f91966144c0128ab4883736d420d863397a638b220dcdb50c6626dc20d87110e261e9c7d686e91fb620c4470c8e11c6920c619c826b0576323c29c81fb10620b4c289ce331a5e0fc43b3853b1839106e20d85131cf6394c73b83f1040a1c32289c9b722fd106e1b289b70aea38f47178e390516296c5c78b610e221eec1f89003221e3eb42d785130836448a4dbc5e30bce3a12319cdb5136e18cc47082d30672396c72885e7029a0fc41dc875d0f1a46546108cb70ece34c2319cdb5136e0a2c2b3863311c3272473d8e530ceb08145d3874b0cea437a319c2d3179a396c47083af0bce122c31949b79c6a38f4449c5e722fd1d7e7de8a10847f06fc1428760823708fc720811b14aa393c7188e61050a0814506460d84da2b3a11fc11b1b6a08fc71d8e791cfe396472581bf188108fe6da8a55023636ac306823e8ebb0fcc8be423f9b560a1411f8e4911ee38fa11fc23f0bc639dc1698e568c5306fc580460d9b6a2f4c142875d0c520a14306820505a6210473a8d37037e00940ba87970e55183672a8e5317c209b45c188930c191d76142875d0c5318a410282d3141a39d23aec2850eba0814420820507e22e9c34f861704da) (q (ReplayFast.packedGroup 6 0x161e1b988330b0e162459945879026172a22ac02706fe11542c38595112e16ec0d84455804e1b442e481a50abe16620a0c4551b9a009c5638293051a13642778495091e381c0a048c58bc63b5a22ac02709b2123c22a88c5163b29cc25748c592a637ea257cb1d09962a8222ac027158e0a3426c84ef092a123c22a837f075202ac265846d0a1204bc8a1816888ab009c5638293051a13642778495091e0f5c1b9814108aa12bc86185670b36074c13e8802828302ac8a184cb02d202a40a0812e895f104c22a859f036e074c15f880304da0b940bb812f0e5613147e941d78cc6430c0eb84ae911b132c8ab44698156132c234850908ed0ae644685670572176c055883789962f7a15cc5970b360ae446281e7106e173a446c88d0bb602ac150c4cb054211da446c8131119013e3e583a3009e29cc54b4bbb94a21c4a5d3c0630a7e04fc2658476884b10948984b8998322c4465748998d4a0f12187cca91bf20c3c609460d99d63c641878c4c821b0434064860c821b22640864b858c22012a086c10d1c3127ce35289f3092a235a587c205161d21de43b80aa96ab34243b38c6e964b33b43b38c4e8c1b012c4f0860d217d2b3e0338ace91833ee43d38fbd200a2dba086c10d113318445754787892a2302086d10d021914be4ee80a8821b0434575852f182504365928aeb021a1e1c0868aeb217e0a144f0826d113206dc5aa8ca88f0f019c6fc82c707e637b410187871616131437e90ef02612d56072800f217e27841548b4d803a24ea592c0c91c1d2c3e0de8a5a96171d243958b6e95eb312c103caf50efa1dc4103893e95eb06f45a64aef86963872575c0c9009504a6591812907011e863d08af50f0d2b3e199901a949f17742204999846202a2075c0eb00a91e1e51687870f1e401449ac6e916dd1ce660580211bd11bd6690841b17d91bae375813285d7287414d410d821a032402589e1217e1844136828505d62b3c6cb42eb8192012c85f828513c209b43088acf13323ce2144c9991e61082e2d086c305d6145a086c2890192012c4f082c70c2209b408685a121d235a46bb820507e22e9c37a8178821b032402590bf050a278413686110aea19a449a8419021a2e142d090e917123c641f8910f05ee22648ca8387037606e43c487871f5a40147ed87bb034605e47e38229041642243b187f30b5e17c427a86a8821b10641138739021a248249ac0c9009642fc4f0826d0c220b1c4cc85a1055206647928b5512690a26064804b0c220a2247cc8f92249184626f861113ef0b1c552880a851303246c680c9009642fc1428f2f11f20a224ccd01715dd24d68c483050d860a6a47ccfaf15dd0f363258998840f122c10383cc91c7347c1698d1c880f0dfc20386269177178c1dc48318c4e2c82414cfc1105212641cd84990fee23e423547e58b421b0c59284408d2f0fc47f2848b1121199e01087e5011e12543f345a58b420ccc8268a410cce25cc47145178d86168428b85158d2e140435a44438ad20d6a0fac0f102ad03260fa894503ea2a8c0fa84db019211bc23681f3096601ac6978443179a38c2221c1f503e601ac06480751c66136c236847108de122c52780c903ea07cc0358e3713ee136c19b83290f222bac58543e389b60f8a0fac1f5019224d471a41f58192138471a40c9819224d40648aa31b6d0326064894509c207d41028bba83eb138472940c989c203246d785a5177e136c0fa8d3307c711bc236847d0a0a12cc1f141f589b616941e4822703ea32e4237846d03e6141424580f70966000c45d8b0f0e32104c28a8831088507d626d82030e3611bc23684b303ea2f3623e850507c507d626d85a5066e07d47304bbf997a34dc72f871b21d239d2064c4e11b5e2efc5e68d17040a136c236847108de122c11380c908262c3c1f690db068e09b43b682671f5a0a141444bcd997a080c5dd4bbf979a2efc03a8d34977f2efc03a8cba977f1c6c1018bbf00ea39b25e6c0751cd52efe26d85a5066e07d619481f4977723fc69b4ba3926a13825cfc0751cb9298e03a8e5092ab0634389452f93c2298c85f44e192aa01ac27085a5058e2e44297869c972342fc1638ffb02652e2e33685ca970f01d46654b8380ea3a725c0c38d011114e639b87490a71236646c858496d7080c52d4b4d8e561cdc1594b41843e034259fc4db10952cde10288fe8a0b0fec28284db10961474108879b8a561e6a579c20521c1032639c8371050a1dd4064826695e3122c2388a4e91ff23fc4204aef844e26e2421c1bf1085284e0de903483eb089c552869b057607d43a187411f5a40148d88288936b136c15285a5066e1a542258aa48e37080c38d495b837e0e4c4ad91af0101209e6dd85e51b7d1eb61f9915114591e8610183f317411e5e69e85e31a751c5666085e31985193672c85e31cad11265098e6483e307c40d74431891a28fa20bca3f1d010fd62f28e868723198c86182b504cd0e3e3be878d0e29029637b877d0726070c01b90aa80970294413804b0c0a0a5c2248af085970a1451e40a59b7a10c4052882700961e5c6d58db51b5e0b2c1c7801f158e0a146d9848d16510e3e16589b70e261cb44da8db885970b2c0118db31b7e345c188c48d0f5a0532165c83b136e2b1c142828d052636ec602914301520b2c6d98dbf15e62bbc0a6848d040a) (ReplayFast.packedGroup 6 0x1b3c5298df28d9f178c41444fd8e261b3c0c68df289e7065453e8196885715c400c89fe87af0f5c40e439b8032379a1c1c22702210d9e8b0849907361a42111cb1b0792088c1b3811b085625a424c84f30706350c26789f689e70d9c1118499079210ac026838309e6454c68f44f392ca008430c8d7b1af235fc3dc8bf48857088c24c842b09e6454c26b8dc489e70d9c11183c908562594010804d033218641c18eb31d6e01f474d85e5172510ae1b38223093211ac42c84fd009a10ac8a9847b0c4e1ce42798de68e732c841c28859098a3fda215c3c904460d9c30c804d09ae10aa30cc11b093227da215c965004210ac279c8431bf510ae78d8f1d188e1ee479043678446216424c846b06ce0ea627e8b2d08f620c21c1c4d704450d9e1e482230932032c42c846b09fa13144b28007009a24cc24484e9075219644808b650c7e0a1420985bd07a6167c3c481b71f5a0682111c4f31a32088c1b3881d09e6238a1b3c4f304460f5c4718d18844713cc026822306ce353c6a68d511a9603141459029147e241c245875317e10d9e279804d04460d9c6d28da9114e36821b3c4f3044610ac1bb87111f5a01341e48fd100960d9c010838286ef178c1bb442b89e6013411186191af610ac6bc461989e6013411182d31ada35ac215c5e30c51088e279813b085635346a882231a8510ae279813b0856347a279c4f3009a1ce430c881d1be6219c5298eb490cf210c433461989e61ce4026881d0c311ce6279873907ae37cc6e88a8585a637fa39cc4f307ae013430cc7390d9e179c30c8eb68e731ce40264a53831a155239cc6cf0bce23e46fa46cf851615745b087710f1a33846f344f389e6013436787391daa2ac476c47398d9e2a1452946cf8d9e388c4218df28d9f0a2c36785e316c21d840df8dee8d9f1b3c2f3873895631794389818d1d4d2a1614585e316c2370a529ced71d4a26360c680c4914f06fc2f28b0090cf3d0c1698f648ea7008404747399f46210c7a446cf96c21d840df8f408cab179471544f3809a04ec2798dd11b8a18662aa9029224a370a111c867144d04ee09d822321d20e9400085b906fd13ce026842b1bfe23e46f3442b809a0d941698df51be237cc2f388bb0e721cf220ec41d1e92178c7a5441d8bce17947a343d78ea60c9c1c1c3a316390c6e2a48541091e10aa111c13b09e6088c2ed8a96844704ec2ed841c82131a845d2404d809a13642478027158e088c084831b02830f5c0138ac709b2123c668828d05260e0c0a0831f04fa1b3c13482e10c2e18642af847f131905061eb8027154e02a432a8615156211fc3134109809a009c563828d0526088c19a8141209a04242b99009114d05060268027158e0f5c0a0828509b2122c1118b2892530f2402543778bce369a0eac0a9045e07520a0c04d004e2b1c1eb828509b2123c24587e702820ddc58e882f9bfa28fc6ff4377809a009c56387e70282009c563828509b2122c1eb83f106ee37441698df286ef28fc1bb88298bce38a23f3c28d052640240b487e2836706cc414404d809a108e3088dac809b088c1e4804d0236108c24c8dd722a627da211c4d7009b088c494804d123e2074409404d9b5a24a41118de51bae20744fb848f092a12bc2a58423074244c43f3800700020134262846d08ee20bc2b888af1522101453c482f9baa370437789a8809b400c41790031f722e5c15d8681009a3b924fbc46f08d6257427e84790c4d2576237846b209613f426a8b6501560e844954929a2fe37942f38de28237046c4ae491f923e3c3c2f38f10923f17942f18f1290273bd42f38ef28dbf1b7c14d43778f4e3f6c7d8891f06850426539808f152e0422111cb3316ba2ccc1e481d70446375c05bc3a500322a1405b8327076a294c2ed813a86a3281426f89f684472ccc2aa86ff066a075c4488495091e0fc42b58565001a346c6d68c090c4637545a58c9f002a2e9c63383770156176c40941d78ad60cd40e78929004e2cf40d8822312d2274c4be856503ae166451b827b06a1188e1f7865f08fe11ec0478e070c452d7606583ad866a0adc4b48499007e1fdc32c83ad0df218fa5adc015007d2d661f9914a816f00641e1400d866a008400880b700192cce2ba814116370f245c2498d8c4e1722321c0130c8521360e7898c8e9b11e43a6471988f21c62330c06116b90a8629f82a086af15b41ab41d38556074a060c25d0181115e00b8456849721345ac41c584960712280c53f0a01075e0eb86608d5f2a943574ac1896e2b021cac39504d12a5e23c8a9695b741a45ad45598a42156213ac00104e9266e27e8ada914318844cd488d86720032183c467060d111622984448ea315ac3a8407787f601da158c2510561049628181248f0f05b408646e78aa222822c4c837011e10d62478786883b445c821841d000210d440b84f287530ea41d6846888ab08344284141828237bc0a085891ba90ae60138ac712520f5c22a84d8828305046ef81411b820f2402581410572104c373846f098a2c6c1e946e782820ae42478627111a1b0215cc4bb05720e9436042b98932125424786e706fe001c15c46c185a6375a25dc46b08de412c25d84d509961b020a0c3c90282012a472c92d08d91406280835308d9162601383d70b0f2b1c1c184d9091e1156472839108aa0dcc2c385bf2305)))) (q (q (ReplayFast.packedGroup 6 0x2e14063803d009a00946d68067178620dc00d8381091e125430480ab01d22c140b380d108be0bf4185823109fa172458982bf0abe099c1c1caa70c2d0e06026802508de11ac2ac847b0156083c07480cf05fa0d043ef437588722c144d283850d4a0f1c230845f092a152c27e836989d20aec318846d01a611c410f854f068903be0268025158e0a4c14684d9106e03bc165c16915ad09360638dd68447013401289f28223013450b8dd4807b01344ed803d00560134053822306ea0ae41b48111049a179c6e9424d84120fe44028fb90aba11c437d8fbd0f661dc42358fed03f616cc1a1848b05760934135857705950446026802504060fe416987e91742179c238846b08da123c24a838100d210b426e811102910e0652a8f8c86d30d941b48ea90bce1d745c18e9e86d308341b485e714aa3d121b4c20d07f20da43ae870b1e8a3cc435080cb1e810dd6111803d009a0dd41c083831d620a2c03a89a50cce012c2458837105d0e0e10183830bce1fa21c1ca551ecd0e0678d8f210c663a6a1bac11b0f0e3a6c75688f71d662c8c3334223807a0134588802b004a0cd41b2822305720dd41c08cd70bce2e1c39e8ccc8703013416983810bce178c68680cb1a290e0619a89a9037e01d45aa4375964a33cc3198cc68573046c5c2422399f2332414581bf0f0e1d842f38cfe807b01344ed8223018e01d40268b11004a3b7c66e8e8f1dd63c045348209174211c41b4846b08da179c2478f0322e6132447e81070e3a182407683ab007a22140674223809a2c4406382231baa0a261698dc084470f2476d8e8b19b60fdc025861110263bd438986e90fe1079e317890683af1c4c814828b1fa227ec51e41b38822044607688d681970444065413b809a009418d842d13460dfc24a891a82370134034842d09b627a2088c837009a137421486670702417c23640ff83b6408a065c04d00d210b429989a30abe125444a84c708fe0f9428589ca818f285c0264077809a00942c4404f804a1092026c075009a348c03b804d03ce385402781b3019501de07f80c7009e01dc0eb856b009a1704311813b1c2903fe026804f00ee075c6ed40c7809e01dc042c56b22c101de03b81e7018e013c0b6804d044612644b485c110b2046c235803f0b02131448c8471097e1fdc4ae8901097a104c142863f0c32171c11380850222089c490818d095a1c4c33980ff115902167ad80850e7d088e0278199009a3cd47c98623031a1ec47c741e7818e0664027804d0c4201dc311813b81ee0a2c35a40f78bce1932063c04d1bb6013c0268027158e1f9c6da4077809a18446da404f818e01dc027804d1a45013e0638077009e01346e4404f818e01dc07b8787018e0134065869902761e1c7c9881d1f1e17941dc8c730446013a07bc0c703ce01de03b80f7172a11ba0f3c289004e031c1d18b1d009504ee1eb813a818f01d4063419da3760d120a0c4dd00d6214a063c04d018e351c5c281411d1e0ae40f38ec91d3e067402542b9970a05047478ead1d8a079c764849912ca11ac0108471186a0e0c74f41e7970a05047478ecb05162ddc74f4141804e2c6426c8ac71d92122c24a82850ca60ae40a08ec5147e3b1a063c04d1a4601343468699018e0a240258deb1c2a067624c896510b2160423584bb09960ea41ba8627120212f4142828f0c7e16f42cf81b703ce067418f86f5857624ba144c04d1bb5031e37a8ddb018e210c7c58965004231bc0de82890fb62bfa088cf931f1a12644b2846b004211c40888c74818f3cd4798849912ca11ac0108471189618648d780c68deb3bac7ab88431e2d1a66346804d170a376c14586990bce1ad65b08dea8d3323e479b468d809a009c58c8e15009a2e140138ac709b20bd415c8141050a122c34685e71c2228fc38989931e651a367c68a3f1f2119362f18f908c333c5c625880d1e61183e260859889fb09ac3ef82f5113d013e010804e89df09ac277812e89af2384234c2670dca0a0c18a82c8880f0a2c51f43a188de2ee423543678d6a1a62065c0cb023612644b2885908d6001c26584d508f211a41d08830844700841d383a3080d01361e48223009a06cc1b39161147618442b887970aba1dc43c68ce11a650eb68c5827f0ade09a417c829b063a02de5538a2a809b0d9c1e48223009a12644b4803f0c32224468f404d86ce0f24111804d03320d9431183771a5234ac6968d170d420a2c51387a70ec21dc43c68d1d0f7633844f68d1f190e02dc03186f50382349a1bbc3771b5217946d243678446135c1b384fc836725a424c833508de11ac01f81b3221a15c423c868c83670eb40d94367866a168415b836689fb135c111804d0332458451d86110c1e1f7c15d857109fa39645298e6489fb15c414584ad0c9a45fc72744d7809a088c1e484fd093225a442c803f098a135c30c83ad0236257420983d30f1a18b43a94619819618622e0c3ad0b82046a26bc4d709f917061d68969007e126423583350aca2a444ae860b0b8218fa27ec223009a066427e86238c46462c13f856f0c2e2aac13444fd8446013439c88670ae213f2433c3c909fa02dc00c88671c56389c6f985e513fd219e00c8a9104da0fac238828b0d9e2d843d38df1138a37ba27ecdff0d9e13f2414cf690bca3db23dcc5e31e911d4e78e8a271e411ce6026833b09fa) (q (ReplayFast.packedGroup 6 0x1c4c4ac86e9036e00f2023c4b90a9203e201ec8bd10650036026802512ca0034023803d0ae200641f5804d004a013c54b808e808f2ea4026403d807a00340268025074620740278b97095e2a8408384d6807b0134028800d807a04ec0068e15007a01dc84c804d004a00340478047066a428c21a854b063615ac44b834504461c7c6ff80c71be5033e3d987f8818f0134012808f086a32bc7138e2b1b7a0fcc2f2806709963ed42368b7d08e20aec15c4077807a04ec0068e15001a37440068a851be5011e01e89db009900f601e800d009a009419a8047214601dc6ff80c71546033a063ce151b7a04a465783f31c46306471380c71c55033e107811106f101de0268047001a00445bf8dbc808f00f4006804700ee374460c87870772032e32a8e26818f05942f54077801a031c6f14047807a0134063804715460934214829d0ccd011e01e80c7001a01dc5c2824d172e0aec6f9804d004a2f0c0338439160a0e14023866701a2132c10f846d03fa11c40ce4077807a003475a8f6900ee318406587870bde3db2065c00d009a285c7794077801a00f47b48eb51eca3c7c0268b11018e33f4779810d12fe2b2c7b6403d80ee003401e827f231609a414282f9018e0a6c1578de315a611c46ff8e23101a306201ec0cb00ee013401e801b16fe012a01ec00d01963854026806100de00340758dff004a00f441b8381091e125430480ab01d23ff4067821f05fa1f7c15d8df303fa1d243b88e23231e2e22075c0cb01de012a03bcbc9007a20dc333403d8196012a006c11b033201dc0268025007a00342b5808f091610d411180eb06a2132c236847104e10d26557859d16c602a2138c6cf2256075e1c281d681d706640268025011e10d4111856b066a122c09d90a3213236d436781d70f4e0e145ac8c9a801b003408d804d004a0cd401e90a301d604a4107836904e203dc389871120521f64026828b0692278c4888e1084e300f40268025066a428c075812906d209c4245846f12561314352837d08260f4c3c586cf1f7109c603b804d004a0cd401e90a302360a2c13883f30d9e1e9c7ed860686d303ac01e804d066a009485181290236066431143499f12241c63840eb809a00f408d819901d6278c1b440eb94760eb2006c11b033201340128335007a428c006801101d62dfc01f837306f109c66558a3f1959046e03b804d004a0cd401e90a302360c6c09d856b001a023c2b284350a960d14111871f1bb609c403383510996247c2368b7d08e20aec0268c9f07e600946ea8fb5057317fc0fe8413168109c60268025066a15ac18d8565068a36b2111c47f0cbd046e026803d0236088c15c827108de13746ed427184e2376a15cc03d009a009408d8223066a428c09480770572247c3ae8c9e857301340128335007a428c08d81290446188a088c04d00d210b434181111525046e0638dac80ef00f408d804d004a0cd4851813b1bee36c41a88bc300ee0e6c7008ca3030237f2107c2710f55046e107811b057211bc26e8df6857337dc138c495091e013421680cb120a1374472411b84e201340128335007a428c08d82b903320eb41bc848b06910de6026846f08d60e842638a47125a104208dc20f009a009419a803d2146046c0948db484e3083c15c8199009a00f400880eb16fe00fc34183ab1eb23d5c2458406841f0134012803d05720ea40338379051609c4245846f181a13142658559078e083c209892b0d4a0df21e3c3d31bf6287c3c4420f88d611bc026802504fe11ec134820f01560d04541837c875300f41e483a90756122c13843ab88de2f2c1d04271807a0de41d482b90332188c13843a9809a009419a803d214604a46d8437987920ae40cc804d007a00445bf803f01d60e841b9c48b06d30a2c59440eb809a0044012833521460dec01f808f0cce123c2648aa50232202c16286df04ce09dc05481db01d50d162b5897d039e240c53b89d30cc6166411980a904f628da15cc04d007a36c46eb8223804a25f45638a7702d20a4c3f1412994f63f02088c373044500f60268025066a04440cc83690276023c21a803d057204a421c8b05070a0ea403b84cb08da11c489583ab06e904a615c803d06d20134012808f086a04440cc833508722c141c283a900ee132c2368471068a44aa01ec369009a00940478435027604440cc803d066a04a421c8b05075201dc6e28c0d11760f5c1dc4129809a1e1c0948ead1d3623dc75943698222066401e804d004a10e45828075134a0e1435283c708c2117c24a854b09320de415c84fd06d21164230842486f300f403a8111033201f45c28dc506f2380224cc04d134a00f458286a5078e117c22c846100ea10e40888199004a370c3c384fd009610960338bc3057e2a0c068801b023e08c410a80a087af179c7b543ab85a603da1bac5e711890d162f387b88223013401283350222023c21a837507560f5c21c8b05070a0ea403b84cb172e11b415d84711bae0d143b78fbd03f608146e043a98a961404126887b17be11fc1d4882d0b2213f433682c90472173a1ebcdd5075704441ba804d004a161a1d4c56708fe09f430e437582762e12088c0750221093626b8b968223044401e804d004a2e1412680c70752247c1ba806708722c144d283850d4a0f1c22f8a8309fa049c236847122550dd61ba804c8753) (ReplayFast.packedGroup 6 0x394c0b88cbc850f16242d18013003e2b1c14681d5063e0b0483282e704961bcc26683db076e121c143855115c1031e1e680c68977122c4fc43cd838637b20fbcc7d0bca31e20e1c2970785031e01e83cd018e2fec6b48d9d1b36179c102871313521574388872d0dd206dc0e1877d0fb205e46cb826d0ad2101c14290cb03ed031e01e83cd018e128470e84bb13be1faa25dc48d09764522250cf3d138e276479740c7807a0d9425083cd0b4616240638e1d0b46123445087130aba1ba43be88f50826037c0b7821703f2087c05685cd0782215a063cf3f1e7a3cec293814d15d21df41c28e5311ea2894035841302de031a1e6c333209a18142d0914521d2135c5fd8d9b1b320f346cb44d78a4e153c27084d70ab231ec2c08f968ab3123457791488a9f149c73a8581184d149e6268f3d13023cec1e6c48d079912ee2f38e1e8787309445b43a58b461e0c1f3873305db0fec24940479f423d1c2c08c80807b011c6c180471aee01d45a78d9b1b1a0ca46ce8d690bce00f401382ec865345146b488f71b310bb66498a491a6d011e0238e0483a3149c0ac4047804e2c6402383291bf1011e0e88df9074a37b41768075004e011c2f385e51056012c2b6896f149213e437e8d1115f231ea023c075004e0f0c7cb804b1492011c688855918f50f0e03a8027009629240238e19018a00f43968b1717d10e9603a89df1e5e3e04013804b1492011c683855918d90bb67cf8f3f00ea3e1c01383a5114215b427c896f18fa1bf457c82ec874b009c01e82ed85da344a194c027074a29b41e183a51c0e01d42a486d9012a110a176ca490095074625d81d11e9a18148a28f251ede3de447b8f7683a316843028335004e222c0e8910d0652450c56d826d04c6462412586c5098a189c20985c7106606dc0bb872b0f1a0f4c7aa41d19bf2168444580270c0a4514539862b14663fec313841303a2135c013896f0f1a0f4c02584c5058e1a6c176812e89af135c7c241d18c0a3f044459145050a260479e8f3b03a2153c24587cb1899189e013867a897712ec5d18b9e897701d430291450c4e3ddc25d8f788c4f2e8c5314623871620fa1bcc36506f1141e361850708d918663b988808c1f1e9c7dc87ed1fb61e2c67083f9192117ce6f58bbb194d07161fc821d038a26fa0b8c71313521ba40db81710ff514467f085f30a21182665b8e5b1cae181e1fc870c8bff11f426d851d0f361d322f5c5e511110a4614888d1015107de10289a903ee06dc48e45c18bb620422decde70b0e302a2c8c6570c2a2cc455345078d2a141c55e43518ad20d422c4c56d1669161e20c838d14c116060e18b17130e00d439244838726120a2bdcce710460fdc4394577841a0fe403c4559838625622a7c1c311a914ce19988dc8a23260c2aa450f80d2143a26cc46f09b211b2287c4dd106e22a440f8421034e0f92285c33910f5021e0b4808689fb1fbc33f44d9891611c487844b9801a0ed442e44ad8ed617aa241c1c31a0105fe0738156828f05fc24182370b4e1814142808b028e3c9479e8f2f091a074478c83f1116221a4626851b1e71074688691451e7228fc79d41479c0a120c04586bd028e0744241808b0d7a06dc2d082370046383c2568df883a3120c04582370046130c88691450972012a0a3c6051d863b4424688f71d9e45140a38eaf03a20fc45ab44d79f0612ee2f187ea8973008c4f08acf12c612be18f8282895b081424c83f113621f2224cc34d0f1a25ba24acc4b12ea3cd2241cded00462c642418dca891f3e1c6368f5512ea3e12241c6bd036e387c70e85e713511096072800f12750156072800f00a9058e212816288d331f42f38c7a886b12342f38f631a26216c7cc442d94a2343a214c48d0bce3d8c7cc885518f91096149828d0595101e24689fd23010f1e45089c110550eb6307859a8757200c054408b811628021d4c56d0751022e0348433046e022c35d42ad8aa20eec07682ad00b90ea6241835a87470e2c1c68c6e8117008c068808b03610e6e526846c870300346e3437f803e2db21bece9f041233321bcc38d0db90dce25e863e86d317941574351802e0fac23c811d08de135442e8345880a144208ec497033a0472075c38d01d50c6e0c6862d0efe272215cc5e31d490abe1c6888284e3333410f87fa849b0d1c1b883ed08260f92111c4dd08da11bc25984a30a52283a047c38d011d083e5898266833b0ec41084189892e02aa0b2c0232161052626e884a827711a4135412988da2bc4237411b828238ba077c0ef1d723aec2d181411c6503be0778dc88223168c03288f110a62d440a440ef81de3b342d181411c6d03be0778e91021b168c0a08e2c80ef0e2c03b40ef81de36aa07cc55d0efa1dc4498407780ee1ffa077c5a3028203bc757838b0b46050403583371d4203e40868d490ece10cc667818914e20872086c0890a7103e61c585a3186e022439b87b70a721aac2198d4881df03242d181411da603bc75080f9186e221c4aa8d4881f3168c0a08ea101923b4c077833b21ca089c6a486bb0a1e0fb44ab870d13122cd2077c5e522f5017e1c9805e81d702242ae40c787ce0fb4386408f8bce2c7c03bc9e5225501461fc8227041208744df857b0dc5011e00983a7004200343e5804706fd013e3408976808f14a45368551008d013610181fa807b))) (q (ReplayFast.packedGroup 6 0xa7e00682d31b0107c66be8d7f0bce1fac0d2cb79001a358c6b281a51ace0abc3ae8bf3008632320e2c0431921054e6c485e71b15042e085804a822b364c2f38d9482170714085804701be045469f8d3d0bce054a0e2c03d008e003469a4153808e00f40a9837f17de0abc69941a59ade179c6b8411582e200f206fc03d022a011c0d280df16f2031c1bb87ea81bf0694025803d022a011c00685a30b120ddc0a9806511e2037c4a4840110a61c641ce41a585b600f20a9cfb90f4e3ef48028b6f191104560238d1c821734c4023c047052e30e4085407f84d62c5415a8640808f01fc01e804702162de43088115150a385208ac4071c2e0b4c70040cb9f1e17947c9407f807a011c308810b16f201fc063c00d018b20dc543884b22a61354251808f8aa21a9420683a880ff1fac02dc6cf0195011e01e810b018a011c025805b091a36f202dcb3502e2066402d802b06fe04542bf807f0ae6146c10f81f90e823ef4802817910020a7c7dc81c5089101fe2f4899110b636c202dc05b0ace01fc7438e830bca1faa03fc9b70fd5016e02d8e651cfe2154615405b9b6236fc0478c04808f011c0254057a28a2a942d090690672007c46e8013158e01b414681d515a20b045bd86f309920edc02b807f01e625840834047807a042c06283e3166a168c2c48569018e122c246846b08de27c425f835906aa0d3c26888f1083e0f9c0038ac70ca6174410f81a500b6011c71585e502a60aec134826d0afe218a0a9c3f51f7d031e01e810b07c6162416f826d02a6031c1018179200a36ec5c78dbe82a700f459a856907c6054c13586e505920c5418b823503e1054e01e83e30b122cd42b482df04da0a1421b831f05ca0b8c0a984170afe05e48028b8f1b7510de146858905050b7e01e83e3021609a413382bb05260a34164831f15a20b7c00f837f00262e6c3e842df807a09a41f1810b04ce0a4c16482df05ba0c7c15d858902a615fc216c82721bd105e74384171d09054e0328017129d042e062803d021610a40a98deb020616f20a9c03d02160a5c135815305860aec2148605163222dc062832705222a6c35b842d016302c4245843588d6182c322442d9e6e3ccc1a5c5e50d4213f43c2429196320c9c14b821b116e43a42b48a6b05060a445b1865b178d02c620c8b19064e22dc55f821b0f9a25343bc84c50e0611bc236881f08ee08441418a79064a0d2c10a821f01622e620a9c03d021610a4025410b818a042c2468df28217042c01e8b790c2203140a984350f9a25343ba877d098a3f6c23684711f8e10b221ac10b007a2de430880c51e6e3c5c79a84950bce007c02185f282a737ac3e68b750eee1074388410b80960314085848d1cb1042e01e84350b46031419c8e591cb6179c0858e4f0ffe0abc72a8c2110f60dfc2bf86088217031401e8435166a396472d814d0efa23d420985a302a616242b480df0afe395c35789bb042e1a8408588ea886b092c01e442d9e3e053479043cd8bc6222215ac2b5064e0a0a173c5e7111107662f388c0818b00f417380c5079a070c0ec4429852e09ac302821b116e2de459a82c9162a08d452f86410b1a233a0ecc2d303b10f361e1803c818b00f41e682e7038603121e6c03d05ce003470541d9801a3dcc5bc8e70818b00340ec83cd08523c540068b190002133c794810318920a5c13582bb116e09b406286a10af60d4479485e504da2a6c79386b715121ca433f4429801a3caa1e6cf2d0c0a3caa0ecc1d916f20312173c03d07860b9c1e684078bce1faa1edc293051a06a45a480a8879b003470643c3801a37a21a5cb6312850b9e31082db8c22092e02581718b42003426d82a5128a14741f185d9159212cc29f8543086d03160068e50807b092c01e81711b3a0b9c0628d9b052e0f0c6b440c5891a2ba42f380c50ffe0e343748d9717f6146c10f89b91ad105c60b8824b1b1a00f43028d9b1ad234dc4f0826d0cd208141f888f7119221e486d90d905a20b6a125c24b05ce05c401e83cd06960a5c45b810304d609b415d88c90b0e31321a5c171049600f417383cd06963cf21e6cf85052e0f0c797434b8832161c24c801f18f5092e173803d091a092c194c7cd0ef21e2c289424b84960b9c3108171007a0cec4ef8f2f091e3ee4389801f1f7a1cb44d9424b85ce12340b885a106521f343ba900500962784163826d02ee06dc4a684c504961a7411786c50362001c5c842e79c0a0ca41738dec865305c470742e792a600f20eccf35169e3c8a0b8cded0386387401e8ded02e20b9c31085a3066e0ca400f834b124e076443d8285078e1e142ae87130fba1df4528837f022a101a1a5c2e7003e0dfc246833b086a1c4c3ff842c865300f46f6817105ce168c19b832910f618841e387ea8653123419d84290aba1ffc3be893f18ed0b9e5d18db682e301d4702403d807a37e20b7cad519f1031e1bf8115166900f601e80c702de05c40818d9a82e320ec0b78d971ad2081400f81711b1a0ca44b78a811b3a1df414285e7135212348c082878afa28f20b8c37f0b12324c6cc85e302e105be0818333050e0b9c00f84a1009624e40b78a8105260a340ea831f057e0b2c1e3888e85cf007c199914520d22b1c14681d520ca09b4025893902de05e48028e1d06961e9a143c83b003e168c5018013122616241bf8287078e) (q (ReplayFast.packedGroup 6 0xa5436485528a9f178c2f28f7e8a83003400a803f0ae20fac2388a910a7709b4293ce0d1c1226bc29345378d42149e2f2886b171d047608e82950d92191a292c2c304d5145650a85c51b4d144e00881e3145e2062280cc95024632fa27ec4cf0bfe0a9227cc1c1117d138670181811949135e4e18b49134d113600080030ff60fdc4ea821f089a3fb2266c019099d12e600181f28943137426c449d8ed6232a21bc38b086d126e6bf85e51af50fee44483fa89333c842f28f1c892b1c4c38890290eee068c4228370891f0c7c16e8978890f0fc429d876d0ede1ddc3c5893f229e0f4223bc5a30e1d115e26e80728893116c2e7444186720ada21fc6811e6d10e62a085210a4903ae2d180ea886f0e3462743e9a0523d5c1f489070ece3162067cfb920063ef4067443594fe314a214c1c1075102061c981c1010110961f9838b10d2453c7fa441f8e2e07ba20bc6bf1e69100655687fa874b1b1c1d243fb9ad60fc407c43e99e2e06346ba43e39e5e27fc6c643dd866a16845828439209a0adc2f043cf82d6064a12fc1ef1186097c22043a987161b0c0408285209e1904245864907ba23ea040c1a101021cbc245879d11b10e9628a869c8417087c11c82310e6202a40db8578832f1b0c2d091890416065a1aec491020e109c21f874506b90e7638987111ff2400c81487770f5e104c1f6835d070a0edc1b78ebd0d5630ca1c0c7130dd2262c15d85a11f721ecc1fb90030f8627b21bfc061080a21d2186c4410fca1e020cfc1a1033e0a1410f830c86f33cdc2f28f3286eb34142f28d0286b317241e785ca86ab126c2c143519f0e17947c1434f9b3217946ce434b8cb620942e74329976e1c32188c1c1072642ac1888584863717947674311891622e20f8c1b7032a064c13681ff03e10bde00e842485cf005c25c42df801a0d4216dc1cd109903de006885c819703dc06542b9886a099a0b8c60502e10ad600685d8853f100422b4291801a2b2202ac01d00a909c62a58500849714ac560421b828e3a42021c0a70085051e0a3803c83e3179456641e98a961b9a0ebc5a3020507160218d18838715b427c41a5858e024a08dc7fb2082239a021c0431b95040e43d80ee818f168c43d4043801a010c6e340b18672168c2b280b111a615441fd83e8816311e41aa83e880ff0ce429b404380fe168c1e48043001a00f408d407f8086003419c803d00fe02c42d2910d0b424134520848b01de2dc428340b18162010c6e4805716ea3aa42f58ea480ff0034081807f221a03bc02b8ea711122dd415c407f80fe031c74f407f8206015c03f411ba1d203ba081ce891d1e2dd4081410d903e11da021c10d001a010c74e410d808600f4086811b01923a2208dcb85021b010c74d810d0672168c2b2832f008638ba086c10d00863aa474f919709ce0bdc1f885e51d460e347f28ea510c230ba08ac48d03ae2ba2086c043018e3a7c2d1811a818f222475485e71d4d010e1c0803d0086184457586111c5902c601e8dc0808700f4021800d01de02c40c68713018e3b2c5bc8e3c818f17946e485a316f2142c71c40b18086043474740438832010c00680571d323a2c17b83f1221e2b941c68fe50bca30b424585b71d29010e00680431d1a3aac75f818d0e26179c76080c90aaa3ae2021c33900861684058887b0206031c389818d1d163a3c152894508e2201466240c7822a032406341159d92178c763410380ae2224063ce970bc63a52058c00d01de106402b8e8b0c463a4a03fcec9131a3b2a02bc4190635010e006807f00860f242d180ef0a16037c389818d1c59010e021805680ff010c5bc805780ae3b2a021c0431ba5015e747898d1d91011e0c68618808722242f38dd0807b00f468c8047008602c403f800d007a015c719407f852e22dc10d807f1631015e0588043007a031c08185a1148243a41f180571d8e3b147648c3511de123442f41039b6a38ec2d190e90b12037c2ae877d091a23d471c8e37082628fc1d28285000e2b1a06fc3751db2179476a40c7925202c601e8381008600f43088b79018e0a5c45b8b1904d60c9c15d82c305222a6c35b80b11d960d2c76340b1807a010c06388b7052e09ac16182910161031e3088b79018e04546e44043807a040c697803d020635240068d4501be353c6a08d430c22354444980428207011c081803d0701040e06f803d02063abc75a8e310c222de475b82e71d59040e01e80df008e040c717861116f23aa475383111d3d040e081824b009638ec71e848d0bce1ffc38982af1c6e1ba460e851b06fe087c3fd8cb2820718440218103003e2b1c149828d03aa0c7c4018b13022b374436789d8820718440218103091a0ca2081c5871879010e5bc8ec91d962ba42f382af07161c4c61a8ec50dd2010c138851a81bf037c01e8d1881bf037c01e8b19004e371a06fc03d1b8a00f406f8ea10852040c74f8587185d037e01e81150792012c01e81150832040c6e580df06f2298206fc29704d629ac55680de822b0d940d281c3085204520e1cdb5034b37245bc8dca822b0a5c372826b0c0a2b74164864114be0c5418b8235096e233c24e81e90a52164c2e7410b891a253206fc2bb057e0b0c0fe80a9043e2342023cdcb007b011c01e81c31a3900f601e804701be042c30881a516f207c414f82d3022a0abc46081c517f1) (ReplayFast.packedGroup 6 0x2a4244818501e20ef4352805c84bf0ce40618767002a00fc12f800d096634d212fc0c1002a00fc12f83a109222994568833901861d9c00683a306b20ef60b58015160e03fc054818501e22274003815686b3122c0cc831f04f61b944798a91050a18f42af85f506b10e8e532855884bf005401f8a65018620640ff816b052a09ac15d842c81f71a941de40c381f618440608015007e03ec1bd83a30332097c3ef83c10cda1a4c26484d307d21544204855109120e6c00a800d0a520c9413b90911522259c2e58275087a030c4464529815205ac08e80a112e6098212fc0fb06f60e8c2448015007e0664532816b023a145c36a825f04c6063a244c0150ad62a4413b89d0874703ec1b3c015007e057215bcdfb181a014c6ff40fb802a03ec2b58a9104f609dc4e8801501820e8c14a826b05860adc01f800d06ce26b400689551a690d9e01f882709110ade00a80fb0ad62a4413d83a3052a09ac161839b018200fc1d0849706720aec136800d21460adc1b3847108da13a414e884703fe26b486f42b781f60ce41d182b70182005401f829504d60b0c1d0848b0ad62a4413d868f05f62b7415d88270ad61c4438987770dd20dc40fd841303fe173c2c981928a13317c2f28c62892b306c2f28c168737201c1cd43a3802a030401f81990746161c22d44898742122c38889550eee46641b743a3802a03ec2b58a91018200fc22d82c30b020e8c13583e9050a1a94136836708e211ac41c805b0e421d8222dc3c1001a0a641d043c188da24cc15a43a380c20bf450e82c30b0209ac1428015007e03041f480fb00b605fa0f7c5e3105105fe352856b002a1d840db8193011a1254245846b097a167207dc3390182005401f80fb214607bc2af817f0746084426583c114ca05ac244850320c2116c228855116a624aa281c847213e04f407380a8891309ac37281250a5d0dce4cd837309110f0606080fb03de05fc1d182110996135400a8339214600fc0cc87df057604941f4855107810fa60068ac48783418442381ff00b6437a1d1c0c101f607bc0bf8061002a0ce4851803f06262874161826b04d20c14180818b006203a405d896686cf0034293417f80c2005401f800d074205fc10882990a422994274816b053a25b2108c0150672428c01f846d128224cc14e8509056a275c423417f8742003418a817e83df03ec0608015007e2a4413d8277042207bc0b580a90326039c4ee8251006304fc030809f006210242368451050f048406941ef84220054548827701f6018400680c1007e066418b82fd143a0b0c0f7826b0266064c14282950602131404680d308260a1c02d855d0f1a0f4c7b8865d18c90a1e19c805b0aba1c4c3be878d06da0f4c1d183e884230054548827704f603ec00680c1007e0e8408e817f850e084208ec061002a05ac0bf80a881f7030400a8199023a0d9c2c38015007e0e8418a800d04220c5c1898015007e24b44998c5b01f60ad4018829515cd0d9e00a800d033214a41e0846b08da148400684e90a9610f4281829d0a9204742af84a314ca05ac050836701f512ce4d689548783003400a81990a5200540cc83c104d20b2418e848e8783030400a803f12660034496843d023a157c13d8277031600c405483678782094c2e6411d802a2a4413b800d018200fc0cc811d0b0e0e841b3821188da1484274854904210d9e0cc8587050f0e840068933096608462ac84a2823b0054548827704f600fc00680a902d6064c12e803108da11ac290852909d2201c08e4031925a08448418031213d08461d08a4d122e047614e80a08183005401f857107d61ea4548847904f609dc08e8211018203fc162826b060a0d9c3d484d3020e0edc4f34211802a15c4548827704f60fac23c803f16560d1416286b1020e202a060c11d002a00fc060815d858a024e13583050b42024a060c11d002a18442b88a9104f609dc1f584790f5202a40b5810f175a09440608405020e212407b815d0a56173a08ec11d012215c400a8a9104f609dc08e80ff06721d9c2a083eb007e08442be83210e2227fc6cf8da71f5a36945748fd10516123414343218ae22a4413683eb08e200fc2be87a713fe1e9430186a1063336a43ca8da2823b00542b88a9104ee09ec1f584790f52066408e80990b1a02a40b5810f175a09442c382c9018209ac20280f714620c8418c85ce8b1b066408e80990a8215c400a8a91062e463408781990b0e07fc1f58479001a0ce401490d106be0e141e2854318b611bc15a848b052a0dbc135913b0ef1161e00685298052319a04cc0150ae22a4413b827b07d611e43d48061013202a40b580e7021e055c5cc825101ee29142a3852901a5026600a8571152209ec1f58479062e46340878099149a0dfc07b90910729160e14a849705710e5611c843b0d96173a04cc2fd00c215c400a83eb08f228741618581011a02641ca80f701a6114c1af458185fa0b0c26a90ba8af7320c2f38c80823b005401f857107d62a4413d82771656047402d857b002a00fc2b883eb0a822a4413d82771656047471481151c4d15fe2f185e5190915f61bb8057019515ee00a803f0ae20fac23c8a9104f609dc595811d07221504136847100b61c443d387a50c061a84715848d05161cea2b9c5db14dd084614a82b9092e190c202821081ff02a40b580fe8ab3))))) (q (q (q (ReplayFast.packedGroup 6 0x11c4235848b10720dbc39d8385050a14941a441578bd210743c287b50c0219240c68157055e379a0c6c56b0a26078c5a440858bd2030a036c0850ad617a4023816f006200345328367015207742ee806d1692166c0088659070a0efc229892b0a96122c125833112820dbc2e7826b098a1dd43bc877d043e0aec7ed8fbd03fa1d4c309843e810b00c42f48047033202140bf80a3194105fe0b7826904ce0b0c04cc1d305360b341928218810b00c42b585e9008e05bc0068a6506ce01b409980a9002217745a4859b0cb20efc495854b0132250413584c5057602120b7c27b100504ce0c181dd0755030e2b58a91008e00c403680a3818624b449983e90ad60ce42b2827704f6011c01886a5097a1be42cb859d0bba16ec2dc81b703c62a5405180a8818709ec023846d08d6135441c80c30d4a0fa2061c56b0672159402380310df22abc2cb859d0692144c2dd85b905e206dc051c2fd0586034c0cf857d201901b62b58a9104ee09ec006833906ce02a40ee85dd03262d242cd909b0cb224ac19685cf088a114c09183be808f01b419c8aa9008d01b6023806d003200fc6dd406d80da011c00c8571152209dc13d826d07d611e423e8471007e028c123855915a20a1405480bb01860edc12c40c3904e36e432e8c04817710e440f40a3814614dc4388e870c963a02036c047176a011c0188199012200642b88a9104ee09ec1f58479007e0034061839109ae043c0ee80a9017601b207dc5db0762165a05dcbb5003215c4548827b07d603ec11c80bb04d5030e5da8091003200340368bb5003215c4548827704f60fac07d826b052a02a40ee82310bba2d2453786390186173a085ca9104da0fac2388536817700642b88317060a02ea07dc0190ae20b2456e82fb062e02ee05d8219021d030e2b8801907d611f40a584f0817711e423e80bb06be020c40b8a39089102ee1d88595072a02aa042c6811961014e0b78be4808f36bc07d8053179236ec0298bc9067236c402380851b6a2a8c26d851d02522504245829d15b2104c1b883590efe063469c408580620ce464d842506b236e2023c0531b6200c40428db500221e4c05d80c30bca34fc0238e8081872554441838b1a71021664d81811b7d014e07d80c31b6202146028db900a607041d48dbc8187030c07dc00d1b65030e6d880fb0332030c6dd40fb980a0da46df40c3a31609fc13482f905920c7c18e82dd05c20a0420f829a814726dc1fa40a199e61794677406d805201b444640998ad60cc414a8b4700e10236118826101a500ee10c918d032500c60cc80150146018c018857107d61ea4548847904f609dc01d80ff05fa0b0c09984d5076e279c055403b802a161c00a8571152209dc13d809916560d142c082e68063005401f80a30c2200ec19c80310ece03ec1e084c509ba13541f486a5153a023420e800d018637a41fd810a8063028c01d8015007e003401883c109aa0fa420e8de9033200540518c67001a00a401d80a10ad605fc13d8a90814302846f3417f8146018c24482fd143a0b0c135828502fd00c600a803f0332028c633800d005229941b3816b0422140c26e84cb081203a4841813d133200c20abcc51086a21bc62a410b9e62105c79940c39e2a3c7c78b810b1ac503066f58df51be217ac68e40a3807636ba050c437110501c659c85988077005401f80a116be0194051803b09ba0cbc4a08a91080604fc13b8847143a05aa01dc0a1014600540068945007e0ce40388767017600ec0608d3304be34d2060c05b12a900ee032801514ca00ec1358269052a09ec0b581f5015100ee53280bb00ca251400a803f007603040b58545059100ee53280bb002a2d7c4a2803f007603040b582c904f6063a060c29505fe154a05dc3390ad6057a051c0150ae2028a038c199014200545af800d005201c40cc80a10182251400a803f01761f7c164831d034d02ee1e084d107d215445af8945062e4244061826b060a0c0405d40c3878213441f48551062e42441898b5f128a2b7417d80bb8952030c2174071814200542b5807101470a7c1f54071802a15ac548827b09120e6c0cc80a101822d7c032800d007e028c1358305060201c401440a3802a06640508b5f001a00a400a856b152209ec24482fb0142251456e839b033203045af8065007e01c61e080711386055c05180bb07b21742038c4d10ad600544a281930d7601c4061ca671415030600a8b5f128a00fc0068a650182030c0d3826904f6047401441a7859209ec24740c380ca0c4c14a85830736099c13582b909222a640d3868f04ea0f9a060c01516be15ac23b40a18186028400a803f01820ce43b38ba71282135407d83e90d4a2a74046800d12e6154426f8063033210241d087df0d9a0494051878110fe173a1d0c317058642442e1826a811b018c50481e3103209dc02e816b011a287207dc015007e0ce43b38ba71282018c0068a6515a20d9c0b58819074209a413d80ff01520614078809f01f601721d0c2bf024a02a4078908286cf0a54292425f9a4e34ac35f8d2881430304061825f06f60e6c1d08367145209dc07f80a901420614078829d08122b4422c805c87430ce406187671a2d02860b580a901e202821b3c36704bd0d662b5904c84bf005401f80c108b6030c0608a6515a2097c5328015001a0dec3b48b0701fe) (ReplayFast.packedGroup 6 0x106c5d98c128253286c6924127806237e2084c0310076033c70780311c0a37e470f8e1b01461e9c3dd81271c3224dc0848b091825049e2ae87710efa0054018838b067e463c46d841318263494030801d1ffe2d0c10580fb84ee077a067c0311c1e00c470f80311952060470d40c38ad609dc0f081948077024400c803f007600c40608019066638142158d2504e636da060c0310147387c2f28e1a807700ec048c0311bd900ee00c803f007602340188db7003201bc2b8833b0062024470f8e1b1a4a179418787110f0a1ddc7d687af0f6a07c400c8571006206847e882851c3a2a44188816f04d609dc70c82c3165500ee00c803f006200ec6f6408d8062383a029c0311b6d00ee0188053007600c4567808d012200c46924091803215c4036408d86a200642b883e2807700c401d8053997a36d473d81811ced014600c857109e60b94028403b811a00c42b8801900a6011c0cc816f00a200ec135812f06061b7a046c0310ae200640298047007605bc028808c808f2734271403b807600642b88a9104ee05bc1b2803105760b0c054804708e20d8c8468459081a13ac2a483c503ba043c0ff81fb1f7a02441a88fb8812311c4846838503f61d0c3bb836d06de14642538415132a060470f4047803215c4548826d0062011a046c26b026204bc14a806702b101b61c7853880a72964041836280a317dc2fc8362808f386c29b8e1e807732a4018c031008e05bc01d82c722e6137c1cb8b7d0bee04a201dc04716f200ec0068de9001a00c401d80511792014c0484051807600346f4803b008e05bc553805103da01b2028c03b001a37a4023816f006217dc5538199011a014401f918b04fe000c38b8a1d01310146046800d007611c4028804700620664496853b0ad605bc006826904ce2a44161809914ca04cc05485dd1692166c32c83be81230034704408d808e05bc01885f708e22a9c01d800d00a201b401f918b0ade09fc41b90ff08f6000c1428269145228ac30b863b0c722874048846f01521354093808d015502466c28d73101a2fda036c031001a3824029c4e11c1901462b88019152209b41f5803f0076003423885268077011c028857100320fac23e803b09ba01ac096846f06be01241f2403b807601442b88019152209b41f58471007e37c429b8df4807700ec0368051003200fc0238031142a02442be832112aa364464b80530a2900ee028857100320fac23c803f00da0e445488277008e05bc01885f708fa066401d84d7021e077405482fd058604bc26a80fb015500ee03680510ae200641f5847908fa2a44023816f006200340cc803b0182003425180a28183150c0418fc281470c5c3ef800d067211bc522866d024e3dd4046802880db011c0b780510ae20064548827706ce02a41f584bf006217dc23c847d007e01b405d80ab01460ecc12c40a384da11c4061828504c6052c23784c5014632b460b8e131c420fdc483905507a1028e05180cf018206041fb83d10f123eb44838e24829700341838b7d0253019c27740c388e209ac15c82bb0916030c6568c171c4242ac3bc8fbd1315030e06180cf8a6e385a061c0a3018206044c587430eee42ac71240c18302306a051c537196101b62b8816f00322a4413b836701520fac23e803f03ba17740878b4914de426c522814b06950146036805080e3462c13f863b21fd01b65bc804680a3011c0b7803100da014403880c104fe462c2b780a281833c747998cef083a1d72038c03100da01440238df104fe20dc5e4918b02de0d9c53280a9001a102c55381ed21fe1c5c238847b0c7618e41cf846f09aa02ac2ef8de7086e030a028c071006209fc023856f231601440b780a3870609fc13482c30ade2f248c5803f02de003419c8aa7145607b4054813308f617740c8859b21360efc2a184530ffa173a038c06d00a2028c6fe805b00e1028e028804700620664051817e80a70fdc0674051808e01b401880530182014413f8a2904fe09a40068bc9073e20dc8c5816f06ce2994054840b154e07b487f847108f618ec31c846f09aa1f4c05585df011a2434061c94708260984232408d884e0232028c031008e030c008812300ae3e2468580511b21015e02b8d288187384c061838b025213147fa8cac8187121c63f40c1808e05bc1b38a65015215ac0ee80c104fe195c45281908183011c0b7836714ca02a40ee856b001a030c2ee8b490022166c32c83bf070a24ac229848b0662092c2e7836f04d6087c3af877880a7011c03680c10062011c0b7800d154e37f48c58bc904fe43fc142863b04d2192423782bb1bf6131402986ed1bed014e5f2805305ad03060b7836714ca02a40ee85dd101e37f2036c04716f201b2038c04700620632036c06d008e01c42f48de7033e060c00881230181067e2f28df4810b17a40f7407180da011c0188071010a06362ae89550ee21e340c180110246183c28087ad1b1d060e157888307163052042c071008e01b401885e5010a00440918183031a3e340288d94831b015c69641839a1a015c64c40858bca17a470b8487092901c60188df719460604700406d867215ac0af806d0ad617a4023803103320214008817f04ee060c0388157872243e44744071801a16743528070810b15ac19c856500da17a4023816f00622a441368085083a1574388877d02ae)) (q (ReplayFast.packedGroup 6 0x212c8a98b230c2244344e586ad0d0a1a2c13582690e3a09e4047810702ce109c17883cb0b9d02ee66a85e719ad01f601c807d01be001406480850fd602ea06fc07d00722ed406f410588f2110a06fc0050192168c03984330d76134417640c1879200140cc80ef0ad2057a03ec03900fa03043c387eb010b20a404283d68183001475a8ead1d6623dc19c80c10ece04a2060c0051d6e3ad475985e31d5630c427c8eb10aba1c4c3be90290516123447a9123022a43cc209821f0abe3eea03ec039000a01f402540a58a9e3df42f38f7a80fb01f4060861101490306567861100fa1fac05ec57f0af5029602d83b880fb2b3c0028dc70c22001406f800500fa37446e98569022901f600281990dde00143b0828b1ba100e605e82a7007202940348339020201f43b38abb15a236c402ec01d00d220dc26e836716fa22a415f8421015602a41f280ed08b20344128805c80fb01f419c85a308661aec088887b01822eac2e486c9171904061e480050332075a05ec039014a02f403483390ece2aec00e807308661aec5bc84c7036502f601c80a5017600140648b7902760a140808bcf181902ee0028b791c61029603480b0807300145c2803880070ce42d0904d221a1b0c520850701761a4426f846709220d7408380030002109c3f281e9017a235a041c56d0902164201cc039014a020c07f8105000a30e402587e1106e06dc0df8dfb0b6e0ab42488188820b00e40528123010700e40528083001e0412094c0051d5a3acc75b8cc9177a2142052c017014a454c240856d10960426262859101d60aec33b861d04da2324002819901de1bb40028c9c81d709ac134863b04fa2a9c30a40a5802602943f58b0f0929029600b80eb000a157438986fd0f1a1ba464e844d1b9100e601c83390ece00e40528109024701f43f080fe80fb00140cc807c82130ce43b3810581fe1fac080cb0f0a1103fe0028dc4814b00e4543803906721d9c07f87eb000a029416f804a814b040400280a48203081461c8285141a41440de8c7e81ff00e400280eb00960ce43b3800503320b7c05d80ef0e261ba407f847901ee0dfc074813d173207fc10a81fb064a1bd207fc00508da11ac1f584c50996122c2af839c81d700146e980050bca373a04dcaff0ce61f5a01cc039013600140808005194606646e2820318720a14828807d836e01f438286a51675026e01c8083800a37f45de8e010bca1c343f589a11bed00e600284cf013615a41da83eb08fa00e404180eb0156125c522804a81d715a42ed83b1084e15cc2cb8b450c72173a041c0dd010603fa01cc2670dca2f0401c409b81360014080811701d5026e002809b0203048c02540ff897e11f423c88768137133c04d40eb833200140f582170dde187c3b081011135026e002809b014b17947128c1b1c1a374c05283931431026e00281991b9e1bbc30f8a5a813311c42c8406380c6039400e843b02a102062b884fc80a72e9c4a0403b80c2026a01cd0e90e021914597819c800b001401d8ba300a500c600a83ce800b00c401d8081000a00e413f8199007e462c134837b002a0b1404c403984fe15ac38b86d312a204cc09c86ad08961a242d68765090a02a40ee86a2800b00ec04080390009030e2b581dd0326096c1d6400586b20014061837b01d6042405440eb8ad607745a485dd0982166a01cc0eb007602040088a09103215ac07d856b032e0b1401c816b149e0412075c03b010215ac1ac85a10d86002c002800902664624061837b058a098c054904f0c8207742ee84b70b3642942e4408180760204046c56f04fe052a040c0311bda0234040803b006203ac70e8aef0336255400e8d2481d702040758571006203fc72f8c271c322bbc1f884ac81ff00ec1bd8199217e2784163827701fe0a6a040c0eb010200ec2af86c3034a36ba040c03b06f6145c162812904ce0a3c054808103b600440c7824f0619020601d80eb06f604a413382850abe1b0c0d28571006228a46138d3707ba04b47a680811eb904a613b812881d700ec075814b8266413209cc2c5052a0992099c0051521042616280ff8b420e92075c0eb021209dc13d803b0b4204a409980ff058a0e92099c0311ca600ec008803115de27fc70e8db50702324c00e819a81d700ec85f827704f606642d080eb0253145c13186d4821300ec7e08031007604240998129025b39ac09c812d1c3104e62148e74825300c40948e5e826700c4613412d9cee13e473c4129a10200ea084c03b058e42fc13b827b0332168428b80eb937a0692067c27f04d2462c2b786170f3e1acc2a48ab681233e047ca88511f3100ee01d80908183168c03986bb086608c427f866f0b9900ee01d80c10ade2cd2060c0cf0076042403a80150062030470280eb006204a2075c06501d6304a084c03b00ea00ec08480310022028c094c793024f255469241098062033c65480a31826127470240cf819e00ec09c8126819f00ec0188e1b1bf232a405185710032387c4ff82090652349201dc0910062383c067803b024e2d6c13f803119520fcc01f80030022462c1348c13050a0be40f38e190212064415581331b6d042615d8ca907de07fc16e81fb1fe21d2420986fd00f23fa406c8d2521360342067c109019e005401880a3025a38642b5801513fe04a2096c713205236dc50d80631a4a) (q (ReplayFast.packedGroup 6 0x176622802118a900de00280371b85015e77f8ef71dda3c142738d58804b17947524021807201d4010802500ae01b401c8af3001a026c6c64021807201d4010802500ae00e419a807d001a2cdc5878bfa804300e403a802500da015c01c800d00ba0084654800d04062c2c46f88ff1b1901760068b0f0f0e022463680bb03ed009601c802500ae2c4402e402580da00e403a8039004a015c0068ca91616237c707406d8072015c02e806d00ea0cd403ec005004224e4025405d961e0172036c06d00fa1e1c0068099018e080c0488f5d1aee0ebc4cf90e1036e26ac3828126812301d400681c30fea0242063c00d19ee1fd468740998f0e0034654871b118235dc0e1834e81132fa438d8bfa80fb003403a8787160a01b44ed83a71ec63d5467b8f5d040606fc460897f14ea1c9c33987b313d901b602e800d037a2dac654405d801a304a02bc039000a00346e5404d87f22ec42bb403980721fac0264039806e381401b8039009a1e1c02b805d00da0224032811102a614e43b88db309ba11b4148847100f901b604483390ece1e1c6d9850f161e01b2044c2d31c0501b663585e718d1017619d805d00da3294101808911fe345a044c4dd044601ac2368b7d021a0afc2fb406d80ba015c6528b0b0ee202646d9405d994a1e8470140578f0e0422026c037000a371a021c6db08e900de02b87eb0072015c021804d006e01b402e80890a720cdc0638ab51b2d022602e8065066e168c0638089166e22ca036c0390086015c036804c814706f4159406d806e0cdc091405d800a03240514037806e2de459b8d16806f00dc00280c900a7044407f4037806e1cdc19d806d00ba1374029406d800a032419b876700da04ec14281a1037a1252036c0050192137426c838d092900de00280c9066e038401b805d800a032409d8285040a210468b40378dee1df43b38495037a0e3401b893e809b00e402b8043066e01b4026805d018e03b459b8d9681db210c692405d96d2017458580e1066e031c59b8d3880bb2da402e40e18ee21df403584dd08de11b424584710499017619b85a3018e050465f404d80da0384585804d066e2ad40638d0e809b0384585806d16d2013419b80c7197d013619d8069157601b41038b6901c21d2404c822309ba2c0c15384a116fa06dc568838505760174382804d17d50386036877101da02641038b6900d217a419b85a30d76031c04483ed07120e1c3b883470dfa029c65f820316d601e403d81b901c213dc404870681db01a42d1808907160cdc0638e18813301a419d88370446137423688a908e2108403ec799068d01b62d180050192028c0a0882680af001402180c907920cdc01c819901de168c081807d038a168c034833700ae15745c0806d0389015e19d81c50d7601cc27f84330b4610446e58b7900ae04ea03ec005019201f45bc8daa80af15442ed892b05ea1722021c0430fd6015c02180390132383c19c82071822081461c8767050a210469140c581560eec2e04099818a17a43c38e171c1e329c1ff85e716d20fe470a8e11131e02645d040c58f0e385c2f28e12817711a44b88c7681371e1c57986751b39015e02187eb0072010c16980570f0e175c70f8e190bce25c470e40578fd60b4c3c380a2808703b402b8039000a3ee43d9855d0f1a1dc437e8043038a066419c82af19c203bc61a85750ece33341be83f917623fb202bc0ed000a00e46e4800511220fc4245886911622e1419c8005038a015c036c767180d015e00281c50aaa1ba437f83f106760664205821700ae02ec104898b00f60aec09a826b04d2012c154806705d5015e31088910922155437486ff07e2001464e8119080208244c5807b044a088445182bb059e0584135863b12f500e601c805700da026c06241279ec2179c7b140c59aee2de4699406d80ae001401c81c5166e01b204dc005166e0712036c06d000a026c00281c50f0e16241a7406d80da00140e287871a5901b606285e5000a07141028005038a168c5da807f1422367a02bc03900ae00140e28b371a3d015e01c80571c0a34844aa8005038a1e1c514826d00da2a1c084ce0d0bca3822036c22714261e1c545820317ce17141ba40578072015c0938005038a1e1c08480171a4a383c051856d00d9042600281c51a4a28a413689571515015e02b80c5800a026e3f581c480af026c5438057000a07143c3820518720a144208d2c80af179402b409b813600140e28787040a30e43f08a11050a06dc0de88411806368c06e8573053a103204dc5e50bce00140e28787040a30e43f08285037a210402b915310961714240856d0212300202bc0571c2500e601c809b1bf1030610a894b0645026e1998039013603042c488870189026e199803901da026c091c767161e304a04dc1230252026c70741298f0e387a04dcc13195206f41fb809b0961048e5678db681db00146e540c58f0e304c05183b880fb0c6c769403980fa00e406280ec81ff0ce42d1807308661aec06388f109a2124a076c0ff0f0e0ce4076876702463d4c7a8877b18ad048e19c80ed0ece03fc6ff8787056e38042b381078bce0452076c0ff0f0e328c6ff81d91c01037e00e80ab01da059a062c0df018a04062d1807e818b1e1c8a980c51095037e8a9884b0672040406f80c5818a0a6206fcafd0ada0c9c2408a870b8a) (ReplayFast.packedGroup 6 0x4434826869116e6141a02bc8ef0efa4602024cddb00423c8a01cc0490b8a2a1c5ee84cd180e00e41938057163230640ec8c0a80af1714604802118150126266800d00920a1402b807d00fe020c01b8dc081071204235848b0ada27ac6ef80211bdd01fe0068dd9004237a203ec4cd0111015e142826b04ce133402b807c80931204236846b0a42133401c8669064e0034024807d163200f428589cf0946058c35285a306ad01f6240846d08d61484267856d001a0ccc03e84a30a921544352835b02be025203ec4cd0b8a15b439186570219012608084cd0b8a01240f586ef090211b42358521150e00e42b6800d00fa128c236846b0a4219a410b80eb0cee199430a826301c6248c48589250c3e19ac6e183b91ba901f65438549011d0126240846d08d6148401c86690ada0c9c0068b19013900e6240800d009200e403f884b08d62a1c266852100fa0a642518837011d01fe03f814914ae00e457e856d09020c9c425846b099a0f6426883df007a028c1ad403980723794024c039090245cc0248083070a0d8401e8dac8107012459f80df0092020c02480c901da0fb400680e51bb103b659f848122e627bc02540e5a32a10643c4877715ee0daa06fcddb0107133401e4049950e12048b98afd064e212c2358b2309a6020c02480a39042235a041c56d15fa2a8c240835b16462c9c193884b0eb645cc26988d6807315b48b0800d00720084796403981061204235846d0916028c3bf836f070a110c1f6803907b201fa01cc0a30f1e120423684c5001a00e41e88f368147171401080df0146315206fc021000a3aa2051d0290e5a028a041c0830ada1204006846b08da148404ec9cb09461204235856d096e186c13e8aa681071714006808300720014240846b091631547a2895b1d51000e00180c680c7101404e8461115d015e5b3803c80ab137c3c84013802601543c981c480ab178c3f58dd480770064085400b80161d9a015c13103a204aa005c33901da002c007c0051bb9002e00583391b6d002e0158337067203b477f833901da00ac1998dd7067203b401583351dee0ce4076800b0056346c20c81c5001e09b4770834d040a1b82007c00b067203b401581c50012003c133826913c2200c17c805500c60a3c05480f100760cdc19c80ed06660cd402b40639e16101c784405586723b8201dc1e5127500ae01083391bd9002e02a80090016003c07280cd00760c94015811f13ba095c17b402b80760c94004805500160394066814f1ffe104c19c80ed06660cd4007806f005609a45a680b303ca027c1f6806301be03fe0108dec81bf3bb477b838b1e09018e19c8333066a0cdc03180210c1a3c9449e8f3880c73bb452e8efe8077002402a800b01ca03340a7800f00c609a43d180a9027a0b8c01d40638012015400580e5019a003c15f811f042a00ea02ac109064a0c7410a80ff067203b4192823b00c603943d1800b001e027c841850d023e037c08980550562061a084c0ff067203b40078109047602a415f813d109e00ea084c009001e0944078893a81ff0c0429240ed8ac208040a340e38c6e12dc125800d093d030e2b580c3075a095433840dd84f609fc06e8a9b021209aa070c97d0022007c0e6809704f624ec20780bb92fa0f2c0d8409792fa02ec1338557016a0a4c0b5405980b2025c094803d01bb073c0704097812e032409683771a52016407680ff1a36001400680211aca35bc6b880dd0e1a2c34071811481bb0fb41f880dd1ac5038e2b480e2812f016407680ff1a3600840998097176a358a04bc097024604b4694805901da03fc68d80050042323458686068267016407680ff1a3600846b3409780b203b407f8d1b0042359c0768059012e03fc68d8021000a032409683770672057c071c0e31ac5048e02c80ed01fe346c01080c91ae103fe35c803c81db03fc0768d1a821b12048a9884b0762185413882f281ff0164006803d12fa04b40e782450ad60eb40ab84470d4a117c1df8a37146a2b8c13d83da81db03240028021038a04b41bb83b917e501660948059007a04b400c8571152209ec07680e115361b245d740ed807a016400c857115220fac238826d025a34a406485370631016606481231a3600f4096813300b2099c13586e5081e03b40868377055e2fb2076c1231a36016401e840f026604b42a680c9093635e45fa8865097603fa02cc1330246346c0968d29050a0a5c02c8d79086235f202cc1231a3604b4064829706ee003438887d90eee1e9c3dd803d05260a140998d2912fa0abc07681cd003e004409a8da31ad636848c0848d11ea18d4350838508261adc4738059192a03cc4b38030826b048c68d812d01920a5c1bb87110eee04cc1c591811a5504ce0068d208247008400681231ac904b606481270253346c0108d1c824f00f44e9856f04fe153413490ff0f3e186a091c005038a00846b18b691ad504668c5827f019f200c4e98297019d043654d810986120bfc5d788ce82070b141608bae81ff35f40648d7f1af20e4c57440ed98022fdc0da8bfc81c325f458c8297116e233c1f7826b06122f1454d40c98c22345a04cc4db01321a52026c20d0099031e0028787038902ee0e68a0681370afc13d8264810312e4040409991ca11b4237893306a50246045803c8113169c01e407d8c4a00f2036c06701a1)))) (q (q (ReplayFast.packedGroup 6 0x1c542f68042805b007c149828d04f602a4117867101ba1b5c35e8059201209fc061800d03aa0e6c08b86b104c6052419c804d209a16842b8818b0de61a6c0918ab9087a132483085cd108e0bc405188150956028c0168033005e206c0578834809b116c2b883eb006201ea00fc0dd0b4e09ac13386e5158e00f40038001003e462c13b8bc5016e0c5c8348181046a0e6c0d7818502fa2cd44a7845b009a152c2a184e9056902de2d3803d175e1cd405440498042012478b40ad86260c5414a816680f701342a18c5b056901362b8801907d611f40bf840d115d00fe25c803e804b00940108209018a0fe438680b7009a0d1c4b5876f0df63ef43d98fed00f61fec4c588e704820b6417782bd0eae1d3c547822b089e02b449e887c809b08241fc85f108e6046c47387bf0f821bf4374807b13160b3c02640b7804a08241fc80c50e1a1c4c86f88050e161bfc37484730d4e01ec3fd804d826e0bbc3ac4025809a36bc26f84dd098a03141fc80b701de0014012875d025a3a7a012c5e906f2144401240ef9bb60cf46f240b7809a36bc26f84dd018a17a41fc806f01ba10743f6875d025a064405b86b91d3d013606283f9009a11b423883470ee223bc72c80dd1c7e03c45138e5a809b11b406285e906760f0423880ef08de122c06e804d000a3752026c3f9068e1dbc3c591950f661bec42d8dc311620132077c0c507f211c41a387710c222de45138f36818b010c6f880c501c7071c03640c5818a11fc23d804301c60e2c72a816303223cc4237806b0b460caa071c163008600340718199000a13640c88b6901dd038e02180e31e622de472a40e38086038c07ecddb16f238fa071c3f9018a11c41a387710086037442d848b08de038c0a6815f02ea36d2071ce5909ba3cd2062c3f9018a0d0c3b68777224e11aa062c04307f20e341c580c50d3e038c7a08c5101fa16d40ff820d10323a92071c0c50d3e0e2c1c2804307f2038c2da820d132e058c1fc869f01c616bc2e9846b08da064451181910a420034576859681c711b426283390f7e1ecc3c68a2d0322159c07185910d0e21ea071c0e308d903161c58043018a1efc3d9878d01fa11b42628a2d032227d4071c0e31f7103f63df878d030d031602180c50f1a03f40c3ce5708da131426e8a2d1e6503f61c5838507f20034236846b098a148451680fd0321038e0718e591b6a179c0bac4db1cb5038e8b984dd030d0316395838b071a0e1402183f900de03147a08c5101c63a941068175144216cc0db826d08d6174c2cf833104cd03161c5838d070a01bc23680c5032503f62b38a2301f9064e6108e5501c6071c025415f89be057a0c8cf3109ba3952021c3f904120644021898500f60e1c1c586fb0dfa1d243df87fb1316239c2d982d109ea090c10987c70fe61aa43398fb8808706441fc819311ce1efc3e087710dd20d0c4c58389059e010a0c9c5fd05b208241fc81971fda064c0ca84b4832f0b641fc86fb0ede065a0c9c2d907f2064c0cbc343032b0e24021c4f70085064e16c84f707f21dbc7de81931315064610483f9068e25ac3b786fb1f7a1ecc7f6807b0ff6262c47382d909f60bbc0c881938ce61fb425287cf0a6a04da0c8c2d90eaa1c220c7c315063a0b243d1418d8f4e1e744ac85851d92192c763416182c237920c4c19f1be100960128ea8830f3cdc2f38f348307151c1a082b483030b0c83340dd96320a5c45b80dd013905fe0068898806f00dc6e041798a86231a0b3c2831519026604c8dda82c70f2403640f584a603d427241618bca37820afc4dd1e6d056e5d7803082ab04440364153919a158c10f81ff03f1054611682330151053e6ed8aa31bc9046601190a2818b137403640b7801a3c8c674849d189501c615788890eba30fc02c800b19b101b60a78153018a0544038806d00420a22038c16f0c22046413f856f154e02dc038889082a3053c30880c5004200e40a881191bad05460628021007201b46eb40c582aa05440a9814f007237546e18de70c2220dc0068de91bea081c5b48c0b1bde159c08388911be6124452180c4816f18444018267016e2a320aac06d02a3053c002856f02a237520a9cdeb02a600846ed415382a601b601e8237013a130c35e85a7029e0ce40b280670072189414982cb1566095c12e801b00da03342138291024201020a9c0eb0ade053c0a8d1610231053e025814f000a36b435e862505b5053e025856f029e4584093414f809600146d6414b9d16008474d4049801a376c024802115ea3a7a0a4c54702a9051609a8dac827b00346ec4139801a376c07780211e2e2da47984135804236ba099c4190efe1e3c8b287cc8263122c2628fe6825b1e9c802820d07f220140bc85fb0e1504ae16a815a8253207c24b8a9e8247150c2a883e8823f00e46f0807d9a3601f42f58de4822b050472040c3839e030a01bc365006d044e0008502821b02744b14063802e018a085c3150ab1023e18a808e8213005c1a24101802e0dfa078c00515d503b6561809c81d700146ed40e580b23492071c1e30ad6166c2ee85128193032476d40df8a6214b42ad40c980723782051c8ed107a21b2015c00700461bac01581590a7e051204ec0230079023e18983030491022601c8de10ae20ccc01d807e81070d9c6d6407fa09a379203ec0391bc2346c1e68de30672) (q (ReplayFast.packedGroup 6 0x5c6ef802501f20cfc64f83ed082601941f34017800607140028001007a376c5bc80171c8100f60198001000607140028d1b111200ee00181c5000a0004006803b1bb6010401e8efd0bc6179c6f0803f1bc9010600181c5000a000401d8ddb0b46005c19c87c50132058201ec00100060714002803b1bb6168c61d8003038a0014000803b1bb6005c6f0891f0bc62514779802519c500ee0008003038a00141e4806d1bc217942f18de50066378c0008003000a346c20c85a1079201b4220879102621a42019c003038a00140154017800607140028001067200e42b88de1002e179403f4017800607140028001002e376c68d800d1112376200bc003038a000401c8571000a02046f2803b1bc1000e0018033002e00146e14003800600cc6d7401b8f0e02841dc8be28007005c0018acf00821e1c019801a8007115c02080170f0e00cc001803d19ca3c7479084551e2d00f60208017007a1e1c0198003004a33a4050917e808300e400b8033000601b403986bb00d210cc5bc8abb038e131c1f6841108ba282c10f823904622c4c56b820f0cee0a1433281a308e21cdc3b883471c9d00f61e180338042005e00080171ba900b602a804a802f00cc0168001001a005a016c001005a00e46f0803d1bb6053c35d85e50d420fb433c403d80660f24025802d0006000401c8de10c2237943508c9f13da1f043968934806f00040068cb51c8200947214033805a0004044402d800600b40008dd6805b00040158025193d00ae000813c800700040158003000a0222001c001005a00340018017806e3a32001c01700da00040168003005e108c48f87ea805f00046ea402d80420f0c0008037000600840158001002e01b4005806f06721e1c20e86290772314c592805d0ad2041a015c01700da000c005802b005a0084019802f078500ce010800102963c7c78e88bb188d00be010806d005e2e1420e402f855e302a016c01700da00ac00180011bb6378409e802d1dce3b6c2f180708057000c00b806d07821314015800b00020ce400290a301d600bc209827507a604943c587df0126247c7dc402f8002001400b806d01d6000c1e084c5005e247c000874b1bad00be19c90a3002a000c00b806d078200ac03080010b42057430887df05d219b405c85d08057005c0368003053a048c204401780c207cc029807309ba134421985a3000600040c78a8d002e09ec08e82390ba2194c328826a802f063c000813b015a0a6a001c00300e6131c0888061016223c446983730d6e11c435d83ed09ba13141e48135000237840a78017068e390200bc5e50ede4114350867c8007002c0308003002a01b400b85710f522a4400f8a6504f600ac07b806301d204240a18b99021605aa015c003002e00542b88a9104f629945218129052a047200bc017000601b419c90a3002a002c0008a6502d600ac054811d0462039c4ee8113027e10242288287128100ae18f827b0e8d005e00180050002020a001c02b001600040018017148636b200bc01f0016005c07b401f892211e42354017802e018421380e90202101404f80c10462096c0698a0b0cc2173c09086f08007000c0108039003d00ae003815500aa0004015813d1baa00b60008ddb0d8200da015c02102aa002c00fcdc3003737c46fa85ef1815001e0a28001801a037400f8293051a00b45bc806d00361f9c0b780070002008c0d480a9054200bc131802b02d600c4087855f0246250420484d5213e257c07a402f81ba00b400d801f0fce00040d5828d000e008c150829302de02a40d48b7900da09a454880ed0d46157c12d8b8b1281006e0168b7900da184400f828d01ba003419c803d013a1af411b806702ca06dc01781830a8e0c2c13482b504da131400d80d10b9e03640228463152a3f2401980a5001a157428f87710f1a3aac6708eb88067010401980cb0a3e0abc61a4041810a147c6e2403387e214f405e874a803700b406e801f051a00f404e86bd046e0ce40b2802f0a8e0ad409084c50526060c13480b304da06dc0338b790c22104c21380bf0082006c28d8533006601b402181770a3e1cac7e980ca808701b46e2804300b63fe2021cec50196333474f838b031900ce0168b7900da00f411b80dd003e0a3404e86bd067205940178547056a060c1348413098a09b40db8611001a00ca00dc0dd003e0a34016803d013a1af411b833902ca00bc0c1826916f201b4257801a8067029428f8ff91d71006e06e801f051a00b401e809d0d7a08dc19c8165005e151c15a84cb084e02ac3528293030609a4059806702422de405f8041012a0434082801a805f019c06b80cd084e011412e8087152900b60168091009500b600f828d052603740168269054600bc02c808b0d7a01b4081845a805f029c017808d024d00be00f8293051a00b413480dd05460f04336802f15b6116c59a856b005a007c146829304d20a8c06e800d012e0aec0b683c1098a19b40178adb08b62cd46d9800d006622d402d88828067013c733402f805a09a400f8293063e08bc80482c901da16842c7402d803e0a4c0a4828d01ba003413d827f0dae075405481570d7a030c117900900b219c4003802d02e22cd42d1857110a6048c55c84d10ca6193c2e5841307aa257c5258db3005e0214730805f184500be0068db3116a22ac4a388831b5e) (ReplayFast.packedGroup 5 0xde000803114ee09a40b48db680670874001400980120462018c1cb0d7900be0008df8801f00b4000800e805b006c000821a80570004609402987c2072c0e480270032242409580d50545009601380df011e0562009c001028e073c2b580190af21a8c087897d01ba13b400980c3043100860008db680131584004801505262b1a00ac97d047a09ec0ad4013802a15ac0e7857912fa004c018401d921e051a005c0010036304c000800b1bb900460008ddc801700040058147016a004407d801d039a16a449d8151017606b200fc0011c09006e00080fe802f00040a381cf106617542df875080270a4c0008147119a003611a80b6800f00040a3918b04fe281406740039bda000600180170026031c012802115f600ac006801b1f721c4c44487b3205200a400f88631602220c13681b903760e1c1338285034608a400080e3000e3cdc799826f0d421d8c2d84001804a005c00f801b067600ac444816d000204e4003cb79000d007e0148021003e00e40718f1a8053005c009801b0e261cb40068173235e05ea00fc01b0042004c00180c7002e05b40148b79003e2ed409d823f1bdd007e0148021003d00a6015802500362224014401b8042000c00980c7003600e40c4401b8036000c0098021018e1264036801f96f2393a00dc02b0042009434b802d1b5d00360038017041a00340ff802b0042004c0128003018e2de4036802d1112006c20e80a1003e290c5d380ab01e62e62016cb79005300846f5401b8056008400980250006031c016400d805600840098025002e000c063816d000200345bc806d0052006c5248049005b222434b84988057000c02c4025801a37a4010c021002700040128ddb005e005c16980010026375a012c0010b4605046d64013800200340098ddb004a3762009cbb5002500960008003023d004e01580010026000c68d8025111203f2012c033002700940008013005a376c2d18114805b005c012800100263b6c10280031a36003477480370265004e009801702da000401c8de10bca37944da802c80270034000802500263b747748efd007237842f1803280270004012801702da000c01d8ee31dce3b6c06485e30f4e1e742418c3f00fa004c6ed403b802e081400080031a36003401287eb006e1dfc0998ddb0076136c15289450a3a122c1b8841315b20a742828179082100ee0008de5123e179c01c8ef2806f005c39686e90fa900ce3f58016804b00040068dd90002000c68d833b004a1a5c6ed8b7900660e2c26c84db1bca17942f38de1006e044472540338002377a012c00100ee377a00bc00300020714002803b006600f46ed85a30f7a))) (q (ReplayFast.packedGroup 4 0x22006c00101ba42fc1e3400b8002051c199800b00320594010400b8002051c2b8800b07c207240e58293002a02a4012805106f60084000814700322b7c2b8802900d604bc02385210a46156a005c001003a000400f814701ba13b400980098072000401583931c36015c70e4007805a003c01780090002007c07080dd000e00ac1c6855d0efa460470e40078002001c06e8aee800f001c0104009805a003c017800900160004070800d070a005c6098399007100360708027001a0004013833500422674654400d8006000410e800d04120fe410f85d306861dbc37d878b00f201d43688413069a036a006c003041212d2005c02d001e00bc00480010046073c0db80e101ca00d401b800b00620cd45ce821f007236dc0158399133a00cc654400b8002038401181b7039e00d40e5800b173a36dc04d800c8017007c0058039071616ac1aa4037804e007c0058711006200e43d7838b0b1500d6000918b01ba0f1c081826a8063000c00f87130e2200e401586e9006a07e2011c97d035e1b94006400b80021fb448a90c4801300b40078031006e0024000802301ba462c372826b078e054408181ac8013003c01680370062002453b83fc8013003c016802f0012000400f800b0f4e3f6c4658ca8806f00dc149827b175e1af201cc0011c31) (q (ReplayFast.packedGroup 1 0x40028ddd0002051c2768001028e0384000800b028e15c4001801f005209aa001c0010016000c0068db680070004001800b028e1c4c374815301ba) (ReplayFast.packedGroup 0 0x3600440018001028d000e0b68007005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38408 : (runProg 6 (evenMask 217) (s38408,get4 s38408 0) p38408).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 12] [15] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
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
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  intro h9 h11 h50 h51 h53 h54 h74 h75 h85 h89 h115 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u11 (R u9 (R u1 Z408 1) 9) 11)
  have u13 := (R u11 (R u9 (R u1 Z417 1) 9) 11)
  have u25 := (R u11 (R u9 (R u1 Z420 1) 9) 11)
  have u41 := (R u11 (R u9 (R u1 Z421 1) 9) 11)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s38408 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u54 Z1099 54),Z5750,(R u54 Z1099 54),(R u54 Z1099 54)⟩,⟨Z1957,Z6746,Z1957,Z1957⟩,⟨(R Z2970 u50 50),(R (R Z7256 u10 10) u74 74),(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨Z281,Z4904,Z281,Z281⟩,⟨Z1351,(R (R Z5964 u10 10) u74 74),Z1351,Z1351⟩,⟨Z2170,Z6881,Z2170,Z2170⟩,⟨(R Z3130 u53 53),(R Z7478 u13 13),(R Z3130 u53 53),(R Z3130 u53 53)⟩⟩,⟨⟨(R u11 (R u9 Z515 9) 11),Z5308,(R u11 (R u9 Z515 9) 11),(R u11 (R u9 Z515 9) 11)⟩,⟨(R u96 Z1603 96),(R (R Z6194 u10 10) u74 74),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2377 112),(R Z7002 u41 41),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3384,Z7606,Z3384,Z3384⟩⟩,⟨⟨Z922,Z5484,Z922,Z922⟩,⟨(R Z1815 u115 115),(R Z6462 u85 85),(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨(R (R Z2650 u50 50) u51 51),Z7137,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3656,(R Z7797 u41 41),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4743,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1149,Z5784,Z1149,Z1149⟩,⟨Z2007,(R (R Z6781 u13 13) u85 85),Z2007,Z2007⟩,⟨Z2999,(R (R Z7280 u10 10) u74 74),Z2999,Z2999⟩⟩,⟨⟨Z297,Z4944,Z297,Z297⟩,⟨(R u32 Z1426 32),Z6030,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R Z2239 u75 75),(R (R (R Z6905 u10 10) u74 74) u85 85),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R u54 Z3163 54),(R (R Z7505 u41 41) u85 85),(R u54 Z3163 54),(R u54 Z3163 54)⟩⟩,⟨⟨Z648,Z5360,Z648,Z648⟩,⟨(R u96 Z1650 96),(R Z6296 u13 13),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2428 112),(R (R Z7044 u10 10) u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3464,(R Z7651 u85 85),Z3464,Z3464⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5550,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1845,Z6558,Z1845,Z1845⟩,⟨(R u119 (R u113 Z2718 113) 119),Z7161,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,⟨Z3762,Z7840,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z176,Z4776,Z176,Z176⟩,⟨(R u32 Z1209 32),Z5827,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2038 48),Z6808,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z3047 u115 115) u121 121),(R Z7413 u13 13),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z336,Z5065,Z336,Z336⟩,⟨(R u89 Z1499 89),(R Z6076 u41 41),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨(R u112 Z2285 112),(R Z6943 u13 13),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3236 u55 55),Z7538,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z707,Z5388,Z707,Z707⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z6343 u13 13),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2473 112),(R Z7083 u85 85),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3517,(R Z7675 u85 85),Z3517,Z3517⟩⟩,⟨⟨Z999,Z5668,Z999,Z999⟩,⟨Z1867,Z6628,Z1867,Z1867⟩,⟨(R u119 Z2827 119),(R (R Z7202 u10 10) u74 74),(R u119 Z2827 119),(R u119 Z2827 119)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4816,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1247 96),Z5862,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2074 112),Z6846,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3099,(R Z7447 u13 13),Z3099,Z3099⟩⟩,⟨⟨Z378,Z5193,Z378,Z378⟩,⟨(R u96 Z1549 96),Z6132,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2341,Z6965,Z2341,Z2341⟩,⟨Z3318,(R (R Z7571 u41 41) u85 85),Z3318,Z3318⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5429,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1762,Z6400,Z1762,Z1762⟩,⟨(R u113 Z2509 113),Z7106,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3616,(R Z7752 u41 41),Z3616,Z3616⟩⟩,⟨⟨Z1030,Z5702,Z1030,Z1030⟩,⟨Z1912,Z6718,Z1912,Z1912⟩,⟨(R Z2892 u118 118),(R (R Z7224 u10 10) u74 74),(R Z2892 u118 118),(R Z2892 u118 118)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4620,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u54 Z1105 54),Z5755,(R u54 Z1105 54),(R u54 Z1105 54)⟩,⟨(R Z1971 u118 118),(R (R Z6751 u10 10) u74 74),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2987,(R (R Z7262 u10 10) u74 74),Z2987,Z2987⟩⟩,⟨⟨Z285,Z4915,Z285,Z285⟩,⟨Z1378,Z5980,Z1378,Z1378⟩,⟨(R Z2188 u74 74),(R Z6886 u13 13),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3140,(R Z7489 u85 85),Z3140,Z3140⟩⟩,⟨⟨(R u11 Z522 11),Z5313,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨(R u96 Z1607 96),(R (R Z6202 u10 10) u74 74),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2387 112),Z7010,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3394,(R Z7616 u41 41),Z3394,Z3394⟩⟩,⟨⟨Z926,Z5499,Z926,Z926⟩,⟨Z1820,(R (R Z6467 u41 41) u85 85),Z1820,Z1820⟩,⟨Z2667,Z7143,Z2667,Z2667⟩,⟨Z3663,Z7805,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4754,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1165,Z5788,Z1165,Z1165⟩,⟨Z2014,(R Z6787 u13 13),Z2014,Z2014⟩,⟨Z3009,(R (R Z7291 u10 10) u74 74),Z3009,Z3009⟩⟩,⟨⟨Z308,Z4969,Z308,Z308⟩,⟨(R u96 Z1440 96),Z6046,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2248 48),(R (R (R Z6910 u10 10) u41 41) u74 74),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3181,(R Z7511 u85 85),Z3181,Z3181⟩⟩,⟨⟨Z664,Z5368,Z664,Z664⟩,⟨(R u96 Z1654 96),(R Z6310 u13 13),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2432 112),(R (R Z7050 u10 10) u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3493,(R Z7657 u85 85),Z3493,Z3493⟩⟩,⟨⟨Z970,Z5581,Z970,Z970⟩,⟨Z1850,Z6572,Z1850,Z1850⟩,⟨(R u54 Z2749 54),Z7172,(R u54 Z2749 54),(R u54 Z2749 54)⟩,Z3767⟩⟩,⟨⟨⟨Z181,Z4791,Z181,Z181⟩,⟨(R u32 Z1218 32),Z5836,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2045 48),(R Z6820 u85 85),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3052,(R Z7420 u13 13),Z3052,Z3052⟩⟩,⟨⟨Z345,Z5101,Z345,Z345⟩,⟨(R Z1516 u85 85),Z6100,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2327,Z6949,Z2327,Z2327⟩,⟨(R u119 Z3255 119),Z7544,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R u11 Z741 11),Z5405,(R u11 Z741 11),(R u11 Z741 11)⟩,⟨Z1749,(R Z6356 u85 85),Z1749,Z1749⟩,⟨(R u112 Z2477 112),(R Z7088 u41 41),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3524,(R Z7686 u85 85),Z3524,Z3524⟩⟩,⟨⟨Z1016,Z5679,Z1016,Z1016⟩,⟨Z1871,(R Z6643 u41 41),Z1871,Z1871⟩,⟨(R u119 (R Z2834 u115 115) 119),(R (R Z7207 u10 10) u74 74),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4846,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5866,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R Z2130 u121 121),Z6854,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3105,(R Z7453 u13 13),Z3105,Z3105⟩⟩,⟨⟨Z383,Z5216,Z383,Z383⟩,⟨(R u96 Z1559 96),Z6160,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2345,(R Z6974 u85 85),Z2345,Z2345⟩,⟨Z3328,Z7588,Z3328,Z3328⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5459,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1786 u33 33) u51 51),Z6414,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u113 Z2551 113),(R (R Z7111 u41 41) u85 85),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3620,Z7766,Z3620,Z3620⟩⟩,⟨⟨Z1037,Z5707,Z1037,Z1037⟩,⟨Z1922,(R Z6724 u41 41),Z1922,Z1922⟩,⟨Z2946,(R (R (R Z7229 u10 10) u74 74) u85 85),Z2946,Z2946⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4732,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1138,Z5760,Z1138,Z1138⟩,⟨(R Z1976 u118 118),(R (R Z6756 u10 10) u74 74),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2991,(R (R Z7266 u10 10) u74 74),Z2991,Z2991⟩⟩,⟨⟨Z289,Z4926,Z289,Z289⟩,⟨Z1395,Z5996,Z1395,Z1395⟩,⟨Z2218,Z6893,Z2218,Z2218⟩,⟨Z3147,(R Z7494 u41 41),Z3147,Z3147⟩⟩,⟨⟨(R Z591 u10 10),Z5334,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1642 32),(R (R Z6210 u10 10) u74 74),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2402 48),(R Z7020 u41 41),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3433,Z7631,Z3433,Z3433⟩⟩,⟨⟨(R Z931 u81 81),Z5504,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1827,(R Z6488 u85 85),Z1827,Z1827⟩,⟨Z2671,Z7149,Z2671,Z2671⟩,⟨Z3680,Z7816,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z160,Z4762,Z160,Z160⟩,⟨(R u119 Z1184 119),Z5809,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z2018,Z6796,Z2018,Z2018⟩,⟨(R Z3021 u51 51),(R Z7401 u13 13),(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5023,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1450 96),(R Z6056 u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2261 48),(R (R Z6916 u10 10) u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3206 u118 118),Z7525,(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R Z669 u73 73),Z5372,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u96 Z1658 96),(R Z6320 u13 13),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2436 112),(R (R Z7070 u13 13) u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3500,(R Z7661 u85 85),Z3500,Z3500⟩⟩,⟨⟨(R (R Z985 u81 81) u115 115),Z5586,(R (R Z985 u81 81) u115 115),(R (R Z985 u81 81) u115 115)⟩,⟨Z1856,Z6580,Z1856,Z1856⟩,⟨(R u54 (R (R Z2756 u50 50) u53 53) 54),(R (R (R Z7192 u10 10) u13 13) u74 74),(R u54 (R (R Z2756 u50 50) u53 53) 54),(R u54 (R (R Z2756 u50 50) u53 53) 54)⟩,Z3774⟩⟩,⟨⟨⟨Z186,Z4801,Z186,Z186⟩,⟨(R u96 Z1232 96),Z5849,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2058 112),(R Z6826 u85 85),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3075,(R (R Z7425 u13 13) u85 85),Z3075,Z3075⟩⟩,⟨⟨Z349,Z5154,Z349,Z349⟩,⟨(R u32 Z1523 32),(R Z6112 u13 13),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2332,Z6953,Z2332,Z2332⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7550 u41 41),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z765,Z5411,Z765,Z765⟩,⟨Z1753,Z6368,Z1753,Z1753⟩,⟨(R u112 Z2481 112),Z7094,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3564,Z7739,Z3564,Z3564⟩⟩,⟨⟨Z1021,Z5684,Z1021,Z1021⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6664,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u119 (R Z2839 u115 115) 119),(R (R Z7213 u10 10) u74 74),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩,Z3832⟩⟩,⟨⟨⟨Z261,Z4868,Z261,Z261⟩,⟨(R Z1329 u25 25),Z5870,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2136,Z6860,Z2136,Z2136⟩,⟨Z3111,(R Z7459 u13 13),Z3111,Z3111⟩⟩,⟨⟨Z391,Z5255,Z391,Z391⟩,⟨(R u32 Z1576 32),(R (R (R Z6174 u10 10) u13 13) u74 74),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2351 48),(R Z6980 u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3337,Z7594,Z3337,Z3337⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5471,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6426,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2558 113),(R Z7117 u85 85),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3639,Z7770,Z3639,Z3639⟩⟩,⟨⟨Z1041,Z5723,Z1041,Z1041⟩,⟨(R u54 Z1930 54),Z6734,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨Z2952,(R (R (R Z7235 u10 10) u74 74) u85 85),Z2952,Z2952⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4736,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1145 u85 85) u118 118),Z5780,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z1990,(R (R Z6762 u10 10) u74 74),Z1990,Z1990⟩,⟨(R Z2995 u121 121),(R (R (R Z7272 u10 10) u41 41) u74 74),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z293,Z4932,Z293,Z293⟩,⟨Z1404,Z6008,Z1404,Z1404⟩,⟨Z2229,Z6900,Z2229,Z2229⟩,⟨(R Z3154 u121 121),Z7500,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z5353,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1646 96),(R (R Z6226 u10 10) u74 74),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2406 48),(R (R Z7039 u10 10) u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3452,(R (R Z7645 u41 41) u85 85),Z3452,Z3452⟩⟩,⟨⟨Z936,Z5508,Z936,Z936⟩,⟨Z1834,(R Z6542 u41 41),Z1834,Z1834⟩,⟨(R Z2676 u115 115),(R Z7155 u41 41),(R Z2676 u115 115),(R Z2676 u115 115)⟩,⟨Z3756,(R Z7822 u41 41),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z172,Z4770,Z172,Z172⟩,⟨(R u119 Z1194 119),Z5814,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u119 Z2022 119),Z6800,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨Z3032,(R Z7408 u13 13),Z3032,Z3032⟩⟩,⟨⟨Z332,Z5056,Z332,Z332⟩,⟨(R u96 Z1457 96),Z6068,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2275 112),(R Z6936 u13 13),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3223,Z7531,Z3223,Z3223⟩⟩,⟨⟨(R Z695 u13 13),Z5377,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6324 u13 13) u41 41),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2462 48),(R Z7076 u13 13),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3506,(R (R Z7667 u41 41) u85 85),Z3506,Z3506⟩⟩,⟨⟨Z990,Z5624,Z990,Z990⟩,⟨Z1860,(R Z6604 u41 41),Z1860,Z1860⟩,⟨(R u119 Z2816 119),(R (R (R Z7196 u10 10) u13 13) u74 74),(R u119 Z2816 119),(R u119 Z2816 119)⟩,Z3800⟩⟩,⟨⟨⟨Z190,Z4809,Z190,Z190⟩,⟨(R u96 Z1241 96),Z5857,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2067 112),Z6840,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3086,(R (R Z7432 u13 13) u85 85),Z3086,Z3086⟩⟩,⟨⟨Z353,Z5183,Z353,Z353⟩,⟨(R u32 Z1535 32),Z6120,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2336,(R Z6959 u85 85),Z2336,Z2336⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7566,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z775 u75 75),Z5416,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1758,Z6380,Z1758,Z1758⟩,⟨(R u112 Z2485 112),(R Z7100 u41 41),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3595,Z7745,Z3595,Z3595⟩⟩,⟨⟨Z1025,Z5695,Z1025,Z1025⟩,⟨Z1905,Z6708,Z1905,Z1905⟩,⟨(R Z2865 u55 55),(R (R Z7218 u10 10) u74 74),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z3852⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4899,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u89 Z1337 89),Z5922,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2164,(R Z6866 u41 41),Z2164,Z2164⟩,⟨Z3118,(R (R Z7472 u13 13) u41 41),Z3118,Z3118⟩⟩,⟨⟨Z403,Z5279,Z403,Z403⟩,⟨(R u96 Z1599 96),(R (R Z6184 u10 10) u74 74),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2363 48),Z6995,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3359,Z7599,Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5477,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1809,Z6448,Z1809,Z1809⟩,⟨Z2646,Z7131,Z2646,Z2646⟩,⟨Z3645,(R Z7780 u41 41),Z3645,Z3645⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5744,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u54 Z1943 54),Z6740,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2962,(R (R (R Z7250 u10 10) u41 41) u74 74),Z2962,Z2962⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3886,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1101,Z5751,Z1101,Z1101⟩,⟨Z1959,Z6747,Z1959,Z1959⟩,⟨(R Z2971 u50 50),(R (R Z7257 u10 10) u74 74),(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨Z282,Z4905,Z282,Z282⟩,⟨(R Z1359 u74 74),Z5974,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2176,Z6882,Z2176,Z2176⟩,⟨Z3133,(R Z7486 u13 13),Z3133,Z3133⟩⟩,⟨⟨(R u11 (R u9 Z516 9) 11),Z5309,(R u11 (R u9 Z516 9) 11),(R u11 (R u9 Z516 9) 11)⟩,⟨(R u96 Z1604 96),(R (R Z6196 u10 10) u74 74),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2378 112),Z7006,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3385,Z7611,Z3385,Z3385⟩⟩,⟨⟨Z923,Z5486,Z923,Z923⟩,⟨(R Z1817 u115 115),(R Z6464 u85 85),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7138 u41 41),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3658,(R Z7800 u41 41),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4745,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1151,Z5785,Z1151,Z1151⟩,⟨(R u119 Z2009 119),(R Z6783 u13 13),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z3000,(R (R Z7281 u10 10) u74 74),Z3000,Z3000⟩⟩,⟨⟨Z298,Z4957,Z298,Z298⟩,⟨(R u32 Z1430 32),(R (R Z6034 u10 10) u74 74),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2240 u75 75),(R (R Z6907 u10 10) u74 74),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R u54 Z3166 54),(R Z7506 u85 85),(R u54 Z3166 54),(R u54 Z3166 54)⟩⟩,⟨⟨Z652,Z5361,Z652,Z652⟩,⟨(R u96 Z1651 96),(R Z6298 u13 13),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2429 112),(R (R Z7045 u10 10) u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3488,(R Z7652 u85 85),Z3488,Z3488⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5557,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1846,Z6560,Z1846,Z1846⟩,⟨(R u119 (R u113 Z2719 113) 119),Z7162,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,⟨Z3763,Z7841,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z177,Z4778,Z177,Z177⟩,⟨(R u32 Z1210 32),Z5832,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2039 48),(R Z6811 u41 41),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3048 u121 121),(R Z7414 u13 13),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z342,Z5067,Z342,Z342⟩,⟨(R u89 Z1504 89),Z6080,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨(R u112 Z2286 112),(R Z6944 u13 13),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u119 Z3248 119),(R Z7539 u41 41),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R Z720 u74 74),Z5389,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6348 u13 13),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2474 112),Z7085,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3519,(R Z7676 u85 85),Z3519,Z3519⟩⟩,⟨⟨Z1005,Z5669,Z1005,Z1005⟩,⟨Z1868,(R Z6630 u41 41),Z1868,Z1868⟩,⟨(R u119 Z2828 119),(R (R (R Z7203 u10 10) u74 74) u85 85),(R u119 Z2828 119),(R u119 Z2828 119)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4817,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u89 Z1281 89),Z5863,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u112 Z2076 112),Z6847,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3101,(R Z7450 u13 13),Z3101,Z3101⟩⟩,⟨⟨Z379,Z5196,Z379,Z379⟩,⟨(R u96 Z1556 96),Z6134,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2342,Z6969,Z2342,Z2342⟩,⟨Z3320,(R Z7572 u85 85),Z3320,Z3320⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5448,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1763,(R Z6402 u85 85),Z1763,Z1763⟩,⟨(R u113 Z2516 113),(R Z7108 u85 85),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3617,(R Z7753 u41 41),Z3617,Z3617⟩⟩,⟨⟨Z1031,Z5703,Z1031,Z1031⟩,⟨Z1918,(R Z6719 u85 85),Z1918,Z1918⟩,⟨(R u49 Z2895 49),(R (R Z7225 u10 10) u74 74),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4716,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u54 Z1113 54),Z5757,(R u54 Z1113 54),(R u54 Z1113 54)⟩,⟨(R Z1973 u118 118),(R (R (R Z6752 u10 10) u74 74) u85 85),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2988,(R (R Z7263 u10 10) u74 74),Z2988,Z2988⟩⟩,⟨⟨Z286,Z4921,Z286,Z286⟩,⟨(R u11 Z1380 11),(R Z5982 u85 85),(R u11 Z1380 11),(R u11 Z1380 11)⟩,⟨Z2189,Z6887,Z2189,Z2189⟩,⟨Z3141,Z7491,Z3141,Z3141⟩⟩,⟨⟨(R u11 (R u9 Z524 9) 11),Z5315,(R u11 (R u9 Z524 9) 11),(R u11 (R u9 Z524 9) 11)⟩,⟨(R u96 Z1608 96),(R (R Z6204 u10 10) u74 74),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2388 112),Z7013,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3395,(R Z7617 u41 41),Z3395,Z3395⟩⟩,⟨⟨Z927,Z5500,Z927,Z927⟩,⟨Z1821,(R (R Z6468 u41 41) u85 85),Z1821,Z1821⟩,⟨Z2668,Z7144,Z2668,Z2668⟩,⟨Z3665,Z7806,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z141,Z4756,Z141,Z141⟩,⟨(R Z1173 u55 55),Z5803,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u119 Z2015 119),(R Z6791 u13 13),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z3011,(R (R Z7292 u10 10) u74 74),Z3011,Z3011⟩⟩,⟨⟨Z309,Z4971,Z309,Z309⟩,⟨(R u96 Z1444 96),Z6048,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2253 48),(R (R Z6911 u10 10) u74 74),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3190,Z7522,Z3190,Z3190⟩⟩,⟨⟨(R Z665 u73 73),Z5369,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R u96 Z1655 96),(R Z6312 u13 13),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2433 112),(R (R Z7051 u10 10) u74 74),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3495,(R Z7658 u85 85),Z3495,Z3495⟩⟩,⟨⟨Z979,Z5582,Z979,Z979⟩,⟨Z1851,(R Z6573 u41 41),Z1851,Z1851⟩,⟨(R u54 Z2750 54),(R (R (R Z7188 u10 10) u13 13) u74 74),(R u54 Z2750 54),(R u54 Z2750 54)⟩,Z3769⟩⟩,⟨⟨⟨Z182,Z4793,Z182,Z182⟩,⟨(R u32 Z1219 32),Z5837,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2047 48),(R Z6821 u85 85),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3054,(R Z7421 u13 13),Z3054,Z3054⟩⟩,⟨⟨Z346,Z5106,Z346,Z346⟩,⟨Z1519,(R (R Z6102 u10 10) u74 74),Z1519,Z1519⟩,⟨Z2328,Z6950,Z2328,Z2328⟩,⟨(R u119 Z3257 119),Z7545,(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨(R u11 Z742 11),Z5408,(R u11 Z742 11),(R u11 Z742 11)⟩,⟨Z1750,Z6362,Z1750,Z1750⟩,⟨(R u112 Z2478 112),Z7089,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3525,(R Z7687 u85 85),Z3525,Z3525⟩⟩,⟨⟨Z1017,Z5681,Z1017,Z1017⟩,⟨Z1873,(R Z6644 u41 41),Z1873,Z1873⟩,⟨(R u119 (R Z2835 u115 115) 119),(R (R (R Z7208 u10 10) u41 41) u74 74),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4848,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5867,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6855,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3106,(R (R Z7454 u13 13) u41 41),Z3106,Z3106⟩⟩,⟨⟨Z385,Z5220,Z385,Z385⟩,⟨(R u96 Z1560 96),Z6164,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2348,(R (R Z6975 u41 41) u85 85),Z2348,Z2348⟩,⟨Z3331,Z7589,Z3331,Z3331⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5464,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6416,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u113 Z2552 113),(R Z7112 u85 85),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3632,Z7767,Z3632,Z3632⟩⟩,⟨⟨Z1038,Z5712,Z1038,Z1038⟩,⟨Z1923,Z6725,Z1923,Z1923⟩,⟨Z2947,(R (R (R Z7230 u10 10) u74 74) u85 85),Z2947,Z2947⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4733,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1142 u85 85),Z5775,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1977,(R (R (R Z6757 u10 10) u41 41) u74 74),Z1977,Z1977⟩,⟨Z2992,(R (R Z7269 u10 10) u74 74),Z2992,Z2992⟩⟩,⟨⟨Z290,Z4928,Z290,Z290⟩,⟨(R u89 Z1397 89),Z6000,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2223,(R Z6894 u41 41),Z2223,Z2223⟩,⟨Z3151,Z7495,Z3151,Z3151⟩⟩,⟨⟨Z611,Z5336,Z611,Z611⟩,⟨(R u96 Z1643 96),(R (R Z6212 u10 10) u74 74),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2403 48),(R Z7021 u41 41),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3434,Z7632,Z3434,Z3434⟩⟩,⟨⟨(R Z932 u81 81),Z5505,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1828,(R Z6492 u85 85),Z1828,Z1828⟩,⟨Z2672,Z7150,Z2672,Z2672⟩,⟨Z3708,Z7817,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z161,Z4767,Z161,Z161⟩,⟨Z1191,Z5811,Z1191,Z1191⟩,⟨(R u119 Z2019 119),Z6797,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R Z3023 u51 51),(R Z7402 u13 13),(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5030,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1451 96),Z6062,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2269 112),(R Z6932 u13 13),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3208 u118 118),Z7528,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R Z670 u73 73),Z5373,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6321 u13 13) u41 41),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2437 112),(R Z7072 u13 13),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3501,(R Z7664 u85 85),Z3501,Z3501⟩⟩,⟨⟨(R (R Z986 u81 81) u115 115),Z5597,(R (R Z986 u81 81) u115 115),(R (R Z986 u81 81) u115 115)⟩,⟨Z1857,Z6592,Z1857,Z1857⟩,⟨(R u54 (R (R Z2757 u50 50) u53 53) 54),(R (R (R Z7193 u10 10) u13 13) u74 74),(R u54 (R (R Z2757 u50 50) u53 53) 54),(R u54 (R (R Z2757 u50 50) u53 53) 54)⟩,Z3793⟩⟩,⟨⟨⟨Z187,Z4804,Z187,Z187⟩,⟨(R u96 Z1235 96),Z5850,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2061 112),(R Z6827 u85 85),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3077,(R (R (R Z7427 u13 13) u41 41) u85 85),Z3077,Z3077⟩⟩,⟨⟨Z350,Z5157,Z350,Z350⟩,⟨(R u32 Z1532 32),Z6114,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2333,Z6956,Z2333,Z2333⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7551 u41 41),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z771 u75 75),Z5413,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨Z1754,Z6372,Z1754,Z1754⟩,⟨(R u112 Z2482 112),Z7097,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3566,Z7740,Z3566,Z3566⟩⟩,⟨⟨Z1022,Z5685,Z1022,Z1022⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6668,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2840,(R (R Z7214 u10 10) u74 74),Z2840,Z2840⟩,Z3842⟩⟩,⟨⟨⟨Z262,Z4870,Z262,Z262⟩,⟨(R (R Z1330 u10 10) u25 25),Z5871,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2153,Z6861,Z2153,Z2153⟩,⟨Z3112,(R Z7460 u13 13),Z3112,Z3112⟩⟩,⟨⟨Z392,Z5269,Z392,Z392⟩,⟨(R u32 Z1580 32),(R (R (R Z6175 u10 10) u13 13) u74 74),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2352 48),(R Z6981 u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3339,Z7595,Z3339,Z3339⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5472,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1796,Z6428,Z1796,Z1796⟩,⟨(R Z2574 u118 118),Z7128,(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3641,Z7774,Z3641,Z3641⟩⟩,⟨⟨Z1044,Z5734,Z1044,Z1044⟩,⟨Z1931,(R Z6736 u85 85),Z1931,Z1931⟩,⟨Z2956,(R (R (R Z7236 u10 10) u74 74) u85 85),Z2956,Z2956⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z4737,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R (R Z1146 u85 85) u118 118),Z5781,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R Z2002 u55 55),(R (R Z6763 u10 10) u74 74),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R Z2996 u121 121),(R (R (R Z7275 u10 10) u41 41) u74 74),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z294,Z4937,Z294,Z294⟩,⟨(R Z1411 u75 75),Z6020,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2236,(R (R (R Z6902 u10 10) u13 13) u74 74),Z2236,Z2236⟩,⟨(R Z3156 u121 121),(R Z7502 u85 85),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R Z616 u75 75),Z5355,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1647 96),(R (R Z6228 u10 10) u74 74),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2407 48),(R (R Z7040 u10 10) u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3454,(R Z7646 u85 85),Z3454,Z3454⟩⟩,⟨⟨Z941,Z5543,Z941,Z941⟩,⟨Z1837,(R Z6544 u41 41),Z1837,Z1837⟩,⟨(R Z2677 u115 115),(R Z7156 u41 41),(R Z2677 u115 115),(R Z2677 u115 115)⟩,⟨Z3758,(R Z7830 u41 41),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z173,Z4773,Z173,Z173⟩,⟨(R Z1195 u85 85),Z5815,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u119 Z2023 119),Z6803,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z3035,(R Z7409 u13 13),Z3035,Z3035⟩⟩,⟨⟨Z333,Z5058,Z333,Z333⟩,⟨Z1466,Z6070,Z1466,Z1466⟩,⟨(R u112 Z2279 112),(R Z6937 u13 13),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3232 u55 55),(R Z7532 u41 41),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨(R Z697 u10 10),Z5380,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1712,(R Z6328 u13 13),Z1712,Z1712⟩,⟨(R u48 Z2465 48),(R Z7079 u13 13),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3512,(R (R Z7670 u41 41) u85 85),Z3512,Z3512⟩⟩,⟨⟨Z991,Z5643,Z991,Z991⟩,⟨Z1863,Z6608,Z1863,Z1863⟩,⟨(R u119 Z2817 119),(R (R (R Z7199 u10 10) u13 13) u74 74),(R u119 Z2817 119),(R u119 Z2817 119)⟩,Z3810⟩⟩,⟨⟨⟨Z191,Z4810,Z191,Z191⟩,⟨(R u96 Z1242 96),Z5858,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2070 112),(R Z6841 u41 41),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3087,(R (R Z7433 u13 13) u85 85),Z3087,Z3087⟩⟩,⟨⟨Z354,Z5188,Z354,Z354⟩,⟨(R u96 Z1546 96),(R Z6122 u85 85),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2338,Z6961,Z2338,Z2338⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7568 u85 85),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z777,Z5417,Z777,Z777⟩,⟨Z1759,Z6392,Z1759,Z1759⟩,⟨(R u112 Z2487 112),Z7101,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3613,Z7747,Z3613,Z3613⟩⟩,⟨⟨Z1027,Z5696,Z1027,Z1027⟩,⟨Z1906,Z6712,Z1906,Z1906⟩,⟨(R u119 Z2872 119),(R (R Z7219 u10 10) u74 74),(R u119 Z2872 119),(R u119 Z2872 119)⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4900,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u89 Z1338 89),Z5950,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2165,(R Z6867 u41 41),Z2165,Z2165⟩,⟨Z3121,(R (R Z7473 u13 13) u41 41),Z3121,Z3121⟩⟩,⟨⟨Z404,Z5284,Z404,Z404⟩,⟨(R u96 Z1600 96),(R (R (R Z6185 u10 10) u74 74) u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2364 48),Z6998,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3375,Z7602,Z3375,Z3375⟩⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z5478,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨(R Z1812 u115 115),(R Z6456 u85 85),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨Z2647,Z7134,Z2647,Z2647⟩,⟨Z3647,Z7794,Z3647,Z3647⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5747,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1951,(R Z6741 u41 41),Z1951,Z1951⟩,⟨Z2965,(R (R Z7251 u10 10) u74 74),Z2965,Z2965⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4512,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u54 Z1102 54),Z5752,(R u54 Z1102 54),(R u54 Z1102 54)⟩,⟨Z1963,(R (R (R Z6749 u10 10) u13 13) u74 74),Z1963,Z1963⟩,⟨Z2985,(R (R (R Z7258 u10 10) u41 41) u74 74),Z2985,Z2985⟩⟩,⟨⟨Z283,Z4906,Z283,Z283⟩,⟨Z1360,Z5976,Z1360,Z1360⟩,⟨(R Z2184 u74 74),Z6883,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3134,(R Z7487 u13 13),Z3134,Z3134⟩⟩,⟨⟨(R u11 Z518 11),Z5311,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨(R u96 Z1605 96),(R (R Z6198 u10 10) u74 74),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2385 112),Z7008,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3392,(R Z7612 u41 41),Z3392,Z3392⟩⟩,⟨⟨Z924,Z5495,Z924,Z924⟩,⟨Z1818,(R (R Z6465 u41 41) u85 85),Z1818,Z1818⟩,⟨(R (R Z2652 u50 50) u51 51),Z7139,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3660,(R Z7801 u41 41),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4751,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1159,Z5786,Z1159,Z1159⟩,⟨Z2010,(R Z6784 u13 13),Z2010,Z2010⟩,⟨Z3005,(R (R Z7282 u10 10) u74 74),Z3005,Z3005⟩⟩,⟨⟨Z299,Z4960,Z299,Z299⟩,⟨(R u32 Z1431 32),(R (R Z6036 u10 10) u74 74),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2241 u75 75),(R (R Z6908 u10 10) u74 74),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u54 Z3167 54),(R Z7509 u85 85),(R u54 Z3167 54),(R u54 Z3167 54)⟩⟩,⟨⟨Z654,Z5362,Z654,Z654⟩,⟨(R u96 Z1652 96),(R Z6300 u13 13),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2430 112),(R (R (R Z7046 u10 10) u41 41) u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3489,(R (R Z7653 u41 41) u85 85),Z3489,Z3489⟩⟩,⟨⟨Z967,Z5573,Z967,Z967⟩,⟨Z1847,Z6564,Z1847,Z1847⟩,⟨(R u113 Z2724 113),Z7170,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3764⟩⟩,⟨⟨⟨Z179,Z4785,Z179,Z179⟩,⟨(R u32 Z1212 32),Z5834,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2041 48),Z6817,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z3049 u115 115) u121 121),(R (R Z7416 u13 13) u41 41),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z343,Z5094,Z343,Z343⟩,⟨(R u89 Z1505 89),Z6092,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2295,Z6946,Z2295,Z2295⟩,⟨(R u119 Z3251 119),Z7540,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z721,Z5391,Z721,Z721⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6350,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2475 112),Z7086,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3521,(R Z7677 u85 85),Z3521,Z3521⟩⟩,⟨⟨Z1014,Z5671,Z1014,Z1014⟩,⟨Z1869,(R Z6632 u41 41),Z1869,Z1869⟩,⟨(R u119 Z2829 119),(R (R Z7205 u10 10) u74 74),(R u119 Z2829 119),(R u119 Z2829 119)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4840,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5864,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2079,Z6848,Z2079,Z2079⟩,⟨Z3103,(R Z7451 u13 13),Z3103,Z3103⟩⟩,⟨⟨Z380,Z5202,Z380,Z380⟩,⟨(R u96 Z1557 96),Z6140,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2343,(R Z6972 u85 85),Z2343,Z2343⟩,⟨Z3322,(R Z7575 u85 85),Z3322,Z3322⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5453,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1765,(R Z6404 u85 85),Z1765,Z1765⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),(R Z7109 u85 85),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u121 121)⟩,⟨Z3618,Z7757,Z3618,Z3618⟩⟩,⟨⟨Z1034,Z5704,Z1034,Z1034⟩,⟨Z1919,Z6721,Z1919,Z1919⟩,⟨(R u49 Z2898 49),(R (R Z7226 u10 10) u74 74),(R u49 Z2898 49),(R u49 Z2898 49)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z4720,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R u54 Z1114 54),Z5758,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨(R Z1974 u118 118),(R (R Z6754 u10 10) u74 74),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2989,(R (R Z7264 u10 10) u74 74),Z2989,Z2989⟩⟩,⟨⟨Z287,Z4922,Z287,Z287⟩,⟨(R u89 Z1388 89),(R Z5984 u85 85),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u11 Z2209 11),(R Z6889 u85 85),(R u11 Z2209 11),(R u11 Z2209 11)⟩,⟨Z3145,Z7492,Z3145,Z3145⟩⟩,⟨⟨(R u11 (R u9 Z525 9) 11),Z5323,(R u11 (R u9 Z525 9) 11),(R u11 (R u9 Z525 9) 11)⟩,⟨Z1624,(R (R (R Z6206 u10 10) u41 41) u74 74),Z1624,Z1624⟩,⟨(R u112 Z2389 112),Z7015,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3397,Z7620,Z3397,Z3397⟩⟩,⟨⟨Z929,Z5501,Z929,Z929⟩,⟨Z1822,(R Z6472 u85 85),Z1822,Z1822⟩,⟨Z2669,(R Z7145 u41 41),Z2669,Z2669⟩,⟨Z3668,Z7807,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z158,Z4759,Z158,Z158⟩,⟨Z1180,Z5807,Z1180,Z1180⟩,⟨Z2016,Z6793,Z2016,Z2016⟩,⟨Z3018,(R Z7398 u13 13),Z3018,Z3018⟩⟩,⟨⟨Z310,Z4977,Z310,Z310⟩,⟨(R u96 Z1445 96),Z6052,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2254 48),(R (R Z6914 u10 10) u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3191,Z7523,Z3191,Z3191⟩⟩,⟨⟨(R Z666 u73 73),Z5370,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u96 Z1656 96),(R Z6314 u13 13),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2434 112),(R (R Z7052 u10 10) u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3496,(R Z7659 u85 85),Z3496,Z3496⟩⟩,⟨⟨(R Z983 u81 81),Z5583,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1852,(R Z6575 u41 41),Z1852,Z1852⟩,⟨(R u54 Z2754 54),(R (R (R Z7189 u10 10) u13 13) u74 74),(R u54 Z2754 54),(R u54 Z2754 54)⟩,Z3771⟩⟩,⟨⟨⟨Z183,Z4795,Z183,Z183⟩,⟨(R u32 Z1221 32),Z5841,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2048 48),(R (R Z6822 u41 41) u85 85),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3056,(R Z7422 u13 13),Z3056,Z3056⟩⟩,⟨⟨Z347,Z5107,Z347,Z347⟩,⟨(R u32 Z1521 32),(R (R Z6104 u10 10) u74 74),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2329,Z6951,Z2329,Z2329⟩,⟨Z3260,(R Z7546 u41 41),Z3260,Z3260⟩⟩,⟨⟨(R Z748 u13 13),Z5409,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨Z1751,Z6364,Z1751,Z1751⟩,⟨(R u112 Z2479 112),Z7092,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3536,(R Z7734 u41 41),Z3536,Z3536⟩⟩,⟨⟨Z1018,Z5682,Z1018,Z1018⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6648 u41 41),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u119 (R Z2836 u115 115) 119),(R (R Z7209 u10 10) u74 74),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩,Z3830⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4860,(R Z244 u85 85),(R Z244 u85 85)⟩,⟨Z1307,Z5868,Z1307,Z1307⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z6856 u41 41),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3108,(R Z7455 u13 13),Z3108,Z3108⟩⟩,⟨⟨Z386,Z5225,Z386,Z386⟩,⟨(R u96 Z1561 96),Z6168,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2349 48),(R Z6976 u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3333,(R Z7590 u41 41),Z3333,Z3333⟩⟩,⟨⟨Z883,Z5469,Z883,Z883⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6420,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2556 113),(R Z7115 u85 85),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3633,Z7768,Z3633,Z3633⟩⟩,⟨⟨Z1039,Z5720,Z1039,Z1039⟩,⟨Z1924,(R (R Z6731 u10 10) u74 74),Z1924,Z1924⟩,⟨Z2949,(R (R (R (R Z7231 u10 10) u41 41) u74 74) u85 85),Z2949,Z2949⟩,Z3869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4734,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1143 u85 85) u118 118),Z5776,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z1978,(R (R Z6758 u10 10) u74 74),Z1978,Z1978⟩,⟨(R Z2993 u121 121),(R (R Z7270 u10 10) u74 74),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z291,Z4929,Z291,Z291⟩,⟨(R u89 Z1399 89),(R Z6004 u41 41),(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2226,Z6895,Z2226,Z2226⟩,⟨(R Z3152 u121 121),Z7498,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z5337,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R u96 Z1644 96),(R (R Z6222 u10 10) u74 74),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2404 48),Z7035,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3436,(R Z7643 u85 85),Z3436,Z3436⟩⟩,⟨⟨(R Z933 u81 81),Z5506,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1831,Z6536,Z1831,Z1831⟩,⟨Z2673,Z7151,Z2673,Z2673⟩,⟨Z3710,(R Z7820 u41 41),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4768,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u119 Z1192 119),Z5812,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u119 Z2020 119),Z6798,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R Z3025 u51 51),(R (R Z7404 u13 13) u41 41),(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨Z329,Z5051,Z329,Z329⟩,⟨(R u96 Z1452 96),Z6064,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2273 112),(R Z6933 u13 13),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3210 u118 118),Z7529,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z671,Z5374,Z671,Z671⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6322 u13 13) u41 41),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2457 48),(R Z7073 u13 13),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3503,(R Z7665 u85 85),Z3503,Z3503⟩⟩,⟨⟨(R (R Z988 u81 81) u115 115),Z5608,(R (R Z988 u81 81) u115 115),(R (R Z988 u81 81) u115 115)⟩,⟨Z1858,Z6596,Z1858,Z1858⟩,⟨(R u54 (R (R Z2759 u50 50) u53 53) 54),(R (R (R Z7194 u10 10) u13 13) u74 74),(R u54 (R (R Z2759 u50 50) u53 53) 54),(R u54 (R (R Z2759 u50 50) u53 53) 54)⟩,Z3794⟩⟩,⟨⟨⟨Z188,Z4805,Z188,Z188⟩,⟨(R u96 Z1236 96),Z5852,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2064 112),(R Z6828 u85 85),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3078,(R (R Z7428 u13 13) u85 85),Z3078,Z3078⟩⟩,⟨⟨Z351,Z5164,Z351,Z351⟩,⟨(R u32 Z1533 32),Z6116,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2334,Z6957,Z2334,Z2334⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7564,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z773 u75 75),Z5414,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1755,(R Z6376 u41 41),Z1755,Z1755⟩,⟨(R u112 Z2483 112),Z7098,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3589,(R Z7741 u41 41),Z3589,Z3589⟩⟩,⟨⟨Z1023,Z5692,Z1023,Z1023⟩,⟨Z1899,Z6672,Z1899,Z1899⟩,⟨(R u54 Z2852 54),(R (R (R Z7215 u10 10) u74 74) u85 85),(R u54 Z2852 54),(R u54 Z2852 54)⟩,Z3847⟩⟩,⟨⟨⟨Z263,Z4873,Z263,Z263⟩,⟨(R Z1333 u10 10),Z5872,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R (R Z2159 u10 10) u41 41),Z6862,(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,⟨Z3115,(R (R Z7468 u13 13) u41 41),Z3115,Z3115⟩⟩,⟨⟨Z395,Z5274,Z395,Z395⟩,⟨(R u32 Z1581 32),(R (R (R Z6176 u10 10) u13 13) u74 74),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2360 48),Z6992,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3352,Z7596,Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5473,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1798,Z6440,Z1798,Z1798⟩,⟨Z2628,Z7129,Z2628,Z2628⟩,⟨Z3642,(R Z7776 u41 41),Z3642,Z3642⟩⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5739,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u54 Z1932 54),Z6738,(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨Z2958,(R (R (R Z7237 u10 10) u74 74) u85 85),Z2958,Z2958⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4740,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1147 u118 118),Z5782,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2004,(R Z6779 u13 13),Z2004,Z2004⟩,⟨(R Z2997 u121 121),(R (R (R Z7276 u10 10) u41 41) u74 74),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z295,Z4938,Z295,Z295⟩,⟨(R u32 Z1420 32),Z6024,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2237 u75 75),(R (R Z6903 u10 10) u74 74),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R Z3157 u121 121),(R Z7503 u85 85),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R Z617 u74 74),Z5357,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1648 96),(R (R Z6230 u10 10) u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2409 48),(R (R (R Z7041 u10 10) u74 74) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3456,(R Z7649 u85 85),Z3456,Z3456⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5547,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1843,Z6546,Z1843,Z1843⟩,⟨(R Z2678 u115 115),(R Z7157 u41 41),(R Z2678 u115 115),(R Z2678 u115 115)⟩,⟨Z3759,(R Z7831 u41 41),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z174,Z4774,Z174,Z174⟩,⟨(R u32 Z1203 32),Z5816,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2025,Z6804,Z2025,Z2025⟩,⟨Z3044,(R Z7410 u13 13),Z3044,Z3044⟩⟩,⟨⟨Z334,Z5059,Z334,Z334⟩,⟨(R (R Z1489 u13 13) u25 25),Z6072,(R (R Z1489 u13 13) u25 25),(R (R Z1489 u13 13) u25 25)⟩,⟨(R u112 Z2280 112),(R (R Z6939 u13 13) u41 41),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3234,Z7533,Z3234,Z3234⟩⟩,⟨⟨Z705,Z5381,Z705,Z705⟩,⟨Z1723,(R Z6340 u13 13),Z1723,Z1723⟩,⟨(R u48 Z2471 48),(R Z7080 u13 13),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3514,(R (R Z7671 u41 41) u85 85),Z3514,Z3514⟩⟩,⟨⟨Z992,Z5649,Z992,Z992⟩,⟨Z1865,Z6620,Z1865,Z1865⟩,⟨(R u119 Z2821 119),(R (R (R Z7200 u10 10) u13 13) u74 74),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3813⟩⟩,⟨⟨⟨Z192,Z4811,Z192,Z192⟩,⟨(R u96 Z1244 96),Z5859,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2071 112),Z6842,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3092,(R Z7444 u13 13),Z3092,Z3092⟩⟩,⟨⟨Z366,Z5189,Z366,Z366⟩,⟨(R u96 Z1547 96),(R Z6124 u85 85),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2339,Z6963,Z2339,Z2339⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7569 u85 85),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5422,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1760,Z6396,Z1760,Z1760⟩,⟨(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),Z7104,(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53)⟩,⟨Z3614,(R Z7748 u41 41),Z3614,Z3614⟩⟩,⟨⟨Z1028,Z5697,Z1028,Z1028⟩,⟨Z1907,(R (R Z6714 u10 10) u74 74),Z1907,Z1907⟩,⟨(R u119 Z2873 119),(R (R (R Z7220 u10 10) u41 41) u74 74),(R u119 Z2873 119),(R u119 Z2873 119)⟩,Z3855⟩⟩,⟨⟨⟨Z276,Z4902,Z276,Z276⟩,⟨(R u89 Z1340 89),Z5960,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2167,(R Z6868 u41 41),Z2167,Z2167⟩,⟨(R Z3126 u53 53),(R Z7476 u13 13),(R Z3126 u53 53),(R Z3126 u53 53)⟩⟩,⟨⟨Z405,Z5286,Z405,Z405⟩,⟨(R u96 Z1601 96),(R (R (R Z6186 u10 10) u74 74) u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2375 112),Z6999,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3378,Z7603,Z3378,Z3378⟩⟩,⟨⟨Z920,Z5479,Z920,Z920⟩,⟨Z1813,(R Z6458 u85 85),Z1813,Z1813⟩,⟨Z2648,Z7135,Z2648,Z2648⟩,⟨Z3649,Z7795,Z3649,Z3649⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5748,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1954,Z6742,Z1954,Z1954⟩,⟨(R Z2967 u50 50),(R (R Z7254 u10 10) u74 74),(R Z2967 u50 50),(R Z2967 u50 50)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4576,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u54 Z1104 54),Z5753,(R u54 Z1104 54),(R u54 Z1104 54)⟩,⟨Z1968,(R (R Z6750 u10 10) u74 74),Z1968,Z1968⟩,⟨Z2986,(R (R Z7259 u10 10) u74 74),Z2986,Z2986⟩⟩,⟨⟨Z284,Z4912,Z284,Z284⟩,⟨Z1369,Z5978,Z1369,Z1369⟩,⟨(R Z2185 u74 74),(R (R Z6884 u10 10) u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3139,(R Z7488 u13 13),Z3139,Z3139⟩⟩,⟨⟨(R u11 Z519 11),Z5312,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨(R u96 Z1606 96),(R (R Z6200 u10 10) u74 74),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2386 112),(R Z7009 u41 41),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3393,(R Z7615 u41 41),Z3393,Z3393⟩⟩,⟨⟨Z925,Z5497,Z925,Z925⟩,⟨Z1819,(R (R Z6466 u41 41) u85 85),Z1819,Z1819⟩,⟨Z2666,Z7142,Z2666,Z2666⟩,⟨Z3661,(R Z7802 u41 41),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4753,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1160,Z5787,Z1160,Z1160⟩,⟨(R u119 Z2013 119),(R (R Z6786 u13 13) u41 41),(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨Z3006,(R (R Z7290 u10 10) u74 74),Z3006,Z3006⟩⟩,⟨⟨Z300,Z4962,Z300,Z300⟩,⟨(R u32 Z1432 32),(R Z6044 u13 13),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2243 48),(R (R Z6909 u10 10) u74 74),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u54 Z3176 54),(R Z7510 u85 85),(R u54 Z3176 54),(R u54 Z3176 54)⟩⟩,⟨⟨Z660,Z5363,Z660,Z660⟩,⟨(R u96 Z1653 96),(R (R Z6304 u13 13) u85 85),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2431 112),(R (R Z7047 u10 10) u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3491,(R Z7654 u85 85),Z3491,Z3491⟩⟩,⟨⟨Z968,Z5574,Z968,Z968⟩,⟨Z1848,Z6568,Z1848,Z1848⟩,⟨(R u54 Z2748 54),Z7171,(R u54 Z2748 54),(R u54 Z2748 54)⟩,Z3765⟩⟩,⟨⟨⟨Z180,Z4790,Z180,Z180⟩,⟨(R u32 Z1215 32),Z5835,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2044 48),(R Z6819 u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z3051 u115 115) u121 121),(R Z7417 u13 13),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z344,Z5098,Z344,Z344⟩,⟨(R u89 Z1511 89),Z6096,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2326,(R Z6947 u85 85),Z2326,Z2326⟩,⟨(R u119 Z3252 119),Z7543,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R Z723 u74 74),Z5404,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6352,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2476 112),Z7087,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3522,(R Z7685 u85 85),Z3522,Z3522⟩⟩,⟨⟨Z1015,Z5678,Z1015,Z1015⟩,⟨Z1870,(R Z6641 u41 41),Z1870,Z1870⟩,⟨(R u119 Z2833 119),(R (R Z7206 u10 10) u74 74),(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4843,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5865,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2110,(R Z6849 u41 41),Z2110,Z2110⟩,⟨Z3104,(R Z7452 u13 13),Z3104,Z3104⟩⟩,⟨⟨Z382,Z5213,Z382,Z382⟩,⟨(R u96 Z1558 96),Z6148,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2344,(R Z6973 u85 85),Z2344,Z2344⟩,⟨Z3326,(R Z7576 u85 85),Z3326,Z3326⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5455,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1770,Z6412,Z1770,Z1770⟩,⟨(R u113 Z2550 113),(R Z7110 u85 85),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3619,Z7758,Z3619,Z3619⟩⟩,⟨⟨Z1036,Z5706,Z1036,Z1036⟩,⟨Z1920,Z6722,Z1920,Z1920⟩,⟨(R u49 Z2904 49),(R (R (R Z7228 u10 10) u74 74) u85 85),(R u49 Z2904 49),(R u49 Z2904 49)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4728,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1133,Z5759,Z1133,Z1133⟩,⟨(R Z1975 u118 118),(R (R Z6755 u10 10) u74 74),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2990,(R (R (R Z7265 u10 10) u41 41) u74 74),Z2990,Z2990⟩⟩,⟨⟨Z288,Z4923,Z288,Z288⟩,⟨(R u89 Z1390 89),Z5992,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2217,Z6891,Z2217,Z2217⟩,⟨Z3146,Z7493,Z3146,Z3146⟩⟩,⟨⟨(R u11 Z531 11),Z5330,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R u32 Z1628 32),(R (R (R Z6208 u10 10) u41 41) u74 74),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2390 112),(R Z7016 u41 41),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3399,Z7630,Z3399,Z3399⟩⟩,⟨⟨(R Z930 u81 81),Z5503,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1825,(R Z6484 u85 85),Z1825,Z1825⟩,⟨Z2670,Z7146,Z2670,Z2670⟩,⟨Z3670,Z7815,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z159,Z4760,Z159,Z159⟩,⟨(R u119 Z1181 119),Z5808,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u119 Z2017 119),(R Z6794 u85 85),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R Z3020 u51 51),(R (R Z7399 u13 13) u85 85),(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨Z320,Z5001,Z320,Z320⟩,⟨(R u96 Z1446 96),(R Z6054 u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2259 48),(R (R Z6915 u10 10) u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3205 u118 118),(R Z7524 u41 41),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R Z667 u73 73),Z5371,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R u96 Z1657 96),(R Z6316 u13 13),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2435 112),(R Z7068 u13 13),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3498,(R (R Z7660 u41 41) u85 85),Z3498,Z3498⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5585,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1854,(R Z6576 u41 41),Z1854,Z1854⟩,⟨(R u54 (R (R Z2755 u50 50) u53 53) 54),(R (R (R (R Z7190 u10 10) u13 13) u74 74) u85 85),(R u54 (R (R Z2755 u50 50) u53 53) 54),(R u54 (R (R Z2755 u50 50) u53 53) 54)⟩,Z3773⟩⟩,⟨⟨⟨Z185,Z4799,Z185,Z185⟩,⟨(R u96 Z1229 96),Z5848,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2050 48),(R Z6823 u85 85),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3067,(R (R Z7424 u13 13) u85 85),Z3067,Z3067⟩⟩,⟨⟨Z348,Z5137,Z348,Z348⟩,⟨(R u32 Z1522 32),(R Z6110 u13 13),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2330,(R Z6952 u41 41),Z2330,Z2330⟩,⟨Z3264,(R Z7549 u41 41),Z3264,Z3264⟩⟩,⟨⟨Z764,Z5410,Z764,Z764⟩,⟨Z1752,Z6366,Z1752,Z1752⟩,⟨(R u112 Z2480 112),Z7093,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3540,Z7738,Z3540,Z3540⟩⟩,⟨⟨Z1019,Z5683,Z1019,Z1019⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z6652 u41 41),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u119 (R Z2838 u115 115) 119),(R (R Z7212 u10 10) u74 74),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩,Z3831⟩⟩,⟨⟨⟨Z247,Z4865,Z247,Z247⟩,⟨Z1325,Z5869,Z1325,Z1325⟩,⟨(R (R Z2135 u73 73) u121 121),Z6857,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3109,(R Z7458 u13 13),Z3109,Z3109⟩⟩,⟨⟨Z389,Z5252,Z389,Z389⟩,⟨(R u32 Z1574 32),(R (R (R Z6173 u10 10) u13 13) u74 74),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2350 48),(R Z6979 u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3335,Z7591,Z3335,Z3335⟩⟩,⟨⟨Z894,Z5470,Z894,Z894⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6424 u41 41),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2557 113),(R Z7116 u85 85),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3635,(R Z7769 u41 41),Z3635,Z3635⟩⟩,⟨⟨Z1040,Z5721,Z1040,Z1040⟩,⟨(R u54 Z1927 54),(R Z6733 u13 13),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2950,(R (R (R Z7232 u10 10) u74 74) u85 85),Z2950,Z2950⟩,Z3870⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4735,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1144 u85 85) u118 118),Z5779,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z1988,(R (R Z6761 u10 10) u74 74),Z1988,Z1988⟩,⟨(R Z2994 u121 121),(R (R Z7271 u10 10) u74 74),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z292,Z4931,Z292,Z292⟩,⟨(R u89 Z1401 89),Z6006,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2227,Z6898,Z2227,Z2227⟩,⟨(R Z3153 u121 121),Z7499,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z5339,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨(R u96 Z1645 96),(R (R Z6224 u10 10) u74 74),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2405 48),(R (R (R Z7038 u10 10) u13 13) u74 74),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3437,(R Z7644 u85 85),Z3437,Z3437⟩⟩,⟨⟨(R Z934 u81 81),Z5507,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1833,Z6540,Z1833,Z1833⟩,⟨(R Z2675 u115 115),(R Z7152 u41 41),(R Z2675 u115 115),(R Z2675 u115 115)⟩,⟨Z3715,(R Z7821 u41 41),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4769,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u119 Z1193 119),Z5813,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2021,(R Z6799 u41 41),Z2021,Z2021⟩,⟨Z3031,(R Z7405 u13 13),Z3031,Z3031⟩⟩,⟨⟨Z330,Z5053,Z330,Z330⟩,⟨(R u96 Z1456 96),Z6066,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2274 112),(R (R Z6934 u13 13) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3211,Z7530,Z3211,Z3211⟩⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z5376,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6323 u13 13) u41 41),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2458 48),(R (R Z7075 u13 13) u41 41),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3505,(R Z7666 u85 85),Z3505,Z3505⟩⟩,⟨⟨Z989,Z5621,Z989,Z989⟩,⟨Z1859,Z6600,Z1859,Z1859⟩,⟨(R u119 Z2815 119),(R (R (R (R Z7195 u10 10) u13 13) u41 41) u74 74),(R u119 Z2815 119),(R u119 Z2815 119)⟩,Z3799⟩⟩,⟨⟨⟨Z189,Z4807,Z189,Z189⟩,⟨(R u96 Z1238 96),Z5853,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2065 112),Z6839,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3080,(R (R Z7431 u13 13) u85 85),Z3080,Z3080⟩⟩,⟨⟨Z352,Z5179,Z352,Z352⟩,⟨(R u32 Z1534 32),Z6118,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2335,Z6958,Z2335,Z2335⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7565,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z774,Z5415,Z774,Z774⟩,⟨Z1756,Z6378,Z1756,Z1756⟩,⟨(R u112 Z2484 112),Z7099,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3594,Z7742,Z3594,Z3594⟩⟩,⟨⟨Z1024,Z5694,Z1024,Z1024⟩,⟨Z1901,Z6704,Z1901,Z1901⟩,⟨(R u54 Z2853 54),(R (R Z7217 u10 10) u74 74),(R u54 Z2853 54),(R u54 Z2853 54)⟩,Z3849⟩⟩,⟨⟨⟨Z267,Z4875,Z267,Z267⟩,⟨(R u89 Z1335 89),Z5914,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R Z2162 u10 10),(R Z6863 u41 41),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3117,(R (R Z7471 u13 13) u41 41),Z3117,Z3117⟩⟩,⟨⟨Z401,Z5277,Z401,Z401⟩,⟨(R u32 Z1582 32),(R (R Z6182 u10 10) u74 74),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2361 48),(R Z6994 u41 41),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3357,(R Z7598 u41 41),Z3357,Z3357⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5476,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1800,Z6444,Z1800,Z1800⟩,⟨Z2645,(R Z7130 u41 41),Z2645,Z2645⟩,⟨Z3644,(R Z7779 u41 41),Z3644,Z3644⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5743,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u54 Z1934 54),Z6739,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2959,(R (R Z7249 u10 10) u74 74),Z2959,Z2959⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4742,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1148,Z5783,Z1148,Z1148⟩,⟨(R u119 Z2006 119),(R Z6780 u13 13),(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2998,(R (R (R Z7277 u10 10) u41 41) u74 74),Z2998,Z2998⟩⟩,⟨⟨Z296,Z4940,Z296,Z296⟩,⟨(R u32 Z1424 32),Z6028,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R Z2238 u75 75),(R (R Z6904 u10 10) u74 74),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3158,(R Z7504 u85 85),Z3158,Z3158⟩⟩,⟨⟨Z647,Z5359,Z647,Z647⟩,⟨(R u96 Z1649 96),(R (R Z6232 u10 10) u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2411 48),(R (R Z7043 u10 10) u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3458,(R Z7650 u85 85),Z3458,Z3458⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5548,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1844,Z6548,Z1844,Z1844⟩,⟨(R Z2679 u115 115),Z7160,(R Z2679 u115 115),(R Z2679 u115 115)⟩,⟨Z3760,(R Z7832 u41 41),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z175,Z4775,Z175,Z175⟩,⟨(R u32 Z1206 32),Z5825,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2032 48),(R Z6806 u85 85),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z3046 u115 115) u121 121),(R (R Z7411 u13 13) u85 85),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z335,Z5064,Z335,Z335⟩,⟨(R u89 Z1498 89),(R Z6074 u41 41),(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u112 Z2281 112),(R Z6940 u13 13),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3235 u55 55),Z7537,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z706,Z5386,Z706,Z706⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6341 u13 13),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2472 112),(R Z7081 u13 13),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3515,(R (R Z7672 u41 41) u85 85),Z3515,Z3515⟩⟩,⟨⟨Z993,Z5652,Z993,Z993⟩,⟨Z1866,Z6624,Z1866,Z1866⟩,⟨(R u119 Z2823 119),(R (R (R Z7201 u10 10) u13 13) u74 74),(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3816⟩⟩,⟨⟨⟨Z193,Z4812,Z193,Z193⟩,⟨(R u96 Z1245 96),Z5860,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2073 112),Z6845,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3093,(R (R Z7446 u13 13) u41 41),Z3093,Z3093⟩⟩,⟨⟨Z377,Z5192,Z377,Z377⟩,⟨(R u96 Z1548 96),Z6130,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2340,(R Z6964 u41 41),Z2340,Z2340⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7570 u85 85),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5427,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1761,Z6398,Z1761,Z1761⟩,⟨(R u113 Z2507 113),Z7105,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3615,(R Z7751 u41 41),Z3615,Z3615⟩⟩,⟨⟨Z1029,Z5698,Z1029,Z1029⟩,⟨Z1911,Z6717,Z1911,Z1911⟩,⟨(R u119 Z2876 119),(R (R Z7221 u10 10) u74 74),(R u119 Z2876 119),(R u119 Z2876 119)⟩,Z3859⟩⟩,⟨⟨⟨Z277,Z4903,Z277,Z277⟩,⟨(R u89 Z1342 89),(R (R Z5962 u10 10) u74 74),(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2168,Z6871,Z2168,Z2168⟩,⟨(R Z3127 u53 53),(R Z7477 u13 13),(R Z3127 u53 53),(R Z3127 u53 53)⟩⟩,⟨⟨(R u11 (R u9 Z513 9) 11),Z5307,(R u11 (R u9 Z513 9) 11),(R u11 (R u9 Z513 9) 11)⟩,⟨(R u96 Z1602 96),(R (R (R Z6188 u10 10) u74 74) u85 85),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2376 112),Z7000,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3380,(R Z7605 u41 41),Z3380,Z3380⟩⟩,⟨⟨Z921,Z5480,Z921,Z921⟩,⟨(R Z1814 u115 115),(R Z6460 u85 85),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R (R Z2649 u50 50) u51 51),Z7136,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3651,Z7796,Z3651,Z3651⟩⟩,⟨⟨Z1095,Z5749,Z1095,Z1095⟩,⟨Z1955,Z6745,Z1955,Z1955⟩,⟨(R Z2968 u50 50),(R (R Z7255 u10 10) u74 74),(R Z2968 u50 50),(R Z2968 u50 50)⟩,Z3881⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38408 ok38408)
