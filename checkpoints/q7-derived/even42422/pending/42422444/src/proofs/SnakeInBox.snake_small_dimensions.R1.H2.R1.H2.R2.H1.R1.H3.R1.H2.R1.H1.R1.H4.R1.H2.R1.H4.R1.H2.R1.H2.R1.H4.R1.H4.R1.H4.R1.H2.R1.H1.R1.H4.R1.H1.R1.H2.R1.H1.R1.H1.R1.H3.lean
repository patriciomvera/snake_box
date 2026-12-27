import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s35257 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178765) (lf 1125991174495977510) (lf 57349)) (node (lf 105014032031895) (lf 6198817656675055681552) (lf 105014032031895) (lf 105014032031895)) (node (lf 1613893) (lf 7527172388865490616350) (lf 1613893) (lf 1613893)) (node (lf 16980353181) (lf 74774709944328) (lf 16980353181) (lf 16980353181))) (node (node (lf 909811796654784651) (lf 3424565) (lf 9224416983027188301898) (lf 909811796654784651)) (node (lf 163830319906826) (lf 7895963151853741735960) (lf 163830319906826) (lf 163830319906826)) (node (lf 1486237360290619402) (lf 9372080988917983051816) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1621357445551554600) (lf 909804098462236684) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 46732801155093) (lf 3178861) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515701) (lf 9371873814539030609944) (lf 1515701) (lf 1515701)) (node (lf 131406606491791) (lf 9298239994716249522262) (lf 131406606491791) (lf 131406606491791)) (node (lf 131407411798191) (lf 675621313469136916) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 50031738724379) (lf 1135014318951071772) (lf 50031738724379) (lf 50031738724379)) (node (lf 4094074925) (lf 9371783744745506291740) (lf 4094074925) (lf 4094074925)) (node (lf 5973401673) (lf 17247649842) (lf 5973401673) (lf 5973401673)) (node (lf 140204713140459) (lf 1044917583902031894) (lf 140204713140459) (lf 140204713140459)))) (node (node (node (lf 2617319431) (lf 3277077) (lf 111056177938482) (lf 2617319431)) (node (lf 270365) (lf 7600959357463881646096) (lf 270365) (lf 270365)) (node (lf 1630279) (lf 9371927861033094037534) (lf 1630279) (lf 1630279)) (node (lf 14967038159) (lf 1044909888260341768) (lf 14967038159) (lf 14967038159))) (node (node (lf 918820095555379338) (lf 3195205) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 3288719399) (lf 7895990173451506008088) (lf 3288719399) (lf 3288719399)) (node (lf 100344237589254090412032012) (lf 9298113871936450363438) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1117024664621220008) (lf 666610818095415310) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 954862087519248530) (lf 3424627) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 101717107859607) (lf 6715326497336932417564) (lf 101717107859607) (lf 101717107859607)) (node (lf 14027448525) (lf 1157506477490077708) (lf 14027448525) (lf 14027448525)) (node (lf 132507192107241) (lf 747678909923115028) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 120407060603019) (lf 963877534855512118) (lf 120407060603019) (lf 120407060603019)) (node (lf 4228341815) (lf 9298113862040845713436) (lf 4228341815) (lf 4228341815)) (node (lf 14564270233) (lf 1126029660020228204) (lf 14564270233) (lf 14564270233)) (node (lf 14020102025498287898684) (lf 891797393312727066) (lf 14020102025498287898684) (lf 14020102025498287898684)))) (node (node (node (lf 22541666230281) (lf 3391773) (lf 129750291808306) (lf 22541666230281)) (node (lf 1324087980348211239) (lf 6862891440528599253016) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1646665) (lf 7896026211044618059816) (lf 1646665) (lf 1646665)) (node (lf 106390194915959185433296928) (lf 9224038646573628030988) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 783713206245908618) (lf 3293515) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1071961176731410598) (lf 7822239225953552613400) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 130305886822541) (lf 8855392018564662329398) (lf 130305886822541) (lf 130305886822541)) (node (lf 1639378441399271468) (lf 7231871352502177021966) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 118209782161559) (lf 3539325) (lf 118209782161559) (lf 118209782161559)) (node (lf 8120639529) (lf 7600815248872875294748) (lf 8120639529) (lf 8120639529)) (node (lf 46734814781461) (lf 88520216461326) (lf 46734814781461) (lf 46734814781461)) (node (lf 679987) (lf 891794097999233044) (lf 679987) (lf 679987))) (node (node (lf 33537051025429) (lf 981896882039767116) (lf 33537051025429) (lf 33537051025429)) (node (lf 17114325175) (lf 6862945487022662680606) (lf 17114325175) (lf 17114325175)) (node (lf 121510733373595) (lf 8559928836122088685576) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153061708313116862) (lf 1062934181703204890) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 1006739467) (lf 3162411) (lf 909835984299442246) (lf 1006739467)) (node (lf 10920940896786848227336) (lf 7822131139562495524888) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 114912455598217) (lf 9298059825442386935848) (lf 114912455598217) (lf 114912455598217)) (node (lf 1892547) (lf 909804095509250060) (lf 1892547) (lf 1892547))) (node (node (lf 97316511015053) (lf 3539285) (lf 97316511015053) (lf 97316511015053)) (node (lf 16174686383) (lf 7600959361861928157208) (lf 16174686383) (lf 16174686383)) (node (lf 100949364644900102929465358) (lf 7822347338732888768584) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856700463) (lf 8560181040999756775438) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 84122774184073) (lf 963877532305375248) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228341787) (lf 8043591149838238384156) (lf 4228341787) (lf 4228341787)) (node (lf 52232641470487) (lf 88520753332246) (lf 52232641470487) (lf 52232641470487)) (node (lf 8523800663) (lf 747680007018823702) (lf 8523800663) (lf 8523800663))) (node (node (lf 6936696433977169445004) (lf 6420151563962208682000) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564857) (lf 6862999530218191224862) (lf 1564857) (lf 1564857)) (node (lf 6241869853) (lf 9224047651573859532808) (lf 6241869853) (lf 6241869853)) (node (lf 3260675) (lf 882796794349125670) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204363) (lf 3326221) (lf 1044942872669356082) (lf 1204363)) (node (lf 122608365592731) (lf 6420223621556246741008) (lf 122608365592731) (lf 122608365592731)) (node (lf 46734412128261) (lf 8043681222930297585694) (lf 46734412128261) (lf 46734412128261)) (node (lf 8523604059) (lf 8560172030501967134728) (lf 8523604059) (lf 8523604059))) (node (node (lf 42334217707533) (lf 3391803) (lf 127551268520018) (lf 42334217707533)) (node (lf 7315365933) (lf 9297915701458217795608) (lf 7315365933) (lf 7315365933)) (node (lf 129207314800843) (lf 8855256906177794457646) (lf 129207314800843) (lf 129207314800843)) (node (lf 132506789404841) (lf 76973733462028) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 99516071190675) (lf 3342701) (lf 99516071190675) (lf 99516071190675)) (node (lf 1499191) (lf 8043744270026546003992) (lf 1499191) (lf 1499191)) (node (lf 8781650092566125297806) (lf 88520216551438) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773255855) (lf 6125012668180596998164) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 50031738707979) (lf 963877533244899358) (lf 50031738707979) (lf 50031738707979)) (node (lf 8389107757) (lf 8043681221830785957916) (lf 8389107757) (lf 8389107757)) (node (lf 8120901717) (lf 909834887673495620) (lf 8120901717) (lf 8120901717)) (node (lf 140204578660539) (lf 1125982378402660374) (lf 140204578660539) (lf 140204578660539)))) (node (node (node (lf 4764852231) (lf 3227927) (lf 111058593857586) (lf 4764852231)) (node (lf 1319069) (lf 8855337954478412857360) (lf 1319069) (lf 1319069)) (node (lf 47834057990151) (lf 7379481348182792060968) (lf 47834057990151) (lf 47834057990151)) (node (lf 14966972575) (lf 7453124193896525578252) (lf 14966972575) (lf 14966972575))) (node (node (lf 1171471) (lf 3342661) (lf 1171471) (lf 1171471)) (node (lf 4228243471) (lf 9297942723055982067736) (lf 4228243471) (lf 4228243471)) (node (lf 114912724082829) (lf 8043618184630142189620) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846282987) (lf 7231799294908138962958) (lf 16846282987) (lf 16846282987))) (node (node (lf 30238650343447) (lf 3424633) (lf 30238650343447) (lf 30238650343447)) (node (lf 104465954168982) (lf 7600770212876601507868) (lf 104465954168982) (lf 104465954168982)) (node (lf 14027432137) (lf 88520081686540) (lf 14027432137) (lf 14027432137)) (node (lf 132507057856721) (lf 81369363791892) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 102815008776331) (lf 927848738104918074) (lf 102815008776331) (lf 102815008776331)) (node (lf 4228309039) (lf 9298122869240100470812) (lf 4228309039) (lf 4228309039)) (node (lf 51133398278171) (lf 5460866824533992112136) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445872513899808129212) (lf 1071941381091901466) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 79791760605864921497911300) (lf 3359007) (lf 7453376426261984362564) (lf 79791760605864921497911300)) (node (lf 100617059377319) (lf 7895909108658213191704) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729796874309) (lf 9371765736944066543656) (lf 57729796874309) (lf 57729796874309)) (node (lf 2105567) (lf 8707538819708075819020) (lf 2105567) (lf 2105567))) (node (node (lf 927837191354310794) (lf 3457357) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1071961176664227982) (lf 9150404799263056248856) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8707800064226900869260) (lf 9298239977124063477814) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091597) (lf 891790796242960398) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 118209782210711) (lf 3441023) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639129) (lf 9297915703657241051164) (lf 12416639129) (lf 12416639129)) (node (lf 12544200348022960848916) (lf 1157509776561881108) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16711852213) (lf 9224281845351552991252) (lf 16711852213) (lf 16711852213))) (node (node (lf 85835946946058649289785356) (lf 981897981551394894) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 9371806279240076607646) (lf 7822176178857304195102) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 138003676356763) (lf 666607514997129224) (lf 138003676356763) (lf 138003676356763)) (node (lf 1056889) (lf 9224443978236673507354) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1812062219) (lf 3309867) (lf 108859570667590) (lf 1812062219)) (node (lf 15637749927) (lf 9150296712871999160344) (lf 15637749927) (lf 15637749927)) (node (lf 8560262142083443769540) (lf 9298086847040151207976) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257863) (lf 1071933684510507020) (lf 15638257863) (lf 15638257863))) (node (node (lf 114908697043081) (lf 3375457) (lf 114908697043081) (lf 114908697043081)) (node (lf 11879653521) (lf 8855337958876459368472) (lf 11879653521) (lf 11879653521)) (node (lf 131405666967751) (lf 8855392028460266979400) (lf 131405666967751) (lf 131405666967751)) (node (lf 1648379043718479918) (lf 909805197973864462) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 119307280507017) (lf 878294296514854936) (lf 119307280507017) (lf 119307280507017)) (node (lf 94905178124558541550665754) (lf 7896026204447548293148) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 65427317907479) (lf 882790198017556506) (lf 65427317907479) (lf 65427317907479)) (node (lf 13872528070710259286072) (lf 909809593067388950) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1302559) (lf 7822104113566684741648) (lf 1302559) (lf 1302559)) (node (lf 1548473) (lf 7600878300367170224158) (lf 1548473) (lf 1548473)) (node (lf 8389369933) (lf 693629114908885000) (lf 8389369933) (lf 8389369933)) (node (lf 3326211) (lf 8781541983078813581350) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 872488965) (lf 3293455) (lf 1126007667169984562) (lf 872488965)) (node (lf 122608365592719) (lf 7895963147455695224848) (lf 122608365592719) (lf 122608365592719)) (node (lf 1459212463588810756) (lf 8043699237328807100446) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 6376054815) (lf 909801897023062024) (lf 6376054815) (lf 6376054815))) (node (node (lf 112709673787531) (lf 3375425) (lf 130849803452498) (lf 112709673787531)) (node (lf 15906250925) (lf 7600833261072361553944) (lf 15906250925) (lf 15906250925)) (node (lf 8634004080183119200394) (lf 7822320302841473335342) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136905372803273) (lf 1125976880844816396) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 117110136283283) (lf 3309935) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638307680279) (lf 9371909843336049639448) (lf 34638307680279) (lf 34638307680279)) (node (lf 5436465229) (lf 74775448141832) (lf 5436465229) (lf 5436465229)) (node (lf 9372026984762365821102) (lf 7453178241490100633620) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10404369013426501148682) (lf 1135014319756378152) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12685107357) (lf 8043699236229295472668) (lf 12685107357) (lf 12685107357)) (node (lf 14564384981) (lf 111061479604298) (lf 14564384981) (lf 14564384981)) (node (lf 1144052860663316666) (lf 7231871359099246788634) (lf 1144052860663316666) (lf 1144052860663316666)))) (node (node (node (lf 1122313) (lf 3424537) (lf 130849266352178) (lf 1122313)) (node (lf 12081004712) (lf 9298113855443775946768) (lf 12081004712) (lf 12081004712)) (node (lf 1468220762757849094) (lf 9371729708147047514152) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 778273) (lf 5682263784414951669772) (lf 778273) (lf 778273))) (node (node (lf 43433863667727) (lf 3293511) (lf 43433863667727) (lf 43433863667727)) (node (lf 97318524477583) (lf 7600869289869380583448) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306960629963) (lf 7379535399074901999670) (lf 130306960629963) (lf 130306960629963)) (node (lf 1941613) (lf 8559964868217642598414) (lf 1941613) (lf 1941613))) (node (node (lf 10256632915856673923078) (lf 3187075) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1515577) (lf 8855148809891132719132) (lf 1515577) (lf 1515577)) (node (lf 14027399313) (lf 1157532865769537548) (lf 14027399313) (lf 14027399313)) (node (lf 9445818464107209818288) (lf 81371779710996) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 6862900449933387776138) (lf 918844288233209928) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8523341871) (lf 9371927859933582409756) (lf 8523341871) (lf 8523341871)) (node (lf 67626072694859) (lf 630578720125583368) (lf 67626072694859) (lf 67626072694859)) (node (lf 115457138711704186634616894) (lf 882790194863439898) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 110512261177481) (lf 3211559) (lf 1062957271447388228) (lf 110512261177481)) (node (lf 100067236446375) (lf 6346391613663047041048) (lf 100067236446375) (lf 100067236446375)) (node (lf 114912455614661) (lf 8043618178033072422952) (lf 114912455614661) (lf 114912455614661)) (node (lf 2105565) (lf 693631313932140556) (lf 2105565) (lf 2105565))) (node (node (lf 44531361898505) (lf 3195219) (lf 44531361898505) (lf 44531361898505)) (node (lf 7583703087) (lf 7527109335172172431384) (lf 7583703087) (lf 7583703087)) (node (lf 1695823) (lf 9150485882748046737466) (lf 1695823) (lf 1695823)) (node (lf 1135039063399416012) (lf 1062927584633176078) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 963870386419859607) (lf 878285499884830736) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16711622837) (lf 9297933718055750565916) (lf 16711622837) (lf 16711622837)) (node (lf 14564368533) (lf 1157532866306408468) (lf 14564368533) (lf 14564368533)) (node (lf 138555109834932) (lf 81371779973140) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 85837127663781805736230924) (lf 981901280086278228) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 499761) (lf 9150341752166807830558) (lf 499761) (lf 499761)) (node (lf 1126021967399051418) (lf 666607519560531976) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 2105593) (lf 91264968441894) (lf 2105593) (lf 2105593)))) (node (node (node (lf 5033385995) (lf 3457325) (lf 1071965570885075014) (lf 5033385995)) (node (lf 15637815465) (lf 6420223625954293252120) (lf 15637815465) (lf 15637815465)) (node (lf 8560262142083443769480) (lf 9298113868637915480104) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15503777959) (lf 7453367388276404027404) (lf 15503777959) (lf 15503777959))) (node (node (lf 7674638256168252833928) (lf 3490145) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3691421747) (lf 7600977376260437671960) (lf 3691421747) (lf 3691421747)) (node (lf 131405532717255) (lf 9150548940839411433544) (lf 131405532717255) (lf 131405532717255)) (node (lf 140203907735783) (lf 78073245089806) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7969822190145161576596) (lf 927848735823216664) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 137451705696443) (lf 7379535384781250838556) (lf 137451705696443) (lf 137451705696443)) (node (lf 122060287959238) (lf 88521021767706) (lf 122060287959238) (lf 122060287959238)) (node (lf 1153058409375531192) (lf 1071939182068645910) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 34636696870927) (lf 6198808649475800924176) (lf 34636696870927) (lf 34636696870927)) (node (lf 1515697) (lf 7527109338470707314718) (lf 1515697) (lf 1515697)) (node (lf 14832853197) (lf 747672310437429256) (lf 14832853197) (lf 14832853197)) (node (lf 3482023) (lf 909818392113397798) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 4630618117) (lf 3457297) (lf 1062958370958917682) (lf 4630618117)) (node (lf 8191210140627843104910) (lf 8855220860888101011472) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 954875284611965122) (lf 9298122870339612098590) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14967070935) (lf 1062924286098554888) (lf 14967070935) (lf 14967070935))) (node (node (lf 95118293082253) (lf 3506497) (lf 1126027458379694184) (lf 95118293082253)) (node (lf 15906218125) (lf 7379481339386699038744) (lf 15906218125) (lf 15906218125)) (node (lf 59928551710789) (lf 9150485876150976970798) (lf 59928551710789) (lf 59928551710789)) (node (lf 1117024664621465800) (lf 666610815679496206) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 117110136348821) (lf 3457393) (lf 117110136348821) (lf 117110136348821)) (node (lf 34638307581975) (lf 6198817663272125448220) (lf 34638307581975) (lf 34638307581975)) (node (lf 5436448785) (lf 1125988426656464904) (lf 5436448785) (lf 5436448785)) (node (lf 62129856946281) (lf 8781343814799604269076) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 120407194837147) (lf 981891932828155950) (lf 120407194837147) (lf 120407194837147)) (node (lf 12684992669) (lf 8855364982673246896156) (lf 12684992669) (lf 12684992669)) (node (lf 14564368585) (lf 10805493842) (lf 14564368585) (lf 14564368585)) (node (lf 14020102025499227553884) (lf 8560036932408750424090) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 13745036271621) (lf 3195163) (lf 1071984262045827122) (lf 13745036271621)) (node (lf 1474732) (lf 6198808653873847435288) (lf 1474732) (lf 1474732)) (node (lf 963883583378350274) (lf 7896017203845363302440) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1056857) (lf 7453151215494289850380) (lf 1056857) (lf 1056857))) (node (node (lf 96217938927759) (lf 3162443) (lf 96217938927759) (lf 96217938927759)) (node (lf 131404458746023) (lf 6863008534118911098904) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912724033677) (lf 8043681236124437119030) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792233005) (lf 7305604285601620901902) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 100615582834835) (lf 3416479) (lf 100615582834835) (lf 100615582834835)) (node (lf 8120639543) (lf 6420223628153316507676) (lf 8120639543) (lf 8120639543)) (node (lf 6107603027) (lf 747686058359308302) (lf 6107603027) (lf 6107603027)) (node (lf 974931) (lf 8781532965983954173972) (lf 974931) (lf 974931))) (node (node (lf 8043618171440365453450) (lf 981894683016511560) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819325087) (lf 6346436652957855711262) (lf 12819325087) (lf 12819325087)) (node (lf 104576584825608357357961290) (lf 639585917232857096) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140204578824383) (lf 8560181047596826542106) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 109962438246537) (lf 3326247) (lf 1062957272118689860) (lf 109962438246537)) (node (lf 126456052433063) (lf 6862900447727854010392) (lf 126456052433063) (lf 126456052433063)) (node (lf 128107668906183) (lf 7896107275837910876200) (lf 128107668906183) (lf 128107668906183)) (node (lf 1777825) (lf 747674509460684812) (lf 1777825) (lf 1777825))) (node (node (lf 82209907429036952849072140) (lf 3375445) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 7583703057) (lf 9150422813661565763608) (lf 7583703057) (lf 7583703057)) (node (lf 52232104501263) (lf 8855419042361449857082) (lf 52232104501263) (lf 52232104501263)) (node (lf 1135039063399170220) (lf 882783597793673230) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 48929945329673) (lf 878301992559493136) (lf 48929945329673) (lf 48929945329673)) (node (lf 1531963) (lf 8043564128240474112028) (lf 1531963) (lf 1531963)) (node (lf 990910679573102740) (lf 1157554856539291668) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 8121147447) (lf 7231817313704694988822) (lf 8121147447) (lf 8121147447))) (node (node (lf 103914386186381) (lf 1144031966183538774) (lf 103914386186381) (lf 103914386186381)) (node (lf 401441) (lf 8043555122140730982430) (lf 401441) (lf 401441)) (node (lf 1810525) (lf 7305586267904576503816) (lf 1810525) (lf 1810525)) (node (lf 3195139) (lf 1125991174495420454) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13624254603) (lf 3195187) (lf 111058593923146) (lf 13624254603)) (node (lf 8560118009301034123400) (lf 7379454317788934766616) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 50032947060747) (lf 9371909852132142661672) (lf 50032947060747) (lf 50032947060747)) (node (lf 66528037642281) (lf 891789697536802828) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 84672462880915) (lf 3211625) (lf 84672462880915) (lf 84672462880915)) (node (lf 11363464596172608782356) (lf 8043708241229526974488) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 131405532717199) (lf 8855392031758801862734) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203907735727) (lf 6124994653782087483412) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 32437673631771) (lf 878304192388087836) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094124085) (lf 8043618171436002656284) (lf 4094124085) (lf 4094124085)) (node (lf 999917878962077846) (lf 1125991177113255974) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 69827377979451) (lf 891795195094941718) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 52228882882575) (lf 7822122127965194256400) (lf 52228882882575) (lf 52228882882575)) (node (lf 9445588753034933305504) (lf 8855274911780210950174) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16980353237) (lf 74772294025224) (lf 16980353237) (lf 16980353237)) (node (lf 3178761) (lf 1071947978161930278) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 90117) (lf 3195149) (lf 891820483057057842) (lf 90117)) (node (lf 122606218076311) (lf 6862900443329807499280) (lf 122606218076311) (lf 122606218076311)) (node (lf 46734412161093) (lf 7600959365160463040542) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826911) (lf 1125974681821003784) (lf 1826911) (lf 1826911))) (node (node (lf 1155085) (lf 3359031) (lf 1071967769908330570) (lf 1155085)) (node (lf 163831125213194) (lf 8043537104443686584344) (lf 163831125213194) (lf 163831125213194)) (node (lf 120410416455883) (lf 8043618180232095678508) (lf 120410416455883) (lf 120410416455883)) (node (lf 1621361843598065704) (lf 1044912086343893004) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 10182981046451145187332) (lf 3195245) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12685058197) (lf 7896161310237346398232) (lf 12685058197) (lf 12685058197)) (node (lf 8781650092566125297862) (lf 9372081014206750490710) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773452495) (lf 8559964871516177481748) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 32437673615371) (lf 878294296917508126) (lf 32437673615371) (lf 32437673615371)) (node (lf 4094074909) (lf 7600959364060951412764) (lf 4094074909) (lf 4094074909)) (node (lf 8120901719) (lf 127554154201138) (lf 8120901719) (lf 8120901719)) (node (lf 140204713140443) (lf 1062931982679949334) (lf 140204713140443) (lf 140204713140443)))) (node (node (node (lf 4764803079) (lf 3293461) (lf 1044946171204288562) (lf 4764803079)) (node (lf 270361) (lf 7822320286348798918672) (lf 270361) (lf 270361)) (node (lf 47834058006599) (lf 9298239963929923944478) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587351) (lf 1071931486024613896) (lf 17114587351) (lf 17114587351))) (node (node (lf 918828891648401546) (lf 3227973) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4228243495) (lf 8043564126041450856472) (lf 4228243495) (lf 4228243495)) (node (lf 100344827939109294114897932) (lf 9298122879135705120814) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040960235) (lf 5682272792713718054926) (lf 16040960235) (lf 16040960235))) (node (node (lf 954862087519273109) (lf 3252619) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 105015642742935) (lf 6862900449926877265948) (lf 105015642742935) (lf 105015642742935)) (node (lf 14027448521) (lf 725164211797442572) (lf 14027448521) (lf 14027448521)) (node (lf 132507192107217) (lf 882786895388885012) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 120409073885339) (lf 1135014320695902262) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228341807) (lf 9371900838335818137628) (lf 4228341807) (lf 4228341807)) (node (lf 16711884953) (lf 130852689199214) (lf 16711884953) (lf 16711884953)) (node (lf 16980599021) (lf 909811792090644506) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 40133852274697) (lf 3440925) (lf 130849803452466) (lf 40133852274697)) (node (lf 1324083581899038726) (lf 7379400274593406222360) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 57729259987013) (lf 8043600163634562908200) (lf 57729259987013) (lf 57729259987013)) (node (lf 1827037) (lf 7231799293808627335180) (lf 1827037) (lf 1827037))) (node (node (lf 927828394321764490) (lf 3342667) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 1071953480082833550) (lf 7896026202248525037592) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 130306960629901) (lf 9298113876334496874550) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057873101) (lf 747675608972312590) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 100615985488019) (lf 3359103) (lf 100615985488019) (lf 100615985488019)) (node (lf 8120639513) (lf 7822176177757792567324) (lf 8120639513) (lf 8120639513)) (node (lf 51132995510293) (lf 1125988427059118094) (lf 51132995510293) (lf 51132995510293)) (node (lf 1666398940255895602) (lf 909808494092828692) (lf 1666398940255895602) (lf 1666398940255895602))) (node (node (lf 51129237069845) (lf 1135019269370642508) (lf 51129237069845) (lf 51129237069845)) (node (lf 12819226783) (lf 7379454321087469649950) (lf 12819226783) (lf 12819226783)) (node (lf 138003542139035) (lf 8781289765007005958152) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105473) (lf 1071941381092163610) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1812045835) (lf 3195179) (lf 1044943972181098566) (lf 1812045835)) (node (lf 11879653543) (lf 7895918115857467949080) (lf 11879653543) (lf 11879653543)) (node (lf 119310502109321) (lf 7822347321140702724136) (lf 119310502109321) (lf 119310502109321)) (node (lf 1925315) (lf 76971317280780) (lf 1925315) (lf 1925315))) (node (node (lf 114908697059469) (lf 3359067) (lf 114908697059469) (lf 114908697059469)) (node (lf 11879686313) (lf 7822320290746845429784) (lf 11879686313) (lf 11879686313)) (node (lf 100949364644900102929432590) (lf 8855365006862502707272) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826438094895) (lf 891790799464349710) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 101715094462613) (lf 981891930814890000) (lf 101715094462613) (lf 101715094462613)) (node (lf 3959840795) (lf 6863008536317934354460) (lf 3959840795) (lf 3959840795)) (node (lf 65426781003847) (lf 88521021210650) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986667575) (lf 747680009434742806) (lf 7986667575) (lf 7986667575))) (node (node (lf 8117414157133615939732) (lf 7379382255796850196496) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564849) (lf 7379508364282998194206) (lf 1564849) (lf 1564849)) (node (lf 6241820749) (lf 693629112761401352) (lf 6241820749) (lf 6241820749)) (node (lf 3285391) (lf 9224254833649393369126) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597579) (lf 3162383) (lf 1062957271447273522) (lf 1597579)) (node (lf 105014031999119) (lf 6862945479326081286160) (lf 105014031999119) (lf 105014031999119)) (node (lf 1459212463857270853) (lf 8855337962174994251806) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376087583) (lf 8781532959386884407304) (lf 6376087583) (lf 6376087583))) (node (node (lf 81000834017446539126980612) (lf 3473723) (lf 1126027458379579474) (lf 81000834017446539126980612)) (node (lf 7315234829) (lf 9371702677753190219800) (lf 7315234829) (lf 7315234829)) (node (lf 120410416439435) (lf 8043618181331607306286) (lf 120410416439435) (lf 120410416439435)) (node (lf 136904835915977) (lf 1125976880844521484) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 117108257235091) (lf 3211631) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772796951) (lf 8855401009271242670104) (lf 31339772796951) (lf 31339772796951)) (node (lf 8781650092566125265038) (lf 88520619204628) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9372026984762366017742) (lf 693635709831168020) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10404224882845128286218) (lf 981891931754414110) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 8389107741) (lf 8855337961075482624028) (lf 8389107741) (lf 8389107741)) (node (lf 5973385241) (lf 909834885526011972) (lf 5973385241) (lf 5973385241)) (node (lf 138004481663163) (lf 1071939182606008342) (lf 138004481663163) (lf 138004481663163)))) (node (node (node (lf 2617434119) (lf 3277079) (lf 1126010965704917042) (lf 2617434119)) (node (lf 1319065) (lf 9298059812248247402512) (lf 1319065) (lf 1319065)) (node (lf 12027664488512367419398) (lf 7822203205952626606120) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 17114587295) (lf 639588118403596300) (lf 17114587295) (lf 17114587295))) (node (node (lf 25840603766799) (lf 3162439) (lf 25840603766799) (lf 25840603766799)) (node (lf 7449468943) (lf 9371729699350954491928) (lf 7449468943) (lf 7449468943)) (node (lf 121509793849541) (lf 7822320306140008218676) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040943819) (lf 7305586271203111387150) (lf 16040943819) (lf 16040943819))) (node (node (lf 47830836387863) (lf 3449251) (lf 47830836387863) (lf 47830836387863)) (node (lf 101167352037526) (lf 7822131141761518780444) (lf 101167352037526) (lf 101167352037526)) (node (lf 16174948557) (lf 76974471397388) (lf 16174948557) (lf 16174948557)) (node (lf 132507057856689) (lf 1044916484390141972) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 120409073901723) (lf 963877535123947578) (lf 120409073901723) (lf 120409073901723)) (node (lf 4228309023) (lf 8855419025868775440412) (lf 4228309023) (lf 4228309023)) (node (lf 51133398212635) (lf 5534653800828964536328) (lf 51133398212635) (lf 51133398212635)) (node (lf 2089087) (lf 84670314594330) (lf 2089087) (lf 2089087)))) (node (node (node (lf 79791760605869319544422404) (lf 3490079) (lf 891820483862380612) (lf 79791760605869319544422404)) (node (lf 127005338443943) (lf 8043483061248158040088) (lf 127005338443943) (lf 127005338443943)) (node (lf 57730333745221) (lf 7379535391378320605224) (lf 57730333745221) (lf 57730333745221)) (node (lf 1826977) (lf 6125012663782550487052) (lf 1826977) (lf 1826977))) (node (node (lf 1187857) (lf 3490125) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 9297978751853001097240) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132620) (lf 7822320309438543102010) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104396091565) (lf 909805195020877838) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 819742003801809042) (lf 3473791) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 16711622839) (lf 9371702679952213475356) (lf 16711622839) (lf 16711622839)) (node (lf 12544200349672429617172) (lf 88520618557460) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16980287669) (lf 1044916484390404116) (lf 16980287669) (lf 16980287669))) (node (node (lf 85837127537679366701088780) (lf 1117005970372755534) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516145) (lf 7895963155152276619294) (lf 516145) (lf 516145)) (node (lf 138003407790235) (lf 7231790284410349322248) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056881) (lf 882796790993535014) (lf 1056881) (lf 1056881)))) (node (node (node (lf 122891) (lf 3326251) (lf 1126008766681727046) (lf 122891)) (node (lf 97318121824393) (lf 9297870665461944008728) (lf 97318121824393) (lf 97318121824393)) (node (lf 7969930299079227113608) (lf 9371873823335123632168) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257831) (lf 76973733199884) (lf 15638257831) (lf 15638257831))) (node (node (lf 7674566190327676371080) (lf 3408225) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16174686377) (lf 9150485864056349065240) (lf 16174686377) (lf 16174686377)) (node (lf 114912858267791) (lf 9150539933640156676168) (lf 114912858267791) (lf 114912858267791)) (node (lf 1648386740299874350) (lf 1044913185855520782) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 119307280490633) (lf 878297595049787416) (lf 119307280490633) (lf 119307280490633)) (node (lf 138001394393243) (lf 8043600157037493141532) (lf 138001394393243) (lf 138001394393243)) (node (lf 65426780905495) (lf 1157532866709061658) (lf 65426780905495) (lf 65426780905495)) (node (lf 113643749955258445145505848) (lf 82468875419670) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 17044242358287) (lf 7895891089861657165840) (lf 17044242358287) (lf 17044242358287)) (node (lf 1548465) (lf 8043600158137004769310) (lf 1548465) (lf 1548465)) (node (lf 6241755165) (lf 8559982879317617229832) (lf 6241755165) (lf 6241755165)) (node (lf 3350935) (lf 891803993603883046) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1409359877) (lf 3375377) (lf 909835981346619442) (lf 1409359877)) (node (lf 7010483411371519295630) (lf 8855193839290336739344) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1459212463857246212) (lf 8043708244528061857822) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 8523604047) (lf 8781559980984648679432) (lf 8523604047) (lf 8523604047))) (node (node (lf 95118293049483) (lf 3408193) (lf 137447141720146) (lf 95118293049483)) (node (lf 130304007577741) (lf 6641611576436974796824) (lf 130304007577741) (lf 130304007577741)) (node (lf 8634058123378647646346) (lf 7896107279136445759534) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136905372803241) (lf 5534689832924518449166) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 99516339658901) (lf 3342703) (lf 99516339658901) (lf 99516339658901)) (node (lf 30239992635415) (lf 9298239960631389061144) (lf 30239992635415) (lf 30239992635415)) (node (lf 5436465225) (lf 88519813513224) (lf 5436465225) (lf 5436465225)) (node (lf 9372026984762097385646) (lf 693635711978651668) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 87421711769747) (lf 900827139535339566) (lf 87421711769747) (lf 87421711769747)) (node (lf 12685058221) (lf 9298077833243826683932) (lf 12685058221) (lf 12685058221)) (node (lf 14564384969) (lf 1044946175029739594) (lf 14564384969) (lf 14564384969)) (node (lf 1135045110511911098) (lf 7305658335394219212826) (lf 1135045110511911098) (lf 1135045110511911098)))) (node (node (node (lf 13745036271623) (lf 3473689) (lf 7919517746) (lf 13745036271623)) (node (lf 12081004712) (lf 9298122862643030704144) (lf 12081004712) (lf 12081004712)) (node (lf 118211393167559) (lf 7379508369780556333096) (lf 118211393167559) (lf 118211393167559)) (node (lf 761945) (lf 6124985642184786214924) (lf 761945) (lf 761945))) (node (node (lf 81605370723237347941498886) (lf 3342663) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131403519221927) (lf 7896017195049270280216) (lf 131403519221927) (lf 131403519221927)) (node (lf 121509793849485) (lf 8043618185729653817398) (lf 121509793849485) (lf 121509793849485)) (node (lf 68727060930637) (lf 8707538820807587446798) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10256777031044749778950) (lf 3219847) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 3825655861) (lf 9150296715071022415900) (lf 3825655861) (lf 3825655861)) (node (lf 16174948497) (lf 88520081948684) (lf 16174948497) (lf 16174948497)) (node (lf 9445818464106941382832) (lf 1125981278890770452) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 8043492070650799079562) (lf 927851487487967304) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8523341855) (lf 9298239962830412316700) (lf 8523341855) (lf 8523341855)) (node (lf 50033349713947) (lf 8707493781512778776584) (lf 50033349713947) (lf 50033349713947)) (node (lf 115457138711704186097745982) (lf 882790197279359002) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 110512261243017) (lf 3227943) (lf 1071964470836346948) (lf 110512261243017)) (node (lf 1035927981531660455) (lf 6420178589958019465240) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 119310502125765) (lf 7527172394363048755240) (lf 119310502125765) (lf 119310502125765)) (node (lf 1810593) (lf 747674507313201164) (lf 1810593) (lf 1810593))) (node (node (lf 26939175837705) (lf 3227987) (lf 26939175837705) (lf 26939175837705)) (node (lf 3288702993) (lf 7600896311467144855576) (lf 3288702993) (lf 3288702993)) (node (lf 61028197556295) (lf 8043699252721969889338) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135039063399415980) (lf 1071934784022134798) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 963870386419851410) (lf 878287698908119056) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12416524441) (lf 6862972507520915324956) (lf 12416524441) (lf 12416524441)) (node (lf 14832804037) (lf 909815645347594260) (lf 14832804037) (lf 14832804037)) (node (lf 16644735156) (lf 1125981278891032596) (lf 16644735156) (lf 16644735156))) (node (node (lf 86322065875085) (lf 1135023667417153620) (lf 86322065875085) (lf 86322065875085)) (node (lf 1056829) (lf 9297915704756752678942) (lf 1056829) (lf 1056829)) (node (lf 9224371956933029609626) (lf 5682272789415183171592) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105585) (lf 1044926379994791974) (lf 2105585) (lf 2105585)))) (node (node (node (lf 614411) (lf 3506477) (lf 1044946171204354122) (lf 614411)) (node (lf 12416524425) (lf 6641584554839210524696) (lf 12416524425) (lf 12416524425)) (node (lf 8560262142083443753096) (lf 9371900844932887904296) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1071984270166769830) (lf 882782498282045452) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 10134659219) (lf 3514795) (lf 10134659219) (lf 10134659219)) (node (lf 3959873587) (lf 8043699234030272217112) (lf 3959873587) (lf 3959873587)) (node (lf 113813078204559) (lf 9298239987019668127816) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192058063) (lf 8781695092272004923406) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7969822190145161576584) (lf 963877532842246168) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1126004373065261210) (lf 7527109337371195686940) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 999917878962077846) (lf 141297579900954) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 2056315) (lf 82471291338774) (lf 2056315) (lf 2056315))) (node (node (lf 52228882915343) (lf 6862891436130552741904) (lf 52228882915343) (lf 52228882915343)) (node (lf 1515681) (lf 7600896314765679738910) (lf 1515681) (lf 1515681)) (node (lf 16980353243) (lf 882780298319118344) (lf 16980353243) (lf 16980353243)) (node (lf 3514795) (lf 9224281855247157641254) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 4630683653) (lf 3490065) (lf 1071965570347876402) (lf 4630683653)) (node (lf 8191210140627843072142) (lf 9297942718657935556624) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 112163609419970) (lf 8855419026968287068190) (lf 112163609419970) (lf 112163609419970)) (node (lf 14967070927) (lf 1071931485487513608) (lf 14967070927) (lf 14967070927))) (node (node (lf 112711552868493) (lf 3522881) (lf 1071986461606002796) (lf 112711552868493)) (node (lf 130304812884109) (lf 7527055291976643887128) (lf 130304812884109) (lf 130304812884109)) (node (lf 42336231399437) (lf 9298059828740921819182) (lf 42336231399437) (lf 42336231399437)) (node (lf 1117024664621465768) (lf 8559955861018387841038) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 810733705035423890) (lf 3482023) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 65425170161687) (lf 6346391615862070296604) (lf 65425170161687) (lf 65425170161687)) (node (lf 7583965257) (lf 725157614727577612) (lf 7583965257) (lf 7583965257)) (node (lf 111225898279995991998988336) (lf 747678905359712276) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 102814874558611) (lf 1135014320159031342) (lf 102814874558611) (lf 102814874558611)) (node (lf 16980091053) (lf 7896161312436369653788) (lf 16980091053) (lf 16980091053)) (node (lf 16711885013) (lf 17247944786) (lf 16711885013) (lf 16711885013)) (node (lf 14020102025499227553852) (lf 8707610884998695272474) (lf 14020102025499227553852) (lf 14020102025499227553852)))) (node (node (node (lf 22541129293829) (lf 3244315) (lf 127551268519986) (lf 22541129293829)) (node (lf 1368103) (lf 6420169582758764707864) (lf 1368103) (lf 1368103)) (node (lf 1035941177416278210) (lf 8043591156435308150824) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 729121) (lf 666609716167868428) (lf 729121) (lf 729121))) (node (node (lf 113810124972175) (lf 3195211) (lf 113810124972175) (lf 113810124972175)) (node (lf 131403384938639) (lf 7379517368183718068248) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323533) (lf 9150485880549023481910) (lf 130306155323533) (lf 130306155323533)) (node (lf 1639378441600868428) (lf 693632413443768334) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 118207768879251) (lf 3441021) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825639449) (lf 6715371533333206204444) (lf 3825639449) (lf 3825639449)) (node (lf 6107619411) (lf 891801246435426318) (lf 6107619411) (lf 6107619411)) (node (lf 974899) (lf 882786898744475668) (lf 974899) (lf 974899))) (node (node (lf 8043618172539877081226) (lf 1135017070347386952) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 17114325179) (lf 6420223629252828135454) (lf 17114325179) (lf 17114325179)) (node (lf 104576584825608357357961242) (lf 7231763262812585050120) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140204578693311) (lf 909811792627712026) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 109962438312073) (lf 3424553) (lf 1071964471373447236) (lf 109962438312073)) (node (lf 1384489) (lf 7379409281792660979736) (lf 1384489) (lf 1384489)) (node (lf 119310502125705) (lf 8043681228427855724584) (lf 119310502125705) (lf 119310502125705)) (node (lf 1712289) (lf 747674511876603916) (lf 1712289) (lf 1712289))) (node (node (lf 82209907429036952849072136) (lf 3391829) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 11879702701) (lf 9297996766251510611992) (lf 11879702701) (lf 11879702701)) (node (lf 61028197523471) (lf 9150566947541339553850) (lf 61028197523471) (lf 61028197523471)) (node (lf 1957999) (lf 8560172033800502018062) (lf 1957999) (lf 1957999))) (node (node (lf 84628054252200188107210772) (lf 900827137522073616) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 33539064487963) (lf 8855220867485170778140) (lf 33539064487963) (lf 33539064487963)) (node (lf 1761367) (lf 141297177247764) (lf 1761367) (lf 1761367)) (node (lf 69827109511255) (lf 693636811490279446) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 121506572230797) (lf 1144052856904466556) (lf 121506572230797) (lf 121506572230797)) (node (lf 1056817) (lf 6862972508620426952734) (lf 1056817) (lf 1056817)) (node (lf 6241869909) (lf 675614716399370248) (lf 6241869909) (lf 6241869909)) (node (lf 3219847) (lf 7453367402570055188518) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10403045515) (lf 3277107) (lf 1126010965704982602) (lf 10403045515)) (node (lf 3959808045) (lf 7527028270378879615000) (lf 3959808045) (lf 3959808045)) (node (lf 1486237360290627659) (lf 9298239969427482083368) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 62129453998121) (lf 891789699952721932) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1220629) (lf 3228009) (lf 1220629) (lf 1220629)) (node (lf 1387141674136125460) (lf 8855364980474223640600) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 131406606491847) (lf 9298239990318203011150) (lf 131406606491847) (lf 131406606491847)) (node (lf 132507191861423) (lf 675621311321653268) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 50029859676187) (lf 900827138327379996) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094124077) (lf 8855274910680699322396) (lf 4094124077) (lf 4094124077)) (node (lf 122060220711062) (lf 111061479538738) (lf 122060220711062) (lf 122060220711062)) (node (lf 68727731871803) (lf 8560181045397803286550) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 86441664369572614550798358) (lf 8043483056850111528976) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1614019) (lf 9150422816960100646942) (lf 1614019) (lf 1614019)) (node (lf 14832803997) (lf 1044909887320375304) (lf 14832803997) (lf 14832803997)) (node (lf 3211529) (lf 91267384623142) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 90119) (lf 3244301) (lf 909834881834975282) (lf 90119)) (node (lf 105014032031887) (lf 7379409277394614468624) (lf 105014032031887) (lf 105014032031887)) (node (lf 42336097181701) (lf 7822320294045380313118) (lf 42336097181701) (lf 42336097181701)) (node (lf 6376087639) (lf 7305793433487435923464) (lf 6376087639) (lf 6376087639))) (node (node (lf 24740957921293) (lf 3522871) (lf 1062977062656868434) (lf 24740957921293)) (node (lf 163831125229578) (lf 8855193843688383250456) (lf 163831125229578) (lf 163831125229578)) (node (lf 129206509478091) (lf 7379508373079091216430) (lf 129206509478091) (lf 129206509478091)) (node (lf 136905372803303) (lf 1062926485121810444) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10182981059645284720644) (lf 3244397) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1548469) (lf 8855392002071987912728) (lf 1548469) (lf 1548469)) (node (lf 8191291231262545068174) (lf 9372081028500401651824) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773452463) (lf 8707538824106122330132) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 50029859659787) (lf 878304192522305566) (lf 50029859659787) (lf 50029859659787)) (node (lf 8389107765) (lf 7822320292945868685340) (lf 8389107765) (lf 8389107765)) (node (lf 5973401625) (lf 10805493810) (lf 5973401625) (lf 5973401625)) (node (lf 139105067163867) (lf 1071939182068908054) (lf 139105067163867) (lf 139105067163867)))) (node (node (node (lf 1543626759) (lf 3326229) (lf 1062960569982206002) (lf 1543626759)) (node (lf 270353) (lf 7896107262643771342864) (lf 270353) (lf 270353)) (node (lf 43435608825863) (lf 6641611585233067819048) (lf 43435608825863) (lf 43435608825863)) (node (lf 14967038111) (lf 5534662810227242549260) (lf 14967038111) (lf 14967038111))) (node (node (lf 918828892453707914) (lf 3260741) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3154436111) (lf 8855220865286147522584) (lf 3154436111) (lf 3154436111)) (node (lf 114912724082885) (lf 9298239972726016966702) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846266603) (lf 6124994650483552600078) (lf 16846266603) (lf 16846266603))) (node (node (lf 1237015) (lf 3375481) (lf 1237015) (lf 1237015)) (node (lf 855785096552431766) (lf 7379409283991684235292) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 16174948559) (lf 693631317086257164) (lf 16174948559) (lf 16174948559)) (node (lf 132507192107185) (lf 891794094777843732) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 102815008776339) (lf 900827140340645946) (lf 102815008776339) (lf 102815008776339)) (node (lf 4228341791) (lf 8043744272225569259548) (lf 4228341791) (lf 4228341791)) (node (lf 1794139) (lf 1126030759531855982) (lf 1794139) (lf 1794139)) (node (lf 16980599005) (lf 84667898675226) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 40134926016521) (lf 3473693) (lf 1126030756914511922) (lf 40134926016521)) (node (lf 1324087979945549830) (lf 7600761203478323494936) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 40136939708425) (lf 8855256902879259574312) (lf 40136939708425) (lf 40136939708425)) (node (lf 1827033) (lf 7453160222693544607756) (lf 1827033) (lf 1827033))) (node (node (lf 927837190414786698) (lf 3375437) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1071961176731410574) (lf 8043600154838469885976) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8707854109071898132676) (lf 8855401025763917086774) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132507057873069) (lf 747675611388231694) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 118208171532435) (lf 3383707) (lf 118208171532435) (lf 118208171532435)) (node (lf 12416639157) (lf 7895963154052764991516) (lf 12416639157) (lf 12416639157)) (node (lf 102762089264516544363790356) (lf 725164212334313492) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16980582613) (lf 8707773011286746021908) (lf 16980582613) (lf 16980582613))) (node (node (lf 33537051025421) (lf 954876383787122766) (lf 33537051025421) (lf 33537051025421)) (node (lf 17114325167) (lf 7527028273677414498334) (lf 17114325167) (lf 17114325167)) (node (lf 138003676356811) (lf 639585921796259848) (lf 138003676356811) (lf 138003676356811)) (node (lf 1056895) (lf 84670314856474) (lf 1056895) (lf 1056895)))) (node (node (node (lf 106507) (lf 3244331) (lf 1062958370959016006) (lf 106507)) (node (lf 12416524455) (lf 8043492068447412797464) (lf 12416524455) (lf 12416524455)) (node (lf 128106595131529) (lf 7896134297435675148328) (lf 128106595131529) (lf 128106595131529)) (node (lf 15705358530) (lf 1044912086343630860) (lf 15705358530) (lf 15705358530))) (node (node (lf 97316511015049) (lf 3490139) (lf 97316511015049) (lf 97316511015049)) (node (lf 11879686289) (lf 7896107267041817853976) (lf 11879686289) (lf 11879686289)) (node (lf 114912858300615) (lf 9298086864632337252424) (lf 114912858300615) (lf 114912858300615)) (node (lf 1648386740367253582) (lf 909805195557945358) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 119307280507029) (lf 1135014318145765392) (lf 119307280507029) (lf 119307280507029)) (node (lf 8254873651) (lf 7600878299267658596380) (lf 8254873651) (lf 8254873651)) (node (lf 47834326425623) (lf 84671052791834) (lf 47834326425623) (lf 47834326425623)) (node (lf 69826975031351) (lf 882787994900512790) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8117414157133615939724) (lf 7526956208386795044880) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564833) (lf 8043591150937750011934) (lf 1564833) (lf 1564833)) (node (lf 8389369941) (lf 7231817306008113594376) (lf 8389369941) (lf 8389369941)) (node (lf 3293443) (lf 7453376409769309945894) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1597587) (lf 3211535) (lf 1071964470836232242) (lf 1597587)) (node (lf 122606218043535) (lf 7379454313390888255504) (lf 122606218043535) (lf 122606218043535)) (node (lf 11953868503918762827780) (lf 9150485867354883948574) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 6376054863) (lf 891787498513547272) (lf 6376054863) (lf 6376054863))) (node (node (lf 81000834017453136196747268) (lf 3506491) (lf 1071986461069115474) (lf 81000834017453136196747268)) (node (lf 11068532865974057410572) (lf 6420241640352802766872) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 8634058124478226456770) (lf 7527172397661583638574) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 136904835915945) (lf 8707908114877520871436) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 99516339626131) (lf 3244399) (lf 99516339626131) (lf 99516339626131)) (node (lf 31339772698647) (lf 9150548914451132366872) (lf 31339772698647) (lf 31339772698647)) (node (lf 8781650092016033906830) (lf 137449759055994) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9372026984762366017710) (lf 7231817312605183361044) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10404368998033204142090) (lf 878297596123529256) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12685107381) (lf 9298059818845317169180) (lf 12685107381) (lf 12685107381)) (node (lf 5973286937) (lf 1126007669787672644) (lf 5973286937) (lf 5973286937)) (node (lf 1144052860663447770) (lf 1125982378402955286) (lf 1144052860663447770) (lf 1144052860663447770)))) (node (node (node (lf 4764917767) (lf 3375385) (lf 127550328815666) (lf 4764917767)) (node (lf 1319057) (lf 9298086833846011674640) (lf 1319057) (lf 1319057)) (node (lf 1468216364308684806) (lf 9150368779262130241576) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 778333) (lf 639588120819515404) (lf 778333) (lf 778333))) (node (node (lf 43432789811215) (lf 3211591) (lf 43432789811215) (lf 43432789811215)) (node (lf 61026049777679) (lf 6715425574329711493144) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886871749) (lf 7896107282434980642868) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846250187) (lf 7453160223793056235534) (lf 16846250187) (lf 16846250187))) (node (node (lf 47832447000599) (lf 3506553) (lf 47832447000599) (lf 47832447000599)) (node (lf 855785096552431766) (lf 7895918118056491204636) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14027432081) (lf 141296639819788) (lf 14027432081) (lf 14027432081)) (node (lf 9445818464107210014928) (lf 1062930883168059412) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 120409073868947) (lf 981891933633462330) (lf 120409073868947) (lf 120409073868947)) (node (lf 8523341879) (lf 9150566931048665137180) (lf 8523341879) (lf 8523341879)) (node (lf 67626206978075) (lf 630578717978099720) (lf 67626206978075) (lf 67626206978075)) (node (lf 69827243729007) (lf 1125984577425653786) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 92919001391241) (lf 3522847) (lf 8781541999571487998020) (lf 92919001391241)) (node (lf 127005875314855) (lf 8855139800492854706200) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259970569) (lf 7822257249148155150376) (lf 57729259970569) (lf 57729259970569)) (node (lf 1810649) (lf 693631311784656908) (lf 1810649) (lf 1810649))) (node (node (lf 9346855575561) (lf 3359055) (lf 9346855575561) (lf 9346855575561)) (node (lf 3288719401) (lf 9371765728147973521432) (lf 3288719401) (lf 3288719401)) (node (lf 8707854107422429315212) (lf 7896107285733515526202) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057627309) (lf 78070828908558) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 963857191877664914) (lf 3506559) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12416622761) (lf 6862963500321660567580) (lf 12416622761) (lf 12416622761)) (node (lf 14564368581) (lf 141297176690708) (lf 14564368581) (lf 14564368581)) (node (lf 16913465556) (lf 1062930883168321556) (lf 16913465556) (lf 16913465556))) (node (node (lf 85837127663781805736280084) (lf 1144027568137027662) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516129) (lf 8043537107742221467678) (lf 516129) (lf 516129)) (node (lf 1126021967399051466) (lf 666607517144612872) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 2105599) (lf 891803990382493734) (lf 2105599) (lf 2105599)))) (node (node (node (lf 5033287691) (lf 3391789) (lf 8781695123058330501190) (lf 5033287691)) (node (lf 128105521160359) (lf 9371657641756916432920) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560226109437932765320) (lf 7896161319033439420456) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040911047) (lf 1125976880844259340) (lf 16040911047) (lf 16040911047))) (node (node (lf 7674638256168252850316) (lf 3440993) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16174686353) (lf 9298059816646293913624) (lf 16174686353) (lf 16174686353)) (node (lf 131405666967695) (lf 9298113886230101524552) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192090831) (lf 1062927584633438222) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 6789122479188201341064) (lf 878304192119652376) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 138001528610971) (lf 8855256896282189807644) (lf 138001528610971) (lf 138001528610971)) (node (lf 119311441649815) (lf 88521021472794) (lf 119311441649815) (lf 119311441649815)) (node (lf 13872528070709319761976) (lf 1044917583901769750) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 34636696870935) (lf 9297843639466133225488) (lf 34636696870935) (lf 34636696870935)) (node (lf 1548449) (lf 9297978755151535980574) (lf 1548449) (lf 1548449)) (node (lf 8389369885) (lf 747672308289945608) (lf 8389369885) (lf 8389369885)) (node (lf 3416479) (lf 909818389697478694) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 4630585349) (lf 3408145) (lf 108857154650162) (lf 4630585349)) (node (lf 8191075032088930599054) (lf 9297915697060171284496) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 117111747322053) (lf 8043735266125826129950) (lf 117111747322053) (lf 117111747322053)) (node (lf 6375989279) (lf 9224281838754483224584) (lf 6375989279) (lf 6375989279))) (node (node (lf 112710479093899) (lf 3440961) (lf 8781713156148537688168) (lf 112710479093899)) (node (lf 12684992653) (lf 6715398552731947221016) (lf 12684992653) (lf 12684992653)) (node (lf 8634058124478159274122) (lf 8043681231726390607918) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132506789159081) (lf 666610813532012558) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 117108525703317) (lf 3375473) (lf 117108525703317) (lf 117108525703317)) (node (lf 65424633258023) (lf 9372062965723380514840) (lf 65424633258023) (lf 65424633258023)) (node (lf 7583965263) (lf 1071945231127920648) (lf 7583965263) (lf 7583965263)) (node (lf 9372022478413690945710) (lf 8559982885914686996500) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 87421711769739) (lf 927848737299611694) (lf 87421711769739) (lf 87421711769739)) (node (lf 12685058205) (lf 7822347314543632957468) (lf 12685058205) (lf 12685058205)) (node (lf 16711885015) (lf 127554154201170) (lf 16711885015) (lf 16711885015)) (node (lf 1144052309766652090) (lf 7453232287984164061210) (lf 1144052309766652090) (lf 1144052309766652090)))) (node (node (node (lf 40133315338247) (lf 3490073) (lf 137447141425202) (lf 40133315338247)) (node (lf 1409192) (lf 9298239956233342550032) (lf 1409192) (lf 1409192)) (node (lf 127007486189767) (lf 7600869298665473605672) (lf 127007486189767) (lf 127007486189767)) (node (lf 761937) (lf 666609714020384780) (lf 761937) (lf 761937))) (node (node (lf 81605370723245044522893318) (lf 3490121) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 131403519221903) (lf 8043591147639215128600) (lf 131403519221903) (lf 131403519221903)) (node (lf 130305886871693) (lf 7822320307239519846454) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727060930605) (lf 8781325797102559870990) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10256777044238889312262) (lf 3375485) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 3825655849) (lf 9297870667660967264284) (lf 3825655849) (lf 3825655849)) (node (lf 50033618231379) (lf 141296640081932) (lf 50033618231379) (lf 50033618231379)) (node (lf 9445818463007429755056) (lf 7453367392674450538516) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 8043618172539944263826) (lf 954873085252239432) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 12819325111) (lf 9372026939125384740892) (lf 12819325111) (lf 12819325111)) (node (lf 67626072694811) (lf 630578722541502472) (lf 67626072694811) (lf 67626072694811)) (node (lf 115457138711701987074490430) (lf 9224254827052323602458) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 92369178460297) (lf 3260711) (lf 107760059039812) (lf 92369178460297)) (node (lf 126455515512999) (lf 6641539518842936737816) (lf 126455515512999) (lf 126455515512999)) (node (lf 128106595147973) (lf 7600959370658021179432) (lf 128106595147973) (lf 128106595147973)) (node (lf 1777873) (lf 7231871351402665394188) (lf 1777873) (lf 1777873))) (node (node (lf 44531361882121) (lf 3277139) (lf 44531361882121) (lf 44531361882121)) (node (lf 3288670225) (lf 7896044216647034552344) (lf 3288670225) (lf 3288670225)) (node (lf 43435743043599) (lf 8043708259921224646714) (lf 43435743043599) (lf 43435743043599)) (node (lf 1080994218401956012) (lf 78073244827662) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1253401) (lf 878288798419763216) (lf 1253401) (lf 1253401)) (node (lf 16711622825) (lf 7600842270470639566876) (lf 16711622825) (lf 16711622825)) (node (lf 121510330671253) (lf 1157536164841340948) (lf 121510330671253) (lf 121510330671253)) (node (lf 16913170612) (lf 1071938083094380564) (lf 16913170612) (lf 16913170612))) (node (node (lf 103914386186389) (lf 981902379597906006) (lf 103914386186389) (lf 103914386186389)) (node (lf 466993) (lf 6862963501421172195358) (lf 466993) (lf 466993)) (node (lf 1126020867820175514) (lf 675614714251886600) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3162371) (lf 1071947978161668134) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9597722763) (lf 3359023) (lf 1062960569982271562) (lf 9597722763)) (node (lf 15637881001) (lf 6715371531134182948888) (lf 15637881001) (lf 15637881001)) (node (lf 1663051) (lf 8855401018067335692328) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 882782500697964556) (lf 1908841) (lf 1908841))) (node (node (lf 10403094675) (lf 3539297) (lf 10403094675) (lf 10403094675)) (node (lf 1378133375436881971) (lf 7822347312344609701912) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 131406606491851) (lf 9372062992111659581512) (lf 131406606491851) (lf 131406606491851)) (node (lf 132507192058031) (lf 1071934784559497230) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7969822190145161560200) (lf 1135014318682636312) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 137451571470490) (lf 7600896313666168111132) (lf 137451571470490) (lf 137451571470490)) (node (lf 122060287959190) (lf 1125988427864424474) (lf 122060287959190) (lf 122060287959190)) (node (lf 8523849851) (lf 1125982378402398230) (lf 8523849851) (lf 8523849851))) (node (node (lf 52231030431771) (lf 7379400270195359711248) (lf 52231030431771) (lf 52231030431771)) (node (lf 2105529) (lf 7822257243650597011486) (lf 2105529) (lf 2105529)) (node (lf 14832853149) (lf 891787497708077064) (lf 14832853149) (lf 14832853149)) (node (lf 3547567) (lf 1044926379995054118) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1006706695) (lf 3522833) (lf 108859570569266) (lf 1006706695)) (node (lf 1318945) (lf 9297978747454954586128) (lf 1318945) (lf 1318945)) (node (lf 116561655931074) (lf 9150566932148176764958) (lf 116561655931074) (lf 116561655931074)) (node (lf 17114587355) (lf 74774710206472) (lf 17114587355) (lf 17114587355))) (node (node (lf 112711552966797) (lf 3547567) (lf 1126030756914577518) (lf 112711552966797)) (node (lf 1062952877965025420) (lf 7600842268271616311320) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 59928551710733) (lf 9298086850338686091310) (lf 59928551710733) (lf 59928551710733)) (node (lf 1080992019110232232) (lf 8707529813608332689422) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 954848893111279762) (lf 3506545) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 65424633159703) (lf 6420178592157042720796) (lf 65424633159703) (lf 65424633159703)) (node (lf 5436416017) (lf 725160913262510092) (lf 5436416017) (lf 5436416017)) (node (lf 111225898279995991730552880) (lf 7231871355800711905300) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 120407060603027) (lf 900827140072210486) (lf 120407060603027) (lf 120407060603027)) (node (lf 16980091037) (lf 8043735265026314502172) (lf 16980091037) (lf 16980091037)) (node (lf 14564368537) (lf 137449758998610) (lf 14564368537) (lf 14564368537)) (node (lf 14020102025499227422780) (lf 9224119719063502241818) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 40133315338245) (lf 3277083) (lf 1126027458379579442) (lf 40133315338245)) (node (lf 30239724216359) (lf 6641530511643681980440) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035945575462789314) (lf 7379517376979811090472) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1056849) (lf 8707529812508821061644) (lf 1056849) (lf 1056849))) (node (node (lf 96217938911371) (lf 3244363) (lf 96217938911371) (lf 96217938911371)) (node (lf 131404458745999) (lf 7527091320773662916632) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306960629957) (lf 7896134305132256542774) (lf 130306960629957) (lf 130306960629957)) (node (lf 1639378441600868396) (lf 8559982882616152113166) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 100615985504407) (lf 3473789) (lf 100615985504407) (lf 100615985504407)) (node (lf 8120639541) (lf 6862945485923151052828) (lf 8120639541) (lf 8120639541)) (node (lf 1522266157846528083) (lf 88520216166414) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1007699) (lf 9224254823753788719124) (lf 1007699) (lf 1007699))) (node (node (lf 1286173) (lf 927853686511222860) (lf 1286173) (lf 1286173)) (node (lf 12819292335) (lf 6641584558137745408030) (lf 12819292335) (lf 12819292335)) (node (lf 104576584825608357357895706) (lf 7305550239107557474312) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153061709118423230) (lf 909811795043631130) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 900812294652559497) (lf 3457321) (lf 909835981883523142) (lf 900812294652559497)) (node (lf 57727112241161) (lf 7526983234382605828120) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147913) (lf 8855337967672552390696) (lf 128106595147913) (lf 128106595147913)) (node (lf 9445732885817342951584) (lf 882782497342373900) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 82209907429036952849055752) (lf 3424597) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11879702697) (lf 9371783742546483036184) (lf 11879702697) (lf 11879702697)) (node (lf 61029271330831) (lf 9298140900131284402234) (lf 61029271330831) (lf 61029271330831)) (node (lf 69826572574799) (lf 8781532962685419290638) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 84628054252200188107210760) (lf 927848735286345744) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094124059) (lf 9297942725255005323292) (lf 4094124059) (lf 4094124059)) (node (lf 48934106587159) (lf 1125988427461771284) (lf 48934106587159) (lf 48934106587159)) (node (lf 69827109511223) (lf 747680004871340054) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 103914386137229) (lf 5756068777307456864272) (lf 103914386137229) (lf 103914386137229)) (node (lf 96718788214909369626001440) (lf 7379481342685233922078) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241869901) (lf 8559964864919107715080) (lf 6241869901) (lf 6241869901)) (node (lf 3227907) (lf 882796791933206566) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13624270987) (lf 3309875) (lf 8781695125257353756746) (lf 13624270987)) (node (lf 3154485259) (lf 7600815246673852039192) (lf 3154485259) (lf 3154485259)) (node (lf 1486230763086635018) (lf 9372026945722454507560) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 1621361844068098120) (lf 909804096046317580) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 29139004497941) (lf 3309929) (lf 29139004497941) (lf 29139004497941)) (node (lf 1387141674337476628) (lf 9150512885654113337368) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 122609439662223) (lf 8855401042256591503444) (lf 122609439662223) (lf 122609439662223)) (node (lf 140203773485263) (lf 7231799298206673846292) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 32437539397643) (lf 963877533110681628) (lf 32437539397643) (lf 32437539397643)) (node (lf 4094124061) (lf 9150422815860589019164) (lf 4094124061) (lf 4094124061)) (node (lf 1777753) (lf 141300800766002) (lf 1777753) (lf 1777753)) (node (lf 8523833403) (lf 909809593604456470) (lf 8523833403) (lf 8523833403))) (node (node (lf 86441664369572614550765582) (lf 8855139796094808195088) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1630403) (lf 9297996769550045495326) (lf 1630403) (lf 1630403)) (node (lf 16980353229) (lf 1062924286098292744) (lf 16980353229) (lf 16980353229)) (node (lf 3293449) (lf 1125991174495682598) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 141837671120900) (lf 3293453) (lf 107757643006002) (lf 141837671120900)) (node (lf 122606218076303) (lf 8043492064049366286352) (lf 122606218076303) (lf 122606218076303)) (node (lf 46734143692805) (lf 7896107270340352737310) (lf 46734143692805) (lf 46734143692805)) (node (lf 6376087631) (lf 882780299258789896) (lf 6376087631) (lf 6376087631))) (node (node (lf 42333143965709) (lf 3359035) (lf 1071984262045827154) (lf 42333143965709)) (node (lf 1417261) (lf 9150341748868272947224) (lf 1417261) (lf 1417261)) (node (lf 120410282221707) (lf 7896026214343152943150) (lf 120410282221707) (lf 120410282221707)) (node (lf 132506789404873) (lf 1071933684510769164) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10182981059645553156100) (lf 3309933) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1482901) (lf 9298113859841822457880) (lf 1482901) (lf 1482901)) (node (lf 8781587041621250719886) (lf 88520082333708) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 131407143362735) (lf 675621315885056020) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 50031738740763) (lf 927848736225869854) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094009373) (lf 7896107269240841109532) (lf 4094009373) (lf 4094009373)) (node (lf 5973385289) (lf 17247944754) (lf 5973385289) (lf 5973385289)) (node (lf 139105067032763) (lf 82471291600918) (lf 139105067032763) (lf 139105067032763)))) (node (node (node (lf 2617368583) (lf 3211543) (lf 1071967769371164722) (lf 2617368583)) (node (lf 1319071) (lf 8043681215233716191248) (lf 1319071) (lf 1319071)) (node (lf 47833655336967) (lf 6715398561528040243240) (lf 47833655336967) (lf 47833655336967)) (node (lf 17114587343) (lf 639588116256112652) (lf 17114587343) (lf 17114587343))) (node (node (lf 918828892453732493) (lf 3293509) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 7449468967) (lf 9150368770466037219352) (lf 7449468967) (lf 7449468967)) (node (lf 130306155323595) (lf 7379517383576880857140) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726091) (lf 675618012786769934) (lf 15906726091) (lf 15906726091))) (node (node (lf 17044108140551) (lf 3408249) (lf 17044108140551) (lf 17044108140551)) (node (lf 104465954168998) (lf 7526983236581629083676) (lf 104465954168998) (lf 104465954168998)) (node (lf 14027448465) (lf 1157509776025010188) (lf 14027448465) (lf 14027448465)) (node (lf 132507192074449) (lf 909808493555761172) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 120407194820755) (lf 918841538850160698) (lf 120407194820755) (lf 120407194820755)) (node (lf 8523341883) (lf 8855401011470265925660) (lf 8523341883) (lf 8523341883)) (node (lf 51133398278219) (lf 137449758998646) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980598973) (lf 1044919782925025306) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 40134926082057) (lf 3490077) (lf 137447141720114) (lf 40134926082057)) (node (lf 1324087980348203014) (lf 7822122132363240767512) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 57729259986953) (lf 9297978760649094119464) (lf 57729259986953) (lf 57729259986953)) (node (lf 1827025) (lf 675616915422625804) (lf 1827025) (lf 1827025))) (node (node (lf 927837191354318991) (lf 3391821) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8781505959783715618958) (lf 8855256894083166552088) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8117504253868195217548) (lf 9371909859828724056118) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104127639757) (lf 882783596854001678) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 118209782145171) (lf 3408255) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416639145) (lf 8043537106642709839900) (lf 12416639145) (lf 12416639145)) (node (lf 12544200349672429731860) (lf 693635715132768276) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16980582581) (lf 909808496508747796) (lf 16980582581) (lf 16980582581))) (node (node (lf 51129237069837) (lf 963883583041880142) (lf 51129237069837) (lf 51129237069837)) (node (lf 17114325151) (lf 7600815249972386922526) (lf 17114325151) (lf 17114325151)) (node (lf 122610245001371) (lf 5534689829625983565832) (lf 122610245001371) (lf 122610245001371)) (node (lf 1056893) (lf 1125984577425915930) (lf 1056893) (lf 1056893)))) (node (node (node (lf 5033271307) (lf 3260715) (lf 1071965570347974726) (lf 5033271307)) (node (lf 11342766217) (lf 8855148807692109463576) (lf 11342766217) (lf 11342766217)) (node (lf 128107668906121) (lf 8855364989270316662824) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040927463) (lf 1062926485121548300) (lf 16040927463) (lf 16040927463))) (node (node (lf 114908697059465) (lf 3318163) (lf 114908697059465) (lf 114908697059465)) (node (lf 16174686381) (lf 8043681219631762702360) (lf 16174686381) (lf 16174686381)) (node (lf 114912858300559) (lf 7896161336625625464904) (lf 114912858300559) (lf 114912858300559)) (node (lf 1648386740367253550) (lf 8560199055398266290190) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 101715094462601) (lf 878288798956634136) (lf 101715094462601) (lf 101715094462601)) (node (lf 8254873627) (lf 7822239228152575868956) (lf 8254873627) (lf 8254873627)) (node (lf 65426781003799) (lf 882794047985975322) (lf 65426781003799) (lf 65426781003799)) (node (lf 2039929) (lf 891795194289471510) (lf 2039929) (lf 2039929))) (node (node (lf 8117414157133615890572) (lf 7600743184681767469072) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 2105535) (lf 7379517371482252951582) (lf 2105535) (lf 2105535)) (node (lf 6241820701) (lf 7305604282303086018568) (lf 6241820701) (lf 6241820701)) (node (lf 3318163) (lf 891803991187963942) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 13020315786) (lf 3244303) (lf 107760058925106) (lf 13020315786)) (node (lf 122608365592727) (lf 7600815242275805528080) (lf 122608365592727) (lf 122608365592727)) (node (lf 1459208065542299652) (lf 9298059819944828796958) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 8523604055) (lf 891787500929466376) (lf 8523604055) (lf 8523604055))) (node (node (lf 95117487743115) (lf 3350935) (lf 129750291808338) (lf 95117487743115)) (node (lf 11879686285) (lf 7379472332187444281368) (lf 11879686285) (lf 11879686285)) (node (lf 8043708269824413548682) (lf 7600959373956556062766) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 128108608430249) (lf 1071933685047869452) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 117108525670547) (lf 3285391) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424767508503) (lf 9298122867041077215256) (lf 65424767508503) (lf 65424767508503)) (node (lf 1712209) (lf 74770146402312) (lf 1712209) (lf 1712209)) (node (lf 8855513644349823500462) (lf 7305604288900155785236) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10404369013426366930954) (lf 900827139132686376) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12685107373) (lf 7822338307344378200092) (lf 12685107373) (lf 12685107373)) (node (lf 8120901657) (lf 1126008769299300422) (lf 8120901657) (lf 8120901657)) (node (lf 1144052860663447738) (lf 747682203894595610) (lf 1144052860663447738) (lf 1144052860663447738)))) (node (node (node (lf 4765048839) (lf 3408153) (lf 129749620506674) (lf 4765048839)) (node (lf 12148121769) (lf 8855391997673941401616) (lf 12148121769) (lf 12148121769)) (node (lf 1468220762355195910) (lf 9297942731852075089960) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 778321) (lf 5534689831825006821388) (lf 778321) (lf 778321))) (node (node (lf 43433863553039) (lf 3227975) (lf 43433863553039) (lf 43433863553039)) (node (lf 91277957943850287122137102) (lf 7379508360984463310872) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 112713566560397) (lf 8043681235024925491252) (lf 112713566560397) (lf 112713566560397)) (node (lf 1126030764565946570) (lf 675618014934253582) (lf 1126030764565946570) (lf 1126030764565946570))) (node (node (lf 47832447049751) (lf 3539321) (lf 47832447049751) (lf 47832447049751)) (node (lf 104465886920854) (lf 8043492070646436053020) (lf 104465886920854) (lf 104465886920854)) (node (lf 16174948553) (lf 882794047046451212) (lf 16174948553) (lf 16174948553)) (node (lf 9445818464107210014896) (lf 1071938082557018132) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 120409073868939) (lf 1135014320964337722) (lf 120409073868939) (lf 120409073868939)) (node (lf 4228243487) (lf 9298140883638609985564) (lf 4228243487) (lf 4228243487)) (node (lf 52232909905995) (lf 7231754255613330292744) (lf 52232909905995) (lf 52232909905995)) (node (lf 69826975227999) (lf 7305793443383040573466) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 110511187435657) (lf 3162407) (lf 1044942872669470788) (lf 110511187435657)) (node (lf 127005875364007) (lf 6198817661073102192664) (lf 127005875364007) (lf 127005875364007)) (node (lf 99135754527527676485877768) (lf 7896044225443127574568) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1810641) (lf 7231817308207136849932) (lf 1810641) (lf 1810641))) (node (node (lf 26939175854089) (lf 3457359) (lf 26939175854089) (lf 26939175854089)) (node (lf 3288719377) (lf 7379535382582227583000) (lf 3288719377) (lf 3288719377)) (node (lf 8707854109071898083468) (lf 8043681238323460374586) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127393965) (lf 1044913185855258638) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 963870386017198226) (lf 3539327) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12416622745) (lf 8043555121041219354652) (lf 12416622745) (lf 12416622745)) (node (lf 119311307415701) (lf 882794047583322132) (lf 119311307415701) (lf 119311307415701)) (node (lf 16913465524) (lf 1071938082557280276) (lf 16913465524) (lf 16913465524))) (node (node (lf 85837127663781805736280076) (lf 963886881576763476) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 499769) (lf 8855193846986918133790) (lf 499769) (lf 499769)) (node (lf 999920078253801626) (lf 8707529810309797806088) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 2105597) (lf 909818389160411174) (lf 2105597) (lf 2105597)))) (node (node (node (lf 221195) (lf 3440941) (lf 1062958371630317638) (lf 221195)) (node (lf 11879653513) (lf 6346436649659320827928) (lf 11879653513) (lf 11879653513)) (node (lf 8560262138234951729288) (lf 8855392010868080934952) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911015) (lf 7305793435686459179020) (lf 16040911015) (lf 16040911015))) (node (node (lf 7674638256168252850312) (lf 3473761) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 32439284441139) (lf 9371846792941266337816) (lf 32439284441139) (lf 32439284441139)) (node (lf 122609439695047) (lf 8855401035659521736776) (lf 122609439695047) (lf 122609439695047)) (node (lf 132507192090799) (lf 1071934784022396942) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7969714099905612644488) (lf 900827138058944536) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 104466222637210) (lf 9297978754052024352796) (lf 104466222637210) (lf 104466222637210)) (node (lf 122609976533143) (lf 84671053053978) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712016089) (lf 1062931982679687190) (lf 16712016089) (lf 16712016089))) (node (node (lf 52228882915351) (lf 5829873768000938803216) (lf 52228882915351) (lf 52228882915351)) (node (lf 2105533) (lf 7379535385880762466334) (lf 2105533) (lf 2105533)) (node (lf 14832853205) (lf 7305658325498614562824) (lf 14832853205) (lf 14832853205)) (node (lf 3449251) (lf 8781559997477323096102) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1409392645) (lf 3440913) (lf 1044943972181000242) (lf 1409392645)) (node (lf 8191210140627843104918) (lf 7379481334988652527632) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 954875284611965122) (lf 8043744273325080887326) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 8523603999) (lf 1044909887320637448) (lf 8523603999) (lf 8523603999))) (node (node (lf 112711552835723) (lf 3473729) (lf 1071984262582747240) (lf 112711552835723)) (node (lf 15906349229) (lf 6862972505321892069400) (lf 15906349229) (lf 15906349229)) (node (lf 1679437) (lf 8855337970971087274030) (lf 1679437) (lf 1679437)) (node (lf 136904835670185) (lf 7453151216593801478158) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 117110136316053) (lf 3408241) (lf 117110136316053) (lf 117110136316053)) (node (lf 65424633258007) (lf 9372080980121890029592) (lf 65424633258007) (lf 65424633258007)) (node (lf 5436465169) (lf 88519813808136) (lf 5436465169) (lf 5436465169)) (node (lf 1974385) (lf 8707556838504631844884) (lf 1974385) (lf 1974385))) (node (node (lf 102815008792731) (lf 963877534318641198) (lf 102815008792731) (lf 102815008792731)) (node (lf 16980091061) (lf 8043708243428550230044) (lf 16980091061) (lf 16980091061)) (node (lf 14564384921) (lf 130852689133650) (lf 14564384921) (lf 14564384921)) (node (lf 2072701) (lf 747682206042079258) (lf 2072701) (lf 2072701)))) (node (node (node (lf 40133852209159) (lf 3522841) (lf 1062977062656868402) (lf 40133852209159)) (node (lf 1474728) (lf 5829873772398985314328) (lf 1474728) (lf 1474728)) (node (lf 127008023109831) (lf 7822230227550390878248) (lf 127008023109831) (lf 127008023109831)) (node (lf 1056861) (lf 7231790286609372577804) (lf 1056861) (lf 1056861))) (node (node (lf 113809185431691) (lf 3539273) (lf 113809185431691) (lf 113809185431691)) (node (lf 105015105872015) (lf 9150395792063801491480) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306155323589) (lf 7896107283534492270646) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129722466349) (lf 693632411296284686) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10256777044239291965446) (lf 3391869) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 3825655833) (lf 9371657643955939688476) (lf 3825655833) (lf 3825655833)) (node (lf 5839167571) (lf 141296640376844) (lf 5839167571) (lf 5839167571)) (node (lf 1007735) (lf 882786896328556564) (lf 1007735) (lf 1007735))) (node (node (lf 8043618172539944263818) (lf 963880284506996808) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819325103) (lf 9372080982320913285148) (lf 12819325103) (lf 12819325103)) (node (lf 67626072629275) (lf 5534662808028219293704) (lf 67626072629275) (lf 67626072629275)) (node (lf 140204578824415) (lf 891797394118197274) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 109961364504713) (lf 3309863) (lf 1044942873609175108) (lf 109961364504713)) (node (lf 126456052383911) (lf 6715326495137909162008) (lf 126456052383911) (lf 126456052383911)) (node (lf 110514274869385) (lf 7822320299542938452008) (lf 110514274869385) (lf 110514274869385)) (node (lf 2105561) (lf 7453232280287582666764) (lf 2105561) (lf 2105561))) (node (node (lf 82208726765350394861289480) (lf 3342675) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 7583703081) (lf 8043618169236979400728) (lf 7583703081) (lf 7583703081)) (node (lf 61028197556239) (lf 8043735281518988918842) (lf 61028197556239) (lf 61028197556239)) (node (lf 1135037413930401964) (lf 1125977980355887118) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 13745439023113) (lf 878294295977984016) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622809) (lf 7822203199355556839452) (lf 16711622809) (lf 16711622809)) (node (lf 14295802005) (lf 88520618819604) (lf 14295802005) (lf 14295802005)) (node (lf 8523817079) (lf 693636809342795798) (lf 8523817079) (lf 8523817079))) (node (node (lf 121506572230805) (lf 1135024766928781398) (lf 121506572230805) (lf 121506572230805)) (node (lf 1056825) (lf 7379472335485979164702) (lf 1056825) (lf 1056825)) (node (lf 1126021967331803290) (lf 7231799291609604079624) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3187075) (lf 91267384360998) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10403029131) (lf 3506479) (lf 1071967769371230282) (lf 10403029131)) (node (lf 15637749897) (lf 6862945483724127797272) (lf 15637749897) (lf 15637749897)) (node (lf 50033081294923) (lf 9298122875837170237480) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642313) (lf 9224254819355742208012) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10403111059) (lf 3178857) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 7896134288639582126104) (lf 1482805) (lf 1482805)) (node (lf 122609439694991) (lf 9298113888429124780108) (lf 122609439694991) (lf 122609439694991)) (node (lf 140203907735759) (lf 1125977980356444174) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1269787) (lf 878288799225069596) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 7822257242551085383708) (lf 1548349) (lf 1548349)) (node (lf 118761685827734) (lf 91270270304294) (lf 118761685827734) (lf 118761685827734)) (node (lf 69827377979483) (lf 7305793441184017317910) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 34636696838159) (lf 7600761199080276983824) (lf 34636696838159) (lf 34636696838159)) (node (lf 1450145) (lf 8043618172535514284062) (lf 1450145) (lf 1450145)) (node (lf 14832804045) (lf 909801896485994504) (lf 14832804045) (lf 14832804045)) (node (lf 3383707) (lf 1062940778772971558) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1543577607) (lf 3178773) (lf 1126008766681628722) (lf 1543577607)) (node (lf 270367) (lf 8043618164838932889616) (lf 270367) (lf 270367)) (node (lf 116561924366530) (lf 9298140884738121613342) (lf 116561924366530) (lf 116561924366530)) (node (lf 14967070879) (lf 1125974681821265928) (lf 14967070879) (lf 14967070879))) (node (node (lf 774704907479523466) (lf 3178821) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1433647) (lf 7822203197156533583896) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 8855392014166615818286) (lf 59928551661581) (lf 59928551661581)) (node (lf 1117020816129196200) (lf 8781316789903305113614) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 954862087250813074) (lf 3539313) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 93696104730989123407757334) (lf 6641539521041959993372) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7583965201) (lf 666609719321985036) (lf 7583965201) (lf 7583965201)) (node (lf 111225898279994892218925104) (lf 747678907507195924) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 102814874558603) (lf 927848737836482614) (lf 102814874558603) (lf 102814874558603)) (node (lf 1564735) (lf 8855392004271011168284) (lf 1564735) (lf 1564735)) (node (lf 16711885001) (lf 1126027460996972648) (lf 16711885001) (lf 16711885001)) (node (lf 114852675792889672121417788) (lf 882790193923768346) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 22541666164741) (lf 3375389) (lf 1071986461069115442) (lf 22541666164741)) (node (lf 10846928735012546469894) (lf 6715317487938654404632) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1035945575865442498) (lf 7822239234749645635624) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 663585) (lf 666609718583787532) (lf 663585) (lf 663585))) (node (node (lf 113811198828687) (lf 3260747) (lf 113811198828687) (lf 113811198828687)) (node (lf 855780697969049742) (lf 7600878297068635340824) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 121509793800333) (lf 9298086854736732602422) (lf 121509793800333) (lf 121509793800333)) (node (lf 1639371844329504812) (lf 747675606824828942) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 118208171548823) (lf 3506557) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825541145) (lf 7379454319987958022172) (lf 3825541145) (lf 3825541145)) (node (lf 1744981) (lf 1044923633766301710) (lf 1744981) (lf 1744981)) (node (lf 1007667) (lf 891794095583313940) (lf 1007667) (lf 1007667))) (node (node (lf 15944730714125) (lf 963882483530252364) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819292319) (lf 6715371534432717832222) (lf 12819292319) (lf 12819292319)) (node (lf 138003542139083) (lf 639585919380340744) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445881521099197104318) (lf 1044919782925287450) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1138699) (lf 3522857) (lf 8560199086184591867974) (lf 1138699)) (node (lf 89464347826477860678582280) (lf 7600770210677578252312) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128107132035269) (lf 9150485872852442087464) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925351) (lf 891789696731332620) (lf 1925351) (lf 1925351))) (node (node (lf 79724190736521) (lf 3490133) (lf 79724190736521) (lf 79724190736521)) (node (lf 11879702673) (lf 7527172385566955733016) (lf 11879702673) (lf 11879702673)) (node (lf 100948774286038799349235726) (lf 9371927876426256826426) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826572574767) (lf 891790797048430606) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 84628054252200188107194376) (lf 954870333050617872) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 4228341811) (lf 6862999529118679597084) (lf 4228341811) (lf 4228341811)) (node (lf 48934106488855) (lf 88520753037334) (lf 48934106488855) (lf 48934106488855)) (node (lf 66528440148023) (lf 7305658333195195957270) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 121506572181645) (lf 5829855753602429288464) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564861) (lf 8043564129339985739806) (lf 1564861) (lf 1564861)) (node (lf 8389369947) (lf 675614718815289352) (lf 8389369947) (lf 8389369947)) (node (lf 3252619) (lf 8781532975879558823974) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13624369291) (lf 3391797) (lf 1044946172144058442) (lf 13624369291)) (node (lf 1342104577880981514) (lf 7822176175558769311768) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 1486237360156401674) (lf 9372062974519473537064) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1621361844068098088) (lf 8560199054298754662412) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 46731190542357) (lf 3342697) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416622741) (lf 9298086838244058185752) (lf 12416622741) (lf 12416622741)) (node (lf 131405532684431) (lf 9298239993616737894484) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773485231) (lf 7305586274501646270484) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 50029725442059) (lf 981891931620196380) (lf 50029725442059) (lf 50029725442059)) (node (lf 8389107771) (lf 9297996768450533867548) (lf 8389107771) (lf 8389107771)) (node (lf 5973401685) (lf 10805198898) (lf 5973401685) (lf 5973401685)) (node (lf 69827243499579) (lf 8707773012386257649686) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 87421577519247) (lf 9297861653864642740240) (lf 87421577519247) (lf 87421577519247)) (node (lf 1663171) (lf 9371783745845017919518) (lf 1663171) (lf 1663171)) (node (lf 14832738461) (lf 1071931485487251464) (lf 14832738461) (lf 14832738461)) (node (lf 3326217) (lf 1071947978699030566) (lf 3326217) (lf 3326217)))))))
set_option maxRecDepth 524288 in
private def p35257 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c0188295209209fc1f083f306de084c17d8d4d04ca293c5e185a102dd0bee5e0835314b109fe824828f052a07ac0bb8125007200ec054803104fe08bc6be8d8b02da293c10a83b90c3e29dc0c08a8284ff004c13f9049051e0a5418681eb02ee049401e8039044a02a4008803115a20d641be81811a960f940b68d4d229a2bcc2f581d110861fbc44083631e6635ec17d8a549af70f9410a83bf07860f1c30f82590cbe1e52579ca5d1af62bca8a6c2870006125c04b847f229223043f3886911761f6c456800300020d8c1408f25015e10b26a6c3631e35352e1b18d4b1a9a0fe2568c29502ee00e406782250152004c008803122960e7c1f2816d229a2b4452c8a5d14aa0ed41dd85eb0706295c53681d106661f148a7c84707ba1fcc44c4ad187ca08541dc861f0c522b4456b847715a5453601880a9007205dc14a914b050e004c00a8497012e45348a38f3d225a134426b8f390d5219bc15c87b90e2945360098015228e3c728a5c36f228a084c0b68a58a28b089c1158a58a09306f40189133209144fe30f85cea2670bfc08d8f4986a608da79aca8902e631826c5cd7d04260fe45278657225135f6113822b149d35ee30f821484ff0a1c0de81eb0196004c00a800304fe35ec6c58079014212bc6be8f229b17000c7938d7d86c6064489982829af70a3c14a830d037a07ac0bb8125007a00e401d80a900623cd46be80791e92450c6c591311af608bc12883c30abd35f601880a9007600e401e812502ee07ac0de82951e6a0a3c8928d7d1b17362c8988d7b045e0efc2af512587fe003a824c125037a44f27f1c3631f9535f601880a9007600e401e812502ee07ac0de82951e6a0c347a49143061a00c4054803b007200f4092817703d606f414a8f351e9244c4117800f0cc2095a6bdc3631afa35ec1fc4f4986c63f3a13fc295050e06f40f58177024a00f401c803b0152004c01880030002060413f80791e6a3c9c14188630fb6209c09883171e8d3cd679a914507c20fcc17f821302360d4c5e04f3586de44941f09131045e157e5e18173149d09fe0c0830d037a032c050855f04fd362e17f8349023520361da836e84ff169414381eb002600547a48d8b07fe12bc3568f1d04fe0aac4068f389b17005400991471e69157e06581bd0142060414a830d03d605dc092803d007200ec05480150062157c1ba8fe3228a09941f083f304262f022afc0cb037a02840c085a5052a05dc092803d007200ec018855f07fe12cc25486ad092a44fc8a2879507e60fd417f86270242154432e455f8bc2060414381eb007203441128015000600048a38d8b0506218c3ed8827026618142af904922930ff4007514787f6003a8a2d131045e29dc0b98c4aa2870bfc8a0c265046d44fe1b783e1227b0c1c898c11b2262048289dc6a9223544e65ee817314a544de33882589e933cf42578f48a26b0d4c8985133907a243c43351318b3a44a2897c003050544b600190c788fa431c1414fe39fe612bc7f1480d8cde199213fc013002a000c0008f351e7a09fc3568863092a1f6c268880d016944ae13183f882e708ac2d08172a25308ac0b9512789aa412a892c2270772084a891c003000202d423e9121901a24cc45d511f917a234a88ed0a51175446e33686648f6b248c40745618f8a183c3da455d8ac215743205119800210b2415c001063a20aa88bc6a90cc94456354870aa2271f1430987b4a2231f143da510f8f8e17b41ee81d11126443649c884090ab1f2c38e87e387ba246448d88968b73000c0c8883d0fc622fc240455f8aca157c2dc864111c62514474482b826220ac3f188550489442e48a88cd928a2332883c861120324c44804d2b86320a023ebd0c721990c668678862861b0c3401d82a50002433c001886305010c3601d803903d60a948828319061a0c4c0de80cf044a032c009801100020a1c1c3910703a2210442287ed0fe2224c43883dd051a1f1c3e58d2b014e125c35d89010fae213c1215109860e08e2883c1eb0072000401d82a5220a0c4c18e82870196090c42887db117617842f590cd037a004c00a80111cd6027c00480791e4e40141838557024118de43f88810fda1fbc449884307ba18dc0e85105800208fc098910390aa4406487882a9163239c45850ffa1ae12023eec7dd000d43f60398481218e0a1287dc06b054a0a1241dc017031f063c00390d510751fae3f5886aa1f321a487bc0070fcb1f9c3f250f5a17e10b2879c7eb10b143c642c843121df1fac45950ed92662032875c8b111ce215a874c8ad1266234245ec9231179439e1ff84af083d439603181bf002e023240fc931103d063e0df818e91ab243c46a50e3805e0912870c0f3001d437e01382ad048d4376221842ca1b706fc00b810690f30c4c17a8879126600ac4288244900324c4400487b921e21ea86cc47f21af001c45e90d592461f72869c0df21a301d406250cfa14a090a866c07308fd432e8628480a19342ec20750c790d2431647388c0a187126423f50c180e2120285fd0ad117542f623f8413217722e444fc931113d42e600d8412a16f105426250b580560c7412250b380ea003a858c499082542be0378284a15b24cc456486592462192855c2470fbe214a854c2a72142091c853c863214b24cc42850a389a610c2850c06f054e0a1284fc02f048d) (ReplayFast.packedGroup 6 0x84c10a83bf07860f1c6be839f07be190c3148bd703c6303c69687c506e60c1c6005157953202bc57051558eba1d94586515187f6451c04a841e86e70de419982ef07ba0dcc17c4d2d955602bc5804c0f952a02bc55f4c01952602bc5584bd7947602bc5224569824a02a4115816d225215f4322864d0cae16742d085a30b2e08545e18c07180a303459287c902262f8c19e827f0552178c2f28c01181e0e741fc81e5073e02745eb838106eb0bf41ee837390fe24e444942a98f92152c46d87ed11d6249c32085690ed109fe17182dd17ae44e41c082fd10fe1fb444982a907b9042e0f58177024a00e401d80cf044a02a4009801104fe1dcc085833107c20fa48a28375149e0d341a38a5514ae44cc1b982fa86eb0fa41f0835322aa0dcc5e0410b84fe1dcc0f58177024a00f401c8225002600440189157021634b41ba4d4b8b3e1dc2696cd2d1a9608e21f7c3b5076e44da1bac37507dd3d268ac80a09a9b0cf48874d4b871a0fba696c38f07df0d9c52c410b837a0494115816d2252042c2ce830d860e048213fc30d03d605dc0928039007602a40098015002209fc1f783e1228a34a4527834d04ca06f47198d4d1ca934a61a78f4887df09fc18681eb02ee049401e8039007603441128013002a0044018915707de34a46968a4f1a9608e48a5c30701f1352e11781eb024a34b452d8d4b001a06f409185990aae39dc72a8f5504d23f8c2374f5587c60f7c352829c9a5300c4008801500260894068803b007200f4186827f024a455c1f781eb1a52293c52d8f5514a208e41c391091c82347c8a88a610bce452a8a8ca5122a21d2c52e8a6b0d7238f4895c6a50dad3d5601c8031024a455c0f5803b00220054009822501a200f413f830d07de34a4527822f006200e4092915703d6004400a8013044a034401d803d04fe0c341f78d29037a046c6a5ce411c6638d40f5896707c60f7c092829d06c61a9452c83b5076e295c89c8665062e0aac3378f549a530f940de812502da44a42be859d0b42168c2cb81211786301c6028c0d0bce1f241178bd7070e352a1f7c1eb024a02a41f78d2d149e34a469681bd045e29541c1912b073629ac3e385ed03a2211c3f9893f0f3944ae117912b05c60fe46978d4d1a3944ae6988d211a9b155c0914d2d8456042a1f7c1bd024a353452783ef1a5308e46948d211c6a3474719826307f20e341b18a589a530c0c0bb8af31a5a456c89583631a51456e1b18e529a5b0d8c69643ef82ee08bc08d8e3506c60fba6a6c1bd024a44a46a6857d0b3a16842d1859717ae301c6028c0d070e179c3e48d4b83a2210442187ed0fde23ac46e855d0a8909fe18681eb02ee049401e80390076033c11280a900260054008803104fe352c19883e107d245148ad8a4f069a0d1c52a8a5722660dbc17d5133870644ca8adc3e907c20d4c8aa836f1781352e06581bd0012028404f82250152455c6a583e50216293c52d817722b603e28a8c5290b3210548a88f1ca2b70f9c1ef800d037a08bc8acc529024616642fb841508d611cc33486970e9e199436787a90d5a1312085c16d2252042c08485a107062f8a8a9c22b2252195c1fc4d4b837a05dc1f7837d0216293c52d8d4b045e14a4091859922a5042e115816d2252042408585a10b462f8c6028c0d067a179c0e882fd108624ac4404d4d845635340b6515782ee02a4113821302ee35f40c08d8a9a9705dc1f782e3052a352a8aac37d06620d3c1a98349177a2efc899c2ef074218de31b82f89fc719c43324d4d845644a432b859d0b4204845e18ad18726157e17183f887df4514579838f15a109fe18681bd03d605dc092803d007200ec06780d10152004c00a8011006209fc1f783e107d245141b782fb226635341328231069e293a1f7c1bd0196027c03c800b014e07ac0bb8125044a02a42af904907de0f8c1f38fe306fa06046a68d8b149e296c134823922aa0d8c79151558a52130420a873514c2299c2f387cb2297074442188470fde1fcc46e893f0a961e742c48a6b0e8e29a27f1c3e3073e049482481eb02ee08940548d7d14a2293c52d8a59070e14a41da83b714ae44e40578a5f1fc60964338866f0a0d3f8e09290491e3609e418582ab0cea1a5442a8a6687df41240bb91451fc60df46a68a51149e296c13482630a52352c1f78239072e29ac2f681d1108a1fc4438828d0d621ad439a8a66a09308ac0b64fe3a28a452c1f6816d14b20e3411c455f837a07ac0bb8125015241240c0855f1b16455408e8a5b0b3214a420a8fe308e609a45275155a252191432685a10b9e30226c5c3e5015208541e186450c3e18a48948aa3015e2be22afc177228a157c89881771b16047452d85990a52454e20a8fe322a309a42394d8b860608ac8948d8b0cae44aa8a2c227042541260929131060607ac0bb80a915e635f42af812522620c0c57983e3209209a48a2811d14b645362cc8529082a11ca8a2c125022e44a42cb86450c9a16842e7841d180e2fbc6028c09076a14d45f39007062e4152824c2791b16047452c8a5b0bee0dd429484150d1e13147eec6a50cc9362e08b91290b2e191432685a10b9e10746038c05181214d47ee4d7d87ca02a410a83b90786191431491291af72b4c0578a9695e70dbc8a2821315a329640b98bee84ff0c340f58177024a00f401c803b0152)) (q (ReplayFast.packedGroup 6 0xdcc3e287c919e90dce30285db0a8a32b41b98cb68c0b32bc1b98cb8863733ac6558cb50f920dca109ccd10f92332c6668ccf031b176c2a2418ba29e0722085c125007a00e401d80cf01a208940548013002a000c000817703d6042c0c683e107d20fcc8a28213146e293c1a6834706aa295452b8a690f920f4c0c588390fb6209c099831b03c6174e2ec85f50bf6299453085458c0a151218dc22501a2033c01d8039007a07ac085818d015204940bb83e1228a084c527835514d200040018013069a29541a38a570f920f4c0c588390fb6209c099858306620c6c0ef45b9882a028a1e9c3a106e50c6e11280d1019e00ec01c803d03d6042c0c680a9024a05dc1f091450426293c1aa8a69069a295451b83f307d20cc40098015000600041c0838506f22944535818b0942180441c8a5d03ca1f6c04988270266160c17e8a610bc60aa217ec967021e003a109c3f307d20cc40bb812500260054018800300020d3c1a9834906ae2c645e18bbf177a2f442d0816f022a2f242c481df07020de45dc818b094220e45e287db0bc6209c154813283bf1f2417e887f0fda224c49383dd06361da20c6c10b03d605dc01e80390076033c06882250026005400880310ad2084c51b8a4f14b608a435c83df07c60f9c0c681df03c617ec2ff860114c22974535822f14a20e241e941df831a1ae41f383e307be07ac01c803100220054009822501a2033c01d803d02ee042c2b48213146e08a452d8a4f023229841178a510b7229741e9838903be29ac30081e487a7178c8b68a670a5e1a5439a86b110e5077e06585b90062005401c803d0026089406880cf007605dc0f5810b0ad2084c51b8a4f0d72063411780a300f2077c08c8a6114ba178c5288125000600041e9837b071229640c58a6b07760edc41c8a6d22721f6c057882714be04cc307854514ca186c3c385d28b7307ac01c8031002a004c11280d1019e00ec01e8177021615a41098a370d720f7c0c6810d0452259c8b545498a52141428584af090a11b434a870c894308a42ff809d03c9063635c83df03d600e40188011002a004c11280d1019e00ec01e8177021615a41098a37045229540c681e30bb217d42fd85ff0c0229942508a60831b00c400a8013044a0344067803b007200f40bb81eb021615a41098a5504721ae41ef81eb007200c400880150026089406880cf007600f40bb810b0ad2084c51b822922e229840c681e50bb217d42ff860114ca128652e8a6b0b721f1c8b9877b0f3a24ec49e87ef0fe2237446485490b6612820c6c1eb0072084c01880150026089406880cf007600f40bb810b0ad245c45308a5b024a1ae48ad9139015e297c29183e7146e08a4001800103be027452e85e30b7245cc1ac917514da0f243e283090262209c3ed8839031a18242a28a630b26188432e45458afe14d4320854522ef23ac46dc93911b545d629183e7073e0f043138a570cba0dcc2cf87c914d145ce1cf8003000229640c583b5077620e452b8a6d0fb60ccc3e2882707ba04cc44c857f0c1e23c63f988f10c81456e1db915b14b116e62f186b9073e084c0188011002a004c11280d1019e00ec01c803d02ee07ac0858569024a000c00083d306f229640c583b507760edc41c8a5714da44e43ed80af104e04cc2bf860f0eca190447488eb0fee1fb44a188c70f6212842db85b8a2e31ae41ef81eb007200c400a8013044a0344067803b007a05dc0858569042628dc11489670bf6043c0f2916f8126003a8adc39f077a0f1452b8a6d15e71f141b946b983d600e40188011002a004c11280d1019e00ec01e8177021615a41098a370452293c8ad839515e6078c2ff8601045e29745358a5107121ae2579c1eb007200c400880150026089406880cf007600f40bb810b0ad2084c51b915b072a08a452789670152043408c8a61045e294443783f905d6299c579916d14ba45ae2ff916b03c945b62f186b710e545ae04a800ea2cf19142824af3806200e401e81250076293c51b8395045e29440bb837b15e521be3e787d10fa629ac5348a670bca0e242c486b50a960a3446e892b10dd456e0188011002a004c11280d1019e00ec01c803d02ee07ac08585690426293c51b8a5522b6459c8b4822903c60fe42ff860105c629745358a51070a1ae28b3c1eb007200c400a8013044a0344067803b007a05dc0858569042628dc8b39169873208e2465c57d0b26167c2cc8a6314d2298419e85e505511ae62f486b910e70a34251887311e6232a8b3c225019e00e40f5810b0062004400a801301a200ec01e81770ad2084c52a915b146e08a452d8a4f024a032c1fc82e305d60b745288a6722720e043e580af14be459c8af81e50bb217fc3008a5d14d61ae414687a110e2246c49e515f8452077c8af51678f960e0400180010c06189c3108a6d14c60ec436f91670262209c3ed883904f6062a8b3c3330eca45961ee911122c722448b0c9451285457e2918a550cba15f42c9859f0b32298c534811f14c20cf400482a90146176c532915d8906173a8adc013000600043e187cd0f9e1f445368a6b14d20e1419e82fd10fe1fb444983dd074e0eb40c58131107224cc41351598f861f343e787d114da29ac53483b11afb0e1419e8374842700c400a8013044a0344067803b007200f40bb81eb021615a409280a9044e) (ReplayFast.packedGroup 6 0x16648aa8887092e309c0e9809d1e76157c22990e71e823d1c13d84d52245309e2c98d7b1cea114c1178e7b0abe3a242b2827b154117ce6968c0f0196209c2f98c3b0a521d74443c8871c7e2b7611780a2910f04640e98e7511030fec20f45f38cba076c0eb88808a9307641e383c3077e0ee41f3839f02de089c085803d007200ec0678225002600442a48a7914722a2c53b8a7514e21f141be80af039229f441f88410c52148c3fb87ed110e224c1ee833906162a1c1b4859f0efe1de432e8a830be62a222a4c1d9078e0f0c1df83b907ce0f8c1cf816f044e07a40858125007a00e406782250152004c0088031184e20ac56e86290a92085256ec3c707860efc1dc839f024a08946968d7b17ae31343e2837d1b16072455b877f108e0da43f9888c9057290c5778acf15761f141be81c9107e21043fb87ed110e224c1ee833906162bac1b487790e8e2bb22a4c0390196004c00880311056164c56e800901ea30d42a48e3f1c7638d42b3831715852b762cc80cb002600540088031023a31240dc91490a4614142a483ff090630da415c5230cba00e401d80cb002600540088031189e2b7407a8b15045e09a456c8e33105638fa627c523007200ec00a8011006201dc03f8b150a0a1a3c22a82591cea20ac72a4add95ba06e42f7811c989b032c6968d7b17ae1f141be8ab7045e2b641838e3498772bf40578aa6984f07641e383c3077e0ee41f383e307be05bc01e8039019e0894054801300222a4443f8629184d21fe43f8aee984f0494113821503d2032c0098015002200c42918c270b32048c6248c3b001a069c11c8c350a0a142c355854909260a742568e368a93148c28280a10a9212bc347846c986b114c21a825918693126291807700fe38dc621c4530a0930ee2cc81230a46032c0098015002206e461c91490a0930e61ff8483014230de20f8e36984f148c0658013002a0044018865d184e03d458a868f0d2a096461a84550a0a142c355870c986b00e401d8013002a3c744158f3a962b148c58a8470984f148c08d8add00ee01fc71b850508aa2c5621a825904f12b760dc85f101422202548c225181e35ec5eb8c0105f30ccc89941d982de089c092803d007200ec06780d1044a032c0548013002a004401891450436190c32286470c92187c31286290c560be40c98195032e07641ca83f9152229e45458a83150229f453b87c50efe06340578a7f14e2046416d82e103ce2a1405186dd082a3ce42358f3d0cda4452548c39507f2049416e915706522a4256dc00f07fa11c2548c2dd1a5a303c41391551522074c735831304c6396a548c2631e620c4c79041d983b228f64b4800e83b32a4411281d905ba30046bd83d3147907661fc81d903aa22068a38e3685f304940548227043618ac312861f0c0605bc0858039007603441128013002a004417c888114722a2c5418a810f8a17840c681cb14fe21043f688eb0c82160c3a48a86910304940548227043618ac324864502de00f401c888115231f1455a882715dd220654880110026033c01c8125021605bc17c80a9044e086c324862b0c521894301832915a2089456d82dd1a5a2f5c2af8c0f070e072441f88410fee1fb44a1889311012b6e18283f8956f08946968bd7181e07241d6830b229d2a460088013019e00e401e8125021605bc17c8a910152089c10d86490c5618a4312861f0c8a180c1128ab7104e21cc8ab4ad980ee027a55bc82715ca290c5738aef159e2aec3b285e1074e1dfc0e587b122c220fa548c0a9044e086c31586290c4a19243228603044a0e341fc82e305ba455c6968bd7104e157c1c381c9107e21043fb87ed1286224c4408a3d8652303a440c3ad22aa44441ee82ab06722a9a2afca8d015e2a4217cc1250152089c10d862b0c4a187c301816f021600f401c803b019e03441128013002a00444408ab505f229cc51c8a8715062a041c18c2685f300e40b781250152089c10d862b0022005400980d1019e00ec01e810b11022ad4312861f0c92180c11282f9147a157a55ac7c50f922c5251ec1250651157e11c855f06ee28f41cd8ab507a62b345648a3f15960e9c6a64ab594822b6455c8add15b60cf41d6910e947b2ad451e8ab3156e309e2f081c90b060c425e2c7f511e92ee615f8269049610fc2384881824a02a4113821b0c56189430f8603044a22045398a3915162a0c540838303921f142f0883f108206343fb87ed14fe238c475855d0b7623763bb8745151122060548227043618ac31486490c8a089417c882722ae2bbc439887f8f8a0c32439c2490649209e34b8770861b2aec55783d3159d0be6113823905c60e3c1fc416f844e049401e803b019e034411280a900260054018830d06620f841f8834f06a60d241ab91450436191430f86250c5218ac0b7882705f2065c08a887310fe0f4c6218c41031a30fa43fcc4f18a206346264873987630dc0c68c3885f300ec413810b019e02a4009801105f2210e15f82c5107319bc12b48278f8a1f2463f47878b06077a302c7ef125115160e583118c82210449c88ea85f308942a286050706072442088430fda1fbc449888107ba0be418886b998920ec46134605968202bc59c4545984a02bc61a430d844e04940b691290c8a16742d085a30b2e085410d80f5073e0ee41df83c7061a066408982130636))) (q (q (ReplayFast.packedGroup 6 0x440cc839f0426296c0558a9908570f141db83bd105621fa109c19907ce0f940ca810b007a00e406580a90026005400880030b7623147868e31045e027c0538079092e12fc2608f111e2e084c268832508fa22ec3ed8f13115a242c2158f0f0c6e0a7c43c442b8002159421542138216004c46280151e1a004471880cb0b7608bc05384c11e2e027c03c8f110a5200c40cc83e307ce06540b7803d007200ec0678213053e0ef4785855f1e120ae41348f190e663c5426b871915f5157e1899105015a2afa109c22f1a8e04945eb855f04260e1c1da83bb156e3c2a462c3070b7521e6268845509f63c5478c886b8e321ba231bc5231e2e0f9c1f1845509f63c5439a8f1905561c6455245f389a2004c00a8f0d00620f8c1e48b1506b211548978f0f10d643bc88c45bb80260654085811b1e16004c08587411e2515760978abe86e70f9c1cf822517ae30041c181c910821fb444983dd067a209c61d4199832a05bc085803d0072033c11280a9002600440cc8a5b148602ac0fb81f9015a2a6457082dd06e6121661b830f85ba0e1c0e4883f10821fdc3f6894311260afc16282490db61c2455d8aef0f8a444418783dc86e7046c6a28d491c620fe40d2c295047106660ca816f021600e40098015002200c40cc81a51e261d0478543258a46310c32e41a5824a032c08e81a51a46349c18dc30307f2393416e82631c960c9418981a994ae02ac54a41a5835208bc0d280a68427157c6bd827b227202b454e41a99ad608bc20a80a6834b1664294841508e6359c181827107f1066608d8d451a9238c411c82e3032f0a541fc419582de042c092803d019e03440548013002a0044018822b02da44a4322864d0caa16742d085a30b2e065c0cc819501ea069418d88c5001d069607a81d9076e0ef40d8800b00ee01fc21c841d1cba39d47388e6f062e15ac26a8cbc832b02a40d4800b032a01e420e8f9f1f6215740d241a9824a089406588e3226208e4006841d1f3e393c7d880a1053213140d28483090a06a41da821306ca1e547da41a99f660c5c2b38cb6834b076421c83bd1f5e15947d98317196d066601881252252165c2d0859d0cae1954322822b02da05bc085803d0076032c05480150022069407a812115a22b640cc82dd03b223140d8835903520c6e1fe83ff0a0906a617b80150022098c20e8e5d10f239520ccc22b02da44a42ce80f5033204820d2d1290b421674115816d019602a40d485f3024206940ec4197824a44a42cb85a10caa1914115816d044a032c05481970c6e0e7c1e083bb063603d446281b0863744a42cb85a10b3a1954322831b001616ec0ca431ba252165c2d185a10b3a1954326822b02da238c8988239001a10747278d6901420a64262848304260dcc18d48e3832a2376117809e8c6f44a42cb85a10caa19142f98637118b002c03f855c8c6f08ac0b6912901ea195c32281b303621e243de45f3a252165c2d0859d0cae1954322822b02da06a40908ad1032a027c00585bb80f2157628285090cda10f20cbc125225216842ce822b02da032c0ec82dd078a454c0cb80f5060604820ecc1d9015e02b45ee41d9980602ac6474197824a44a42ce822b02da06a40908197034b0b740d241a9a25216842ce822b02da0034084823905c6454c14a841d1c9d065e09291290b2e16842ce8657045605b40908ad1032a027c0058439032e0696115816d03330c0c8a9419784c610747d88faf1f2215941528c92832b393c0c9c3fb083905be0858125007a00e401d80cf01a208940548013002a0044018822702de066419883e1228a086c301861f0c4a18ac0d28197032606540d48a7915162a0c5408a770f8a0e9c3bf81d906960d145438a730eb60de42a4c7b104db458c1ee41d995161f14540818d14fe1dfc1d38a750eca0f4c3d88a7312860d4408c87f7150e3cec4748583082a19042ee8a7a835308941a6834710fe003c323864507f60ff423541a5824a02a411383e1043618ac312861f0c0608940d28a3915162a0c54087c50bc206340e58a7f107e21043fb87ed11c623ac320855d0b0616ec46e8a86834b0494054822707c2086c31586290c4a191c3229145066208941a6834706aa2ad40ec826d12de21fc0d281a9001d09b61f883e104da00345dc426d87e20f84136800b177109b61f883e1057e09b456d41d9844a34b45eb8c01181e0e0c1d68ab70c6d06660b78227024a00e401d80a903b20f0c2a4819912d229c40578a7d0c5208540c98195001d06662a481d9078e0f0c1df83b907ce0e7c0b78227024a00f401c80cf01a208940548013002a00442f98629042a064c0ca8199186a25bc5778acf15322aec43f8ae70f8a1dfc3048419118a19742be8c4915d61d7419c87b112861fdc49287689893166c2ca8ae3031a2b92462c6090f8a14942908ae915be1b7c2ee87b312861fdc46284a30d6e30de1178a8e883317ec2ff81db03ae106471b4c358a46452489285048be715240ec83c707860efc1dc83e707be05bc113810b007a00e406782250026005460791571a5a35ec3e283d3180217cc32186450c4a08240f1882722aa07940868119184f45447d945f3807205bc0ec83c30026089406783b91af60efc60783c71a5a1f141e98c01007a455c2a483e7044e07a409280cb015200540088215032606542f985930b3e) (ReplayFast.packedGroup 6 0x28418783e507ce0edc1de81b514ea186c2f8812f0cba164c540430f95b20b6c16287070e01084e0928d451a9208dc11a82db07260fe41de81cb94ea04bc54081c98b26065e31084330af10656291812502e628e45278195039203d40cb811d042601fc4288a7b0bd6072c42287f11192128c3588303046a0be616d829c842703d451e41c99a46349c7278d25046e08d4471830305b62a0c1fc8e4d0bc20f141db83bd03962a2c53b8a75107e1dfc18b87f712861ec20cac12502e607240ca80f500ee0be408e41c98a460f941f383bd14ea04bc54085930c4210cc32e846b0a0a155487341958a4604940b98a39032a0c3c53b837d039220fc42287f70fe2250c438842b0012027c05082db04260e4c25f84af0c92173c2848a830db61bec3848a8515161f2c3bf87b2885704940b98a39032a0c3c53b837d0a46047417c807908560b6c2f9442b94de029c14684150bee1ac4262430f871a0dba17cc5990a4645240508199882a11aa0cac11b0246002411c80a105b61054109411182de042c092803d0072033c11280cb0152004c00881950222066452d8a43015607dc0fc80ad15322b8441582f91a42347c68e842b05ba0c3c24283f9151e0e3c15f824906190be60098ad905f216ec3ed42f9948625bc0098011045e21fc4398aaf159e0be455d482b9486065c24283c5076e0ef441548dd80ee003a0ccc19911ba032c08885bb0026004471a87411c750dce30d865c836f0dcc18d41b5836e00240da48e387f6148c30d8637064a19742418599083d237618381989183186432e47018e02199239ac7d30a5e1cd243ccd2f1a620fe2324c6490c960fe2428c4150bee131a3f3c68f0cc916ee1178ad8833304440ca816f0072033c11280cb0152004c00a80110062065c0cc8009001a08e417185bb0fce0f941f383b7077a06dc46080ad11ba148c30d8459014238dc20f863710f1116630d852307ce0f942f884830cba14242828459057209e23f3c5bb0022005400980cb032a04440cb819904720b8c006800902de049401c80cf044a02a443987e71a4238dc68e83f9071e06dc4608637015a237429188508fcf00e40678225019602a40098011014214a443f81b70be2230405687e711bb29145588ad305f22afa460ca3714ae296417c8a5490ff0b8c1c782bf058a0dc412591168b831f4c39a45bb8062004400a8013019606540888197033208e4006800902de049401e803901520dcc18d85230b760f941f388c11c6e170443f48518c362142460c0a9019604940b78111032a065c0cc8009001a00c411c8039007a0dcc18d85bb07ce0f9429180a1118206dc30d85f10906141428483250b9a10d435487b90e1a1b3426248c18196066400480a1015204940b78111032a065c0068031002a004c11c8039007a0dcc18d85bb050e0d641da81a9118212bc79183171e7523060508497002644b47a383171e4d16ee29182e30026005400885bb1a4238dc68e83f9071e21fe0db861b0c6e214643f83248b77148c17180a10b7606dc2f887e78c36120c28285090b9a1aa421a86648b77125c1438013002a0d641c7912d0b760fe46aa84af1aa116ee6a784af1aa50dce05780ad227106660ca8111032e05bc0858039019e089400980150022000c0cc8373053e0edc0da81b10b4a01dc03f82391c720a1c14088690fce2304492848086e70f9c1f28197015216ec005807700fe347c71b83730b8221440da45c1876a38d40d483171c7d16ee1f383e5032e032c05481b303620eec2dd85232292186c28285c110ff30e443cc5990cb916ee1b987c51a5906660ca8111032e05bc01c80cf044a02a400980150022000c0cc829f05ba16ec03b807f1a42347c11c8d1d057e38e414383f904920e3c14081b510d216943f388c1090202b452b8a5907a629522ddc2dd032e06c411c838f228e35446a783f88333065c09280a90332002c03b807f1a4238dc11c8d1d05c60fe41c781b50b76214630d83250c6f17bc2f8841e8b770ca45484199832e06cc0d88239071e0b8c0cc8d211a3a0fe20ccc0cb01420e3c14c8198847f14a48a4861b090614120ccc5f10a520dc42e591470989065e07a811a822306540b7810b007a00e406782250196004c00a80110332002411f8a5b01562a640cb88e3022216ea0cbc2dd04721f6c0cb87db0c6e048a3edc3c5076e0ef443f463785ba17ce2ab82128b772374718423f833208fc004810b002216ec06588dc8637297c0558a9c847f0c6c1f383e5033200240ca816f021600f401c803b019e032c0548013002a00440188003000208e414388791e1a38c46a382990142125c29484af097e3c4454a837309a20c9431b847d0c8a189c23888bb0be609a43ed83091e122144152823e952b00e406782250026000c14f828110d21f9c460847d124b02b48ad8a5486e70e7c1128bd718020dcc1c181c90b3e210461d87ed067a231644983dc90f3042c00885bb032a0664065800904720c6c1f383df001a00c47a4431b833200240ca816f021600e40658013002221e4462822f013e38c469181250635231646e8d2690f3042c009801104720b8c43c81979a8a35240cb8e3090f3042c00880cb033200240ca8123002a08e41718213082a02842ddce510abf1d0472642139ad6393c6b38196833306540b7810b007a00e406782250026)) (q (ReplayFast.packedGroup 6 0x171e3e285db0efe19043b587b08b070e5411482dd07f20f1453687c5073e121452b8a630eca209c53485830e0e29840c68a650bea174c3c3865d105606842e38887228e131c41fc1d31e7520ae1ca8229184e07923c3c6130f8a14a42978a5d14ce178c36e864122221dae8b088e88e0f0e5411485fb0232078c0f38f3b00ee1054443437392ce089406581b706e6191432685930b3e16645318a6914c21f240c68a650bb3174c00781a10916173a2e9c395045204340ce81e286e7148c0cb8a6306e629a43e4837714c2063453281d510de10ae1178a5086ef0e5411485fb0232078c0f380770ab208bc2dc43738a461f443a481d50e8e29845328a6b0f8e06320eac22906e504ce0188011002a004c06880cf007600e401e816f0222062c0858125044a02a409981f703f202b42e981d50afa195c2c9859f0b3217642ae827f05ba08a43838ac3161a0ccc3e483d303be2b541bb842a8e0f0b74114812f15922b043e4833d0e0e06341fc82a9158a178c22c8abc8abb2bdc242855c83ab0b74092876b03aa148c0e5819704fe08a43c38ac3161a1f241e98ad507220edc1fc87cd16221d744144787825e2b2438387870f9a2b343ad88299ab635cc3efc1d31a6d1e1e11483f9078a0edc5668ab90eb608fc56283738bea0dca383c33d0f920ddc1ba41d585ba08a42428abf06661e1c0ea8afd0f920f4c569839107f21f3c3838afe8f0f0f141db8b0115e62b4a3b5c1251562065c2eccab3025e2ab4242c3bd0909174e0558229024a089405481b71526148c2e9857d0c8a193432b85930b3e16645508aa7153e1f2419e818d05522a8c2f18a9b09060c94263809d0471174e29180ab03f207dc092822503962a9c3e4833d032e2a8409781a90bb2174c3e78aa90e0f0e141ba45d38452174c32e45d98bea17ec551818d153d174e2c1833d0f92186c3138aa315561d6c11f8a970a6a0b8c1758a8d154a0e041ee8891112622543fb87ed0fde250c436892922220a342a2c7190ed508fe19e87c90a89072e3e88826826700c4008801500260344067803b007200f40b781110316042c11280a914aa072c14f82dd22b6121452b813303aa29a2099c111045205bc01c80cf044a004c00180010f920cf41e9823f14b202d41c8880f07f21f7c3e7882914d604cc1c28786890b0b7412482be847f0cf43e4822907a629641c883f90f9a1f3c3e98a6d14d6299c1d6875d070a1b74136911283ab08a43e8916907f1072e52a8229024a089406580a9036e44e40e581d50afa19342c9859f0b32232c5318a6914c229ac3e4833d031a0e741548a6503c6178c0ce81a1047e29720eaca5522b2148c4b38229083e298c0ea882714d21f2424241d592ce107c5318a5514ae075453487c907a629642e985698722148c11481e30336067c8a4914708d5075634b8b1505c608e20e5ca5522b208a40e58a69067a07542be86450c9a164c2cc88cb14c6047c5308a6b01ea0e740f282a922be178c2a4c4a114b907561148a5522b2072c53487c90a46259c20f8a6303aa121624285d30cb9121619e87c90c06186c3138a6514da1d6c1d884850a6a29642a2c3790efe152229ac22907220ed41fc448587620cf43e482e305d6294453383810dbe459220fc52304521884219865d08d617ec187c5ff083d075652a822922b2072c53487c914ae0f4c52c833d0a46298c2c181d514c20aa40c685d906e629920eaca6914ae298c3af810f07220754109c1d3033e451c73a41d58bf608a40f28fb3228e024c11c41cb8a46167c34b847308e2155c21988e3023e29845318a6501ea14d46b7818c831708a4092822502da44a40b98113022a15f4322864d0caa168c2cb81cb015607dc0ea82dd061e09fc109818b06660cf465d427f877a21ca0c5c21304fe062c3e48cf1025e32ea187c391076e454a13fccb1025e3332109cca7025e32b20eac22503b232446498993190a326419e87c9055206342f18c95191a120c2e781d3083a131a0e5c1252252165c2d1822902da04540898173037a301c602856917c630340ea833d0f9209fc0c6915318120e7c0d18bef03170de41ba411182de042c01e80390076033c112801300220444198818b039629e45e18b3f069e0d5c0fb8c330426317a0e5c331069a0d4c1aa8aaf14b6290c1878aea83170444198816f0216049401c803b019e08940098011090a15145278a39015607dc0568a7114fa19240c5838314e60d140e546498a460fd41f887c50f921f2c5458a87150a1c242f9c6910e65151619880a9069e0d241ab854507e20f844214545844a151405581f7184a2ce41098c2c8a8b2c645de8bd1177e2eec1c187c90752062a242c11107e20f84198816f021600e406780a9002600441a6834706a60d542a284848b7702a41f883e10a8b099415f4485844a06a424280ab075228dc52a821314d112165298a3b15262a9c187c1f704270e0c3e4818a832b02bc0568a52822305bc0858125007a00e401d80d1044a004c00880310222065453c8bc3167e44a40fc857d0b3a168c62b8c5f0bce1f242a24195822205bc0858125007200ec06780d1044a032c0548013002a00440188173149e02ac0fb81f9015a29c453e819504260c3c6908e371a3a08dc11a88e307260b6c0da842b876e0fe2187c013006204940b98a4f14fa084c291896900ee) (q (ReplayFast.packedGroup 6 0x20621b9c915067b2514424433984ce08da198c08f001d0c96320876d0c0a23b2187c46508350c363fa881c85fb210449c882e85f71fc448c42a98fea217a13fc079001d08fe07b800e846301fc0074213812e003a0fcc41103ef227c45541df85b2147c38f41d5871617b43b687a1124e072e49c89368393239c45341b78fea20da0d4c7130cbe1c420cfc06d08f9066e03d81ba833319b40854197800e012c3ea818d92621fe20c5c85921de10ba0b7c07b001d04ce3e686270cb90446088837f06f62d42088cb4d07122dfa087c6051129042e1fe843e807b14a40cc403b807a00e401d80cf01a208940548013002a0044018816f022208a4085833107ea34a40878a4f14f202ac0fb81f9015a29c453e86490a4604cc53f81970afa191432685930b3e2a04543812f031a29d454183450552178c53d8483064a131c04e82308267148c4b483f5045217ec2cc865d03aa189c3108a8315162a040978a7506960d145438a730eb608fc53b813307d22032087c5bb021d04ce0cf819b001d043e1a38d29024a06540d4831b021e02ac0978a9903922a82087cd29032a0c6c1a381a906aa0d341fa83e90662089452d8a5514d21f241e982fb021e29842c481df07022944099859314c606341548a650bc6068c2a441338a46259c20f81d514c60634532410f832a0c6c2918967068e06a41fa82290bf6166432e841f0c4e298c53687650ad2043c10985fb069a0fa411481e50472024c17e4113869e08da085c11102de049401e80390076033c0688225019602a40098015002200c40858113149e29e405581f703f202b45388a7d0266062c3e187cf0fa23cd454381b7090a29fa0dbc7d3150a04646908d51082a08d453d82990d6635620c5c39512d208a40c581b714fe065c322864d0b262a04097818d14ea2a0c1de85d307f20b6c18682290b9e07942458483014506de1ca8523045217ec2cc865d0c422a040978a75077a0fe416d82348267049453981330f861f3c3e88f351afa2a1a099ca7314f2148c4b4818b026629fc0cb857d0c8a164c2cf8a81150e063419e8a830552178c53d84830a0a142421a8700832f29fc291896903aa065c541818d150104ce53c85990265062e3e4818b150d065e29182290c4210cc32e830f08d5062e29187c50f962a2c542870905c217ca099ca790a4608a42fd865d0c422a040978a75077a04cc1fc82db046105b603b80a282670e6411841138452049411280a902da44a40b98113022a15f432286550cae168c2cb8bc31866315c62f8c59015602b43e4833d025e06346148c55055230f462d85e50bc60ef46308c53073a120c1fc850905660cb2085c111045205bc0858125007a00e401d80cf01a208940658013002a0044018818b026625bc52d80ab03ee07e40568a9915c20b740cb839503960fe40db83c5076e0ef42be864d15de2b3c55d812f15ca16442ca8ae315d61d742e38ae70ba609fc186c1a1001d09fe2c8841d1f65072e3e187cf0fa22bb457581cb0232121457141cb8fa62ba43e78aed1a4235246a8822f00ee2a3c05186b5098235620dbc39505ba08a41fc83c5076e0ef45778acf157604bc5728621036e2bac3ae827f15c616242e38ae70396075213fc395045217ec08c865d03c6079c290807715b906de567822912de1d2457181b7083219740e5c5250a422ba456f8c3706f645b20dbc41d060e3c320cbc2dd04522abc3ed819707f21f0c3e787d115da35f4575419787220e7457687c704fe0c32099c0310022005400980d1019e00ec01c803d02de04440c582290216049411280cb015204cc1ca81cb03ee07e405681970afa191432686570b26167c2cc81b705ba15741fc83c5076e0ef4251837315862c4456a91550b8e2c242e9845906710dce1e283bd156a0b741ca812f0b062b3456485d308b21d6c19cc42b0342221a0dbc0ab024a08940db896b15422a9c54f87c9031a17645514197815a07e40fb8125044a032c054837306721f0c3e787d106ee0f9c0cb8afd15fe2bd4242c58909090f9e1f3812510e61f443e6854515862c448aa88288a8b1f443e687c30ca204bc2c18acd1592174c3ad882b0fbe356a251cac1025e2c0a1bbc1191a4235246a8822f00ee16e219cc2dd072a08a409283f9078a0edc1de8827156a0ddc0cb8b0115a62afc57e875d06721c1c57a85890b8e2be42fa86190cba14a42978af115f6178c32088e911d623b43fb87ed0fde250c4638929222215142514377872a08a416e83f9078a0edc1de8827156a157429181d506ee160c5618b0d16222b545818b090b1245542e34583825e2b040c68ac486e707e40558125044a032c0db819715420ddc54f857f06e61f0c3e78aa9090b179432091770a950dce29181d5154606343e387c915521d1c55341cb872a089406580a906e6121452b81cb0c8a19342c9859f0b32298c5348a610f921d7c0c68a650ba610ac0d09147107e39d2215c22903ca173c7d98079228d072e2428a570856297c0cb8a63039629a43af882914ae298c534875f0f92148c0ea8a65031a1c1c530442b890a295c2c187c30f9a1f3c3e887d314da29ac5348a670c260eb419c875d0dba44444a187f711220f741c4842a8b07121452b82dd072a08a41fc839f078a0edc5368a590c26160c4138a690eba1c1c53085890f0e171c53285f51181) (ReplayFast.packedGroup 6 0xc547534ab781c2027a491c07701ea074c47781b3023a04841b5836d044e248a55aca8b081d2ace00f80130fc12ac62928730955f0ca41294aad8d522462555c7190d012a9e4088868954711940c94809901222a2550c10b087a134422090c908f9091e18e802b048d2a7e3f58280953b115c0c94a9b88a210ea54cc2ab05012a5e24b86be909313444244a9589a207a40644a93854a009c1234a91805e10ba547c193083616442fb865c951b42ec23e4a8b913e001a3d5c7ab0f1d2a1e152828095070c1c19c4a7b850e29ec53fc25b046929ee24b86b7083611043404a79889a379a539ca5314ad29be14f8a6990d20a02533c33904ce0c1412a8257077a0fe2531c0130fd129860ff80c094bb0d1c1944a5386d6294a52bc6a90f2a1e4c3dc87a707f12956180914094a70db41fc4a518b46047a522c3030471290e4938a3d83961e7251dc66f056628e61318254932712fc440496b85ee08ca4b4c499002a103a4b3c02d085d2516292894491f323e421d494585d617024a1c4990a8242e249cc55b09a2042a49bc01f21ed24ce403886892630aec12a492b853e0962494c7a50f25249600e80cd00221f74402808a92470d3c1fc4921803a377248dc077228d24661fd8664921f0bdc1438238921b1aa41fe911a92170e3c14e490591e22532360c28b093a1b0247cc4d108f923de23e88f58882125c20d48f38fb242b421748ef80ee03d40e981b891cf127423e48e58e361fb617d88de8f9b155c44043f584420fd20eac7c703a91c063e687ec863708843804195832a0c6a413c58b104d1fbe3e387ee883f1f2c20f454580ee15123b6c7c90ed9073e11081ce839b08840e641d1844207423d8c7c50f611ece3e287b281af089406b47698f921da23cdc7c70f35037611280dc81b3089406c471f8f961c7a0afc22302bd056e111815a82bb088c0ae479d8f8e1e723d0c7c70f411e663e387988f3f1f1c3cf471b8f961c6a45ac8f311c9223e47988b4909723cc42547e9911e1fa2412c88f1049202644788088fff223c3ff482391ce208a403c8e7100d1ff647387fc919f246c4674871923621c23a1c92b0e85222649c8888907b243c41e4821921e2082476c92312092016491880491d724cc47c47fb92661fea474c93111ed1d0e49087428c8323d432048df91de190244cc8ed0c81225e475864090a323a432043dd91320f723eac89707b9001e3ea80068fd31fa400347d98fb2001a40ec3fb216507ee10f81fa81b7089406d41fd843e07f228dc51b10391fde3e687f68fa31f446a5481b845a206a3f9c22d0fe51e1e11587868f870ffc3e147d3871e0be235ac2250d69077e3e581de8c6f0fec31b403d8b3200f23e7c52910a103c611680f081d708b407540ef845a03ba0f1c22903c5106e1fd841a81db08b407641e1845207820f2c22903c912461ff84908437089c10d4217844e085a399c7d30e651cc63e987308e5f1f4c397472d8fa61cb220bc3fb082d10f61fe843c88730ff421c443b87fa10ea246c3ff091912561ff849482eb08ac0ba4171845605c2247c3ff091d124e1ff84928f831f343e047718fa21dc210ac2270429086611382188f7f1f343df47bd8f9a1ef23d4c7cf0f510c3e1fd830e828308ac0a045d38bea174a250c3990941216e495885a91370f743208bc51135224644883dc913b0f7444e889a919707fc06148c98cda13fc08548c780ea037c051484980f62122286c5070a1a411c460c7412125143639e873f2065141e39c873b0e6e40d2164c50d0c8e141a161c2c307c60b2243ac94510e9062e017818a8fc31f8400341f983f210b2408c8e71021229e47388a7082522de12e8244915b42b44314895837e158c38c8ba6912710c43748887915e2216491890c91074294450487f848e1f9600387e510ad210e017884290df1594016885890db03dc0ff815290bf00b42b5885890bb42ac48648598862213600388ad12661f62424c1ff0191211e45d86eb108b24cc4854843a1e2091a420c497219920fe330841a906f1dd466e483580e6431a418c443081d1f5e3eb82829057005c0454829815a02bc5ef480f800e43544074827844203fc19f815e903b1f2c16b867b0e3d206e17280ec90331ba423e87f9a18a24423fbc61d0f8111be311857088db11b432a846e8feb14a42f8865c8e3b1f2c38e47f38a6203b20f3c22903cd1fc6172829c8fdf0e2c3cf47ed8c560f1c3e0414182820d243c347e38b261884291865c8fbf1a8c38a43e78c820f9c0fe47db844a021c2f581d0870319041c0815a8f8701e424747878b2e05c2072c0e504de01620c5c18b04890d061a082608ed7207444e88b68e272474388c8f310351ad616c851f01b10fd62f683f50d6a1e82383c3fd08ae106a380c5ed07161e840e686b5927e195e47988468ca3115c02d45c78b8e2ec45c08187166d171e2e38bff02f6337a324c415099d17ce3fa884c8bb31f8c38f45c7830205e461045bb88ae015a2dcc07b047d16264198583923621722b4c0f711b915761ee815d112a152649588308a8b03d400744a3912a0f72087c76d021e0f72245c22302be0374242c8311256205a235c7f311bd11663fa8884887f251444143118622073a215c8f31069107e168871e883301f400743f5871607421f3c33d11d10f4e3208381906224ac47643778fe2))))) (q (q (q (ReplayFast.packedGroup 6 0x15ee1a1858f02ba121624280da8aef15ec3228576a32f0ff41ff86210a0a19542b851958c2a184c4c483c713b1464e2c98570a32302ac1d781fca31f0ff41ff85230a0946361a382dd049209e28c5c3430ed14626315821a9bdf009c00e8dee907f12bc41f51878b32164421e51858c86193c2845183852e0a441fc5181851e0a541fc517f87fa1a9c3324f0d80fa13cc248441d87fa10cc3f1841b0bee107257ec10b0e1e06a43548f0c8e6b1cd457e85c0a2fb19c47a3810b0b2611ca498c66f126145ee89787330a6601628bcc66b0d3945de35584f9092145d61918258904b209445451738cde099c6908cb1147608dc15c811317ad45c6133866b15f208dc6908d4784ae0ef41a28bd68fe7351c4884113822601543f98d26a2db11cc21e5165a2ca45ae8b584d709b6404a8b5d02709aa406a8b4c3c70c5608624a2c66f128945967698ec909a63b2a8b1c61d0f121ef28afc59f0b361072385c70b0e2a0b8617085c0a2b7186432e85930b2210723f1c7e30c4210742c8865ca2b32204249841b0b32186c2f785230cb943c630c90f0a2af1c6435f51558936103a8a9c49b151a104a8a8c5ff03cd453e4548825020d45162fd81e6a28308e41a68234a27309cc11b5133819a0122897c52f0e6544b61339120a24b19bc15d8258a247405c2229008a24308d41c98236a23309a43358256899b148428444c9899a193c2645115872a08e23ffc7ff1151202e0c6880aa2271114207510f82ae012a882c39b07f143c62c987f4a1df135c24050d5914622f40cf50cb8956114c32e50c78902448405a50b989a2032c06250ab85c60e3c1fc4fb3845a08ac13380549f6344242ac4faf80d61fa27a4c22d045601527a3c67108753d0632f86d70da63cd629587329e4314bc39649458e1a1c544a282549007022c02487fb10053c7624c8cbc8ebf4294856802f15221d7c1224f19862632ea78ac07501be231c050839903c53c462ca87709e1f16442ba4c338d52300a31dc6330c7218ec3bc83a718650cce1d083331189073e2f681cb221a1e7c1b381ce827b04f40b84f0d8c460f043de4c93895a324a784c39b0d9e1ea2738c5a306ae05d272ac2ed01e1392e2d181708ddf1b1437787309c67170439887a90d0e445a17ec2fd02b538c61458ad5126632aa6f5c6670e421c3a6f3c0a501420b940774ceb824204741a7912897af33ac5eb492399d6248a533cceb14cd29ce6758a7294af33ac52b4a8f99d62a3a529cceb14a51fd667587f48fc733ac3f148e399d6238a29acceb0a691976675865c87f333ac1fc478782761e1a6eec1691ae5366e54584109b1700a42164d87892e13442484d819ab6307a6bec17b16fd35ee3408a7f0d7d334e279849497b30ecc3d94131a20204c2590c02b159129265968129149128fe590812b147d2f565c88c1102f2334a58dcb1b17b206045ea4d7381be015a40fc81f020d35be1b382849ad715ac18e818a9ad32f2c63280ad1421359e12d8242919701ec4654d5b99ba05e45d74d59920222e26aac28b153d354645e90c09133181444c47d780e61f5a6a7c07703a602926a6c06b0165352e0e980f50241352647686be9a8f204405a4d45954e02d25ffc77717fd34de03c84af092134d61558a9e9a67135401490f5033d34c638c84d319c53496354850c99d733ac39c8d249a5f1d5c3d84d2d947a225a694c38b0623021c1884d2784ce016a692c7411b0d348e0fd85f30c81348613382349a3f103c67ac89f10c12a7e0398a9e99e343cc47f4ceb9b361cec6c04b1584b62c5266fc6a30cc92a7e54f847c99a332d438d4cad89e632b2667c2ad004e090a666c1cb112d332e8658868997b01cc23e492580c2249265dc7e5048932e600890f6996b0bec4a54cb184ce09520d7c1af001d32be3528918995b1a9c03c84b5092132ae0328280994f008c62f4c998886103c64ac1f70859324e3538490991f24fc3d0434b86961dc246fc22511be22641bb854901b60f540af40eb81da03ac174805a991b0e6414e4c8580a60d4c0ba4c7f88a6064a62fc84d0859316e06480c318a70b7c0784c4f88e6191c2ba4c4d89a611f2624c3450651310e1348af904ae08dc1a28c3b877a0ca261cc4d310b130de10282b7019130d62cb817498671e740e588c4985b3c0c0098ddc95a3221445e886500e6135c1558ad10501309e87c8282984b06fc0468c0f900a1f72558c27708ba2b4c11a843b05ce2ac2606c6970ea5300e3338664980319fc53fc28714fd2f8e171829c97bb085c0644bd787260b6c1fc4bd18cda10ea5e2cd351a660fe25ded0f9050125ae12d896a97732bac175841b176314ac2e04b81893a126472e4b51800e227c8584b398b3a05c259bc2e70e612c5617b8236961b09dc11b4af98cd62be2584c6050ed90cbe014832e960300ac1224aff888a37aa57ec5250875298e0108a6295f309a412a426d84da1eca579c44d12d12bc645e847e95df0d3413c4aeb8e6a0bac173823495cf006c545894295bf09d456ec301046d2b6e296881a95ab0a2c0454ad384ee117434e4a9f953e230a568c47d0d6e1ba2567c7eb12252b263ee8ab5117a23e2562c4e915352b0e3c9878f07821fda47bc44512d10cbe26a88f686570cbc1f0832a91ef23dc21648418b4a2102560c18701692af6545841291f3110447c4ab9863a) (ReplayFast.packedGroup 6 0xfdc39886f702fa304c0638bdf0a2e20a41d18d0923e50dd6532833f045a089c0bc8a0705aa01041be821d0cb60fdc3e283a706b622741ee81bf129e1c4406e862f0a3e1ecc60d86db0e6103f6113810f02f2299441b837501fa0d0c19d8c1d17ca47d460d87af844e08a40bc898b120a171c1168a070a3e0df432c83f3043a1d1c3b891f7183e1e4433a8da70f3a24f449f82fb11e21ebc8cd49058cb2192c1f983e50ddf477c3b840fd821e05e4113898b045203f41d183a1074e2f7c5f585c703a309240e886570dfe192c1f287930f79195e1fb83e50581074632583ed0ca60f943d48781240a1f020bec65b07ee1be439840fd821e05e41ba822d044e281c41b821d04520fb432d865307ee03f416982cf05b22c6c5ef8c1b0dde1cc45d686db0df61be46048c130b8e1e5428e86130f521ecc8fb890481fb043c0bc822701fa2f94532822d140e08741ba837d094615241ee871110aa195c44e88e1128205f4685874b182a179c3ed40fd843a043c0bc837506fa128c2a48a6501fa07440af47db81fe057c3ed854b006600e455a4d0b821e0df40bc8837044e47dc5d7c79d183d2eb632d83f70d2a170242ac0430a3a1d660af868f837e03721bac2270f961f2460d91f518390746113810f02f208b4503898b14ca0fb432d865307ee010c60481d10f961f1c60d8e33183d0746087822702f229941168a07006605f401c87e91152010c604803101fa262c1be88370cb20874114865b0ca622741ee88e10cae1f6c5ea81d1182a103420a8d8d08e61314347832d8d5a19920e8c65b0ca6179c0e88083099e10042a5410f94ca08b4113821d045208ac59789fb074a043c5d7832d0e8e1d145b08123173a0de419d81010b16342c1ad8b4723ea2eac16c837486b7010416a91b102bd0cb632983ed0452043c5d787a9044e2cbc1d28a650cb60fdc5d683430b1e21542e08bab24021e04196837b06f20d6c5a78b61045e2d1c33c8d82865b08a411689fb0a3e0b642c783430f92087444e889107ba24bc19e88750e221db48c5867717120cb4114822d13f6089c59786590cb6185430881f3172e2e9406d8433006211c2196c64b07ca1f0436d8229045a27ec16c8227165e25fc1f9875916d648145ac919101560abc092823b065948163828664a40308a411689fb07ee196c0878baf14ca2eb41a1858f10aa17045d582d90f92089c59783a5106e08742e3861706ba22744a78d2e90ab08a45d687c90ca60fb43d48227165e0e9411689fb12fe087432d83f70cea30cc3b68731125e2eac16c889d06f60de45a78b610d661e5432f822f0d351ace32583e523bd043e1138229165e0e9411689fb14ca196c3cb837f24022eb41a1858f240a1e443598675021e0b4c16782d9169e2d645d586f9166d043e2c783430f8e087408746b38f2e0d0c2c792050f221f1c114822d13f6192c10e865b07ee0f942e08bab05b2147c44e86b310aa482636d87c08d6725043cb8791106e1e6c11483f70cb617045d586771712250411388370d662f543ce86590c9608a432d865307ca17945ce84150f821314267846900f213c48dc52058f8e08a411689fb044e2cbc41b864b043a196c1fb83e51b421ef42e38617240a19d42e08bab05b21c64136520584521f1c11689fb043a48145d582d9021d48161138229165e185c32d83f70e621b6c3d98b09129148063cb8a650cb20fcc9008791240a1dc2903c7491739481641b8229045a27ec8da8d19008601045c48697168d46d6116822b236a1a5c02a520380ba010468c52018f2e192c1f287c10f7a1aa43c948378c960f943b987bd106d47f610e91fca3ff08b41138a0305b22fe25bec22704522fec0bd8b7c9afb089c1148d7c9483089c114822b148205ec52c51fd91e224b43b451fb8d6a06fc0ad51f9975a05e460e51f782f217b460f4a65844e08a41158a6502f2292a8fac65b07ee1a4c2e04837844e08a441b85c6a3e7036c1bb87d4906f194c1f687730f5247c43bb8836a3e3089c114877f0ef236023bbc22704521ddc6becd7d17f947be2578d3709263c34471841aa3db473c01788b3085947ae1e287050f8124a62f88928a2db47348b64a8780d62a1a8f4c66102dd479e1a7811723cb16740ba51e385561ba28f0c5f503c9477e3de8c330f8105260a48625042d477602d80eea3b702748a851d985ca03c28ebc54d0aa619728eac4ad0925474e0cc90f117a1474603787e8a39f00bc3f450c789ae0ab486351cd887a148c0854d459a8a0a128e5c4930a4212525a8c07316a1472635287a30f251bce37985250e65471e22b843ca227005488951c5803a135c87f51c3918612028e0c53f024146fe2f881930a52456a8dec09b018146ee257848e88f311e420951b98d5612528dbcc930c36124a874c65b0ca613148db4005800a10c4874853ca36f08b411480a0a36b08b41158056978b2f1439c87411b0946ce116822709e6030a6bacd750e6e35c25e2d1b3045a089c114805f00d634f40328bc5236a02825e2c3f307da0fdc1f28bc4a36b120c06151b380e636428d8c549094546be1c5879ca35b063400351ab8692095a8d4c34d068a095a8d3c299047146962f786190b9d468e0d885f503cd468622e843aa33f015402d8531103546761a28236a1bb136c86e519b85b2147c38e519987fa0ffc37b85250a05)) (q (ReplayFast.packedGroup 6 0x7c6113810f06822fcc36d832501fa29040938b7d0b1e08a459185e1043a0dd432081b7061a21444668343045a280c4c286590cb647fc0f88855070a2fbc0188471084219b427180af17b61bfc3324341844e043c4c28340870b06dc186875886eb03f4113810f130a181c5f981f506831bf4381866483e319d4087822701fa29040938b7d0b1e0d0c1148b230bc2261441b8baf1afa0e2c52141d18cb60fdc37b8730824f0c94113810f130a03f411481d103e2049c3048340864b089c08789850452196c1fb87cb0f8a2fe42e386b30b8107c6113810f0452261407e8a410cb20fcc2c5858d17ea2fbc48285c703e21dc40be91ff044e2fe40e8822d14060fdc1f286750d2e2f04020833f01ba205c388885b123a097c38e823b0db61b7c1608bda83e3089c1168a0304522c8c32d86530106021c3248bf082fb196c1fb817c83a3089c1168a030cb60fdc28f851d17f22fbc0bec6910b81049e07e82270452043c59185e1045a280c520821d0cb60fdc47888970c8224fc88688db061a06dc0938bf90b8247d43488bc117de0b5419f8854824f03f41138229021e2c8c0bf85e1045a280c520883705b2089c1168a0304522c8c8d78bfd0e8a1d1c5fa8be106760e0c42a87da821f03f4520822d044e087411483ed0ca608ac0bd860b13e6049c2e387c502fa2dec28f810f0f521e5435681d116fa1d143a38b7716be048c2ed858b0202225c6a988db0b66151a0e8c65307da043c3d481270f2a1ab432f822d045203f40bd89f302fa2dec28f82270b8e1f143058a410cb60d0c2c7832506ea19dc5b881d1045203f40bd817d16f6089c09385c70eae07c21bac21d1b261db42d58898864b1d9c116822913e62dec28f821d0cb6194c33a86990eda24b447881d18bba176c5b990b716ed043e087822d045203f40bd89f302fa2dec28f8227024e171c3e2860b148220dc10e8d7d0f22177c6d08da50e32367c0e88b7d0686163c19241d1845a08a44f991b51a32010c0208b710d2e2cf2087c22d045203f40bd89f302fa2dec28f8227024e171c3e2810f0c16290441b821d07da194c36d87b3129a07b43d48d7d0bbe23c42c781d116f907b6354879483a3251c0e5894d043a08a42ef879d11e20e142c58b5f0e922dda0bec2270452049c2e3810f045a03f40bd89f312f2182c52088370cb60fdc11587310b821b6c33a8baf0f661e444a4860502fa2df48fa869124062cf20bec3430b1e1db2093c22d045203f40bd89f312f220dc113865b07ee049c5bd87310b8205f437b8b53018e02ac6198d42824f043c11480fd02f625e432c864b07e60f940f681f5024e1bbc5be41278db608b4114817b13e62d4c055851f05b21f2c0c2860b148208742c781d111e221443208877123a0cf418682af0e3a464406d86790252049c58080390fc90746114822d044e0fb432985df0b522dfc3d4878103a21c0c0638d3c83eb192c1f287c083db03f432583e503da1f020f8c0fd1482163c1a1822d045205ec4f9851f0f96182c8fe41ed82f61bfc38281d1845225e4332410f845a08a407e817b13e625e4520822707960ecc0f881ed075e0eac2e38b5316c605f44828b7b16fa147c2bd804103a22cf207ec227045203f45fb81f519b2043c1d983af0b8e05f4645410f845203f45bc822717ee26b432d83f703ea336439885c1175e356c1c585ed0db608ac56b810f19b6163c1a18375045a287c41b821d183a171c30b87b3129a253c478889d0a2e0b3c66a86fb1915307632d83f70e6208b450f822717ee08740be86f71916335416786150a2e226a5ecc61717b1290e521876c975f0fb43298c330f5107d611580fd15ae043c66d858f06860dd41148b79045a287c1138bf7043a0b6428f81f503de0e0c1c381c1038a32a4641848b175b01041178c5083eb26b41158ad7045a287c1138bf704520ecc0f881ed075e0eac2e3857b191632cc35980310082463462841ef83de147c16c889b07ba070c0e3871108561ad40f5815a83df0b640fa81f303de0f74388842b23f5043e1ba80fd135a08ac56b8229045a287c1138bf7106e2ebc087833f0676314465491f5120a33642e3851f0c2e08ac56b822916f2089c5fb821d0e921d1c66b8d5b0bce162c696437581fa26b41138bf7106e08a432d83f70f961f143e38d0d19b2171c6ad87810e621bc4332410f81fa2fac5d7810f04562b5c1148b79045a287c1138bf7106e08741ee88c50856072c5d68c510082209c1ba8cd6975b03f45f58baf021e08b450f883723ea2eb428f8cd897d726b41138bf704520ecc1a04baf845203f45bc822717ee0e0c1c58ca90e8e356a5d6c22b15ae08a45bc822717ee08741ee88c50856072c1ba8cd70bce162c07f889b03de056a584c42b0e22163442a43758e8a356c2f6879c821f08b450f82d505b231448fa8cd881fb20dc1168227043a2994087817906fa281c07e86390c66162c2c6858f182a302460e837507461a3c44e82d505b22f345d68c1a8d1f089c19d874917c90e8e11389410e8a2eba1bac227131608a41d38341920a171a07ec227021e05e41168a0713160df45328837045203f45e6804105aa0cfc1ba85c70746306c28f8905183a19e41a080dd1612205a1a0c33f05aa01040df815f1066160c1a0435b867e0b5402083dd06b61c4434743a3845a089c503821d0cb6) (q (ReplayFast.packedGroup 6 0x2f5436786cd0d6a1bfc3cf81f50ee6043c36d87be838b08b4113862f038205e4503837d01fa1ac411485190a3e2f5437f86c90d9a1ad458d8085039d070631780fd045a089c10e82290cb60fdc11589ad17ee2b5c50f81c1038a0e0c35987c90b1e47240c585c7076607bc66c83870cea1ccc35186f519aa1db637986648deb0874317822717ee08b450f822b15ae0e0c35987c90b1e07140e0822901fa47240c585c7076607bc66c86170d62145c05681c705a6320c36586b50bda23c464741c78faa226c1bb81c701b1122e2f687a0870f1f2435881d50eda337449786cb113a0b4c64143838c5e2fac0e281c1045a287c1158ad7044e2fdc07e86b1043a08a48e4818b0b8e1f141c18cd905b207bc44e86330b16250466b87a10e8a33721c1c227045218bc07e91c903161bd42e341c5838208b450f822b15ae089c5fb89ad0c5e03f4358821d04520f5c1a1833b0d6632a448285c70c2e1d1c3a486b519ae17b42c580ff0f420fd449f8085010e23c46418bd50a3e1b3466c41c18c5e03f41e783d1070e07141c181c10716320c6548cdd0d9633643ed822d143e147c1158ad70916162c2c78cd70e921aca3edcc83195208b450f822b175a2b5a3d6c7a10a3233322ecc2d90a3e17623c0c229045a27ec5bc862f01fa0b4c16c8b4f0d961bfa3acc6c90eed1bbe28f87ed03bd035611382290c5e03f48e48759020205ec0c585c70c121f141168a030bc2290410e822b0e8a1d1c0918bf517c2162c07f833b01a904063178759148203f48e486b1045a089c10e8229045627cc591818b0c16171c3e286ef0e8a1d1c0918b7716be176c2c5833b020203566ae85b70b6a354c2a386a703a2238446d8d1d036e225c06a815e8ddf089c1148b230766182c11689f3148219641f9822b1afa1ddc2ef8799126a24f48b082fb0f661b6c3b8867503be2dec34986910dde2cf23acc0fd239218bc358865907e608b41138229045606040c389ef146e062c2e3877f0c120e9c3ac8b3506fe1e6c49a893d22c20bec3d986db0ee219d40ef8b310d261a443778b188eb3089c1158229146e1d143a3812316562c7c382c1011ab91bfe1138229175605e460d46df844e08a4317864b07ca1ef42e3865907e61dc453280fd045a08ac39086930d22017437e86df0082011c51346fd844e08a45a3817917991bd632c83f30ee208b450f822b15ae03f439086930d223144377c05d00821b7e68c8d170f5a3452359c62f0d66336a2c1c2d500820cfc3ea858304c11ad6317822704523602359c227045247e234bc0790925194e011842e8c9303f435287950c960f947ee866f0f8118ee33389188c5f03f48e48227045206d46ba45ab8d461c84333870c864b1a8c601426d8cb60fdc1f286f50e6619ac16041f585b21c6a0f8c2d90a3e23920f6c6a703a301e425a84928317192c1f287bc831343e4655417d84ee08d207ec227045206d407e8d710e76358a093c4d71a69043e087877b0ef23082087cbff17ed03f6113822907da194c41b80fd021e061c0c081d103161b6c09385c703da0e9c3d487b3166a251c2ef837f1479049e07e810f030e06040c58229044e049c59881890c960f943de86a903e208a4113817c83e308a4116822713de147c16c822b146e19641f986670cda19bc38287030ee22c740638b29166602bc6a08d3b1a7e34e433b8679005e1d7c6b587d9007215ea0c5c64b07ca1f040f8865f03a208a407e810f030e08b4113818113de049c598851f05b21f2c1158a37106e08741f686530b8e1e541d387a91b42369459a87190bbe0dfc3ce8d9f127e2504335866911e222746bc8d8f0b0a163419f8337031507c60e8822901fa043c0c3822d044e06044f781271662147c16c87cb12ee08ac51b8837043a07c459a85df06fe1e7449f88f10b16163c5958b330e92241458f85c7067618ea0f8c1d1045203f40878187045a089c0c089ef024e2cc428f82d90f9625dc1158a37043a0fb432987a903e21d1c3a58b33165619941a1858f0bb61e0447885c7074e0d741ee41f18ca60fb43d481d1045203f40878187045a089c0c089ef024e2cc416c87cb045628dc41b821d0cb60fdc1f28b1f06f20cec0fa85c70f2a0e9c35683dd113a1c444a787b30dbe2c7416280a90d6a020c265829d164e022458d41d181fa08a4113864b07ca18242e387c1021e03f40c38181044e08a430485c70c0e2ca438186fd02fb25dc332412781fa043c0c08187044e08a432d83f70e62049c30486070b8e1bdc594412781fa043c0c3818102fa049c113822912ee196c1fb87310b822ebc59a837f0bbe1f1c41b821d1a5905f6113822b045228dc2c6858f164a05f45994127821e089c07e8187030208a44bb865b07ee1cc42e08baf166a0dfc3e386db045a27bc1158a37106e087431785170a3a2ca459281d10df605f42e38b1d16660e9c167834304d9043e07e8837045a089c10e822907da196c32983f71482043c4c28b2314060c940938b7d068607c4317851f0a2e14745fc8bf317de1cc40e886fb1c661b6c2e38bdb1afa0ec4167838b04d907c6113810f01fa29041148b23024e2df42c783250bc208740f885c70c120dd6478892d06831d5c8c541f18c960f943e0832501fa29040938b7d0b1e089c114810f1646178410e837511e224b41a1865b07ee07c42e086750ed9) (ReplayFast.packedGroup 6 0x3563778bf8810f043c01e862f010e05ec113818117f6178407e86b10452196c1fb91c9031603542e38d7d0c121ddc1c587a1126a458408083cb23fe1ecc34986db0e650406043862f007a06040bd822717f603546be838b0bc203f435887a1127a0bec087822d140619641f987710cea1a4c080871f17f1043e01e862f010e05ec113818117f608ac52c822d140603f41148bc1008247240c580d50b8e1ddc7a48d188203147c28e8bf90d222fba043c03d0c5e040404340cf80322af2043c22704522df40c38b32807b18bc32c83f3045a08a40438b7913f600f416a82d9168e1bfc06786b30d261dc2067c0fd010e00f4317822916f208b44fd82d90dfe033c16a8b47059e2d641ea8227165e08ac52583f307ca163c087815d024a04a44398b6a821f021c01e87810d6a08a411689fb05a62d3c07e862f16f20b6437f86cd172217a41e886b1105e072c0e1879e81a707ac0f983d302b9033e114822d13f60b545a382cf16b20b4c5a7822b14960fcc32d83f70062010c06980cf17121a5413c873305320aec68d403d844e08a40438b2f0456292c11689fb16f218bc01e81c103d6060c1e7837b06f22d3c5b087470d66163c087815d008208bc5a3410f81fa08a4043803d038202a41138b2f045a27ec0558b59015a2e5c0e38b7903060de45b087470d6618bc1bd8b4f0d961bfc2e381ef03e6043c1d286b1105a20cc8b082fb04da1c7c33c86fc8307089c114862f010e00f40e080a9165e08b44fd80ab16b202b45cb81c70b8e1f140f58b79074a08ac525821d038a0b1c3598183094615240ae858b0e8a2e72163c58f068615720e3c3f707ca1c2416241c583de08a40438227165e08b44fd81c101562d6431781f3015200f45bc83a50456292c4bf80fd0c9608740208b47038a1acc3e483431122128c8b08605038e1a9413685c723d61992136c22907ee0f943d887b30eba1b6c5b58249058d07be1148087044e18bc0f78b78838308a40438b790c5e089c0e081ef8ee6062c3be85c6838308a40438b790c5e0d741158229010e292c01e822d13f607040208b4700862e240e286b306861f245bc8227165e00c41d2897f01fa19641f9821d0cb60fdc2518605038e1a943f384711fc609e20e3c22b0452021c52581c50d66163c113862f0316462c3ab85c6838b08ac1148087149603f48e487470e8a2d845ce81230e09070601e810f0452021c5bc8227165e0e9411689fb01fa087406d871103821acc0c1874723922d84686837907b90706114822d010e27ec0878227165e08ac52583f307ca15ec092812906522daa0c1c22b0452021c525833b0e8e2d8201ec10f0452021c5bc862f044e2cbc0c1822d13f61ad40e085e90bca2f545ce81c3007a1e440e381ef038a036a0f7c22b0452292c11689fb008600e40198b89156a073e20a8d8c838b070c114808716f21ad41bf80fd0d62071440a41c7844e08a40438b2f045a27ec1fb83e5015202ac5ac82c5010e08a41138b2f045a27ec0568b9701562d64317803d0b8e070c0878b7901fa1ac436d86fb17b2334437f41c583961e6a01ec229044e021c597822d13f625fc32583e5038a2e5c01e80ab16b21c2432b86490f7d00f60438229038a2e5c35a81c10bca2e74113862f0bd22f543168b7906fe1f1c0878b2f074a08ac525822d13f625fc10e89050d660d0c3ea83dd06ee212c06d81fd0062010c0958b89174a10cc01e41c58452021c35a81c10bca2e74113862f0bd22f543168b7906fe1f1c0878b2f074a08ac525822d13f625fc10e80ad120a1acc1a187d506ee233c06d80d90062010c0418b890f9e00f423a842109bd070635a81c103871dcc32583e5044e08a431786b5010e2de43bc87bd0b8d0706114808716f20dfc3e3810f044e2cbc1d2822b149625fc31780fd0d6208743cf893f128222741a1833b0d662d8448285c70c2e23c42c59206821f08a40438b79044e2cbc1d2822b149608b44fd897f0c5e03f4358821d07ee18f431a85190a3e145c5ea86ff172e1b3436186c90d6a0444087879f1282227419f8343168e1acc349876c821f18bc325822704520f943b987790b8e1bdc3df40878c5e07040e1808706c2043a043c22d044e18bc0e08179140e03f411487cb0f8e1bfc60f86c90d96304405380871a0d070e11682270c5e07040bc8a0705b21bfc07e822905a62c6c36282cf17be262c1368664821f089c31781c102f2262c1be8a65043a08a408786330b16163c60a86b3120a1a3c2e3889d07461d148f8410f844e18bc0e0817913162994114810f06860cec3598be5120a171c3a3879123e21b7c3d786fe821f08b4113862f038205e4503837d14ca03f43588659043a08a432d87d5113a23141ee887105f625042158b09181207141ad81c7021e226c8fb85eb0386179c5ea815f182a1b2401884150dfe11cc33a85d8821f18bc0e08179044e2f34604822d140e0df407e86b10cb60fdc31681cf0e361bfc34a873303de1ad43cf810f0dee1be44148c1283df08b4113862f038205e4503837d01fa1ac411486cb1636021414641cf8152089c31781c102f2262c07e864b0452196c1f286db09ba304c2858433086a305c30785c71fba1efa0e3c21d03820df446281c5113a25043ea82fb06ee08b4113862f02f2281c07e86b10c9608a41f281c701b218b404280871636)))) (q (q (ReplayFast.packedGroup 6 0x294296809e8cb30ed41fc45a9895216a2329c4450ca5195e12c8a5d04a90e461c881e28c97193c8c2917c8c930edc12c46419152104231ecea706c63a8a31ac0a10732028a319c3c3043518be1b190ae85370a6c14983f88c1311146e046078a4e142a2fcc5b308fd1786278849523a612422efc3672141176e2f785f70925176603887e88baf117421e45d58b6601c486c45c780e223ca2d6c423090116a6259865c8b1f43c424a4583892e110455a432f80da0cba2bdc011100515763e586ee8a9708942c141f1844a07c226fc06b1a89025e04b91bc89bb00ac78c44a380ca38c2239c6691561021e19a8086887f01e48f7411384ce044a215c66d15f90fd61fd91be87e73ecc8b9433386f20cca1f6c3fb22b50f761fd87e287ab114486543d3a2b212421e8c06515a900ce0198a5685a30e2c1fa41818cce06020bfc52102fd036616c80d881ab0b4406a43cf868e46721e5c4ad236d0ec601490dc86371f1c18d41f58a3e07d21d3c6a723a90e8e2ab8192870f00a46f743858c1a46521c1c07923750d263518dea827b0d2409e43758c323c3a1b0c28b19550d76017824286b719a456943438bda1fba0a4c3bf02910d061cc91da867701f48d9430d8ce2042a163c627233109b633491a0845b0f1c8c4422b8ce210f2114cfb322e1089e1fd915e843b14cc72a41f386ae392a0f7c3bb22c507562fe8f0883a3168464241cf8ebe1a0a0e3c4970921071600a844d0821070e007805701ea03dc0e0c35302e1062e1cd85f90f5106161fe8fe2830712b438341818e421a6a0bfc5230835036628f80d90e2607d20bdc5d70c861752088c56b085d040615690df0dd6221442940fd853208d206ac6e10e39034e7708ef309a63b9a043c3b10b0a04b43b2823d010b057418f843f105900f632f8039894a106c29184908067089c114862f010a171c01e8033030e060407e80870072181c59480d312ee3f740c540d38c960f9438187c0810f1dcc0c540398c5e00cc1b08227045218bc04285c7010e00f401981810456061c51b858f045a27bc3e480fd0d62192c1f280d3123e035458d837b05a600e431a85df0bba2cd459386c91662482438d403992821ac4113821d045219043cf803916690356114822d044e27bc10e80d50c82146428f8b270d9a2cc206ac22704520402069c0870c5e00f40198181044e08ac1148187146e0d0c11689ef0f9203f410e80d51636034c080c5df0bba2cd43678b2681a718bc1148227007a00cc0c3821d010e1f240c0822d13de08ac51b834301aa2c6c04285c70b1e03f4358864b07ca034c59a86cb166248240f840d586f60b4c44e40d3810e18bc01e80330302089c1158229030e28dc1a1858f045a27bc3e480fd0d6208741bf879f113a24fc16c82d311e22cc458d85190d9a2c9a042c0870c5e00f40198181044e08ac1148187146e0d0c2c7822d13de1f2407e86b1043a1dfc30483a7010a2cd42ef837f0f3e24fc4a088f1113a146428f82d3164e2cc43668b1a810b00cc1d3803d0c121dfc043862f0302089c1158229030e28dc1a1822d13de1f2407e86b10cb2087432d80850bba176c5938b2b0d921b3c5988b1b05b20dec2ec889d0cea19dc4a78b250f661ec420a86dd0eb611a459484331659021607e862f007a00cc0c0818700720e9c304877f010e089c1158229146e163c3e4821d10a245846974039845208b411389ef0a32147c59386c9166100ce04387c9007a18bc07e86b1045a089c10e82291482163c1a191c901a605ec2f08a030316171c304803300861474087808511e20f44169893f0f422c6c3658d7c806700f411382290c5e03f48e480d302f6062c2e38609045a280c2f080871482163c3e4821d006614641ba4033807a18bc069817b044e2fbc11480fd239226140c585c70c1205fc2f0808714820d0c2c787c90d62196432d83f717e200cc01c8401010a1b0c3648d7d03aa19d4234911b0e650216113822d140608745fc91ff0a3e040201cc227045218bc07e91c9007a034c0bd818b0b8e08b450185e1010e29041a1858f07e60fb41fb83e500722fd420a8d8d0b6e1ddc6c486c70d9e074458d808510f100e607f815f0a96236c4174033844e2fc45f7822d1406163c3e486590cb600c4020803900662f0455a80d5038211cc493841511b62fd407f854a81a703f48e4862f007a29041168227045227cc591818501a6010c01c803316e204442ee85db0b5a2dcc55a81cf16ed044601e862f044e08a4591822d13e6290407e91c90316171c1d9860b010e0d0c2c787c9043a060c0e0892d125e23c444e85190a3e2dcc5bd86cd0d9204420e0c58f0681060e114822d13e618bc01e8a4101a6010c5b88041167a089c59180fd05b20b4c1678b7b169a2d4c34a86c50381034e11382290c5e03f48e4818b0b8e00f4591860b045a27cc0438a410686163c3e486b1043a070c0e28b7b01a60f441698b4d0d9a1b2c5b987ad1af9034e114821d148208b44f982271646182c0e28b7b0766034c28c81830eb22dca0e2c2d90a3e034a0e1c62f01fa472401e85ad0b5236720e0c229007a18bc0bd897907e60fdc018827904961992069c0d30c820c3406d4183845a08a44f986b1043a18d428c8b730d9a1b240888d7d113a25043cf40d5844e08b4501821d0cea1a5406a410f80861474080c3850c81) (ReplayFast.packedGroup 6 0x1c646478bf51916134426b82870516110422684391de245047448e1d0f0e35ca122d0f7048909ee5fe873b0c0a3f1428680f7121a3e1c13d90908c0b2ff424c873b003601c455086050ade04ec286890d21221c645fa8c8b051611042268e89087638746b987da8c0b006c24c800d0cca1cfc39d83630c0a3e346b086a91f161c645fa8c8b050e110422691410876377c53384d1191e3d8a302c01b093201c45648177001a199439f873b17ee00ac012827b0c0a1aa480081491ded18167118fff1b460c2e52a8a6684f701cc24c873f0e76006c38c8c8b0882112c21d84d1197a2fc440c88bb117222fc2a188eb120221ec35d86bf07120a1c13d879d047208d449d82f704b6181417a867f06161da242ec2a700560c4c42e86e894cf348465882db14cd323e15390a1159e1ba2645c40f1142228c47588ed1af5321609280f8990701bc850802b21f131467bc80f31e7d30963a08fa098433de407b8fb6983f2dac80a4c1d8e821cec8344c1b8e82417260bc5b300e2126485e4c158e723dca3edc7db0a11298e2a081c514c622a2467c027119d304e3a08bd4982300246bb85e11ff130263a087e697ff1d045fec73b20f12fee0348027055a43dc488886a92d743b405a487d9202213a122c87d10d2215c1b1887905ea0a1c4b5824497f300545fbc44d003e2ad25fac87917e7441c35f44df83d60d8c26f4b27850e2c9a5f8cf1d217642c25f7c44d221d2fae29f841297cb1cec7f84be18e763b125e2c0090bc213c45e2849497bf1cec77a46c380e21b0a5edc4fd09d619725eac73b211d2f3626b9066978312645d7c07315912eb62e581ec97571cec7a841c3838601625d2c5cb09252e763a09018972f1ce47eb4b918e7240a249cc0651cc111ee23d89390a792e2600d849f037e202420948cfa1ee233a5bfc02b15791eae39e901e8dcf428435d86e706b21e5c3d54b7d8e322dee26b881896f31d045b84b778e8227ea5b9c7391da92dc639c8faa96d71ce480e46b581be0282272c6b50b8a16fc2724b6385562ef241ec7391d411fce3f9886a832320f40c84b6186c6428235ac4950d6a124a0a4c00911920aec89284ff029203225acc49516b212425afc0251f5d2d662418f4721e20c325a9c02d088e055c12e804a969f09741214b4d80e216cc86145f980e217e259ac01b1b3510a645188a9114a22f446a854100e216cc3f4853d08521202442cb351109259e24c8966968f3da40798f26967b3da407b8fa2966b03d40798f5696670ee410b4b2f9eda03dc7d34b2d9f4603d47934b27892e231a592cf6101e63c7a591cf1f01ea3e5a43acf8101e63d2a157c875055d2c7e7df80f51e952c7685d883096373efc07b8f8096333eec07b8f7c90f301bc43c4b099e8603cc7be4afd9e8603d47dd4af188861bda56bc02d109a1bda56ad0f508f92b4e4618c4c9563127c86d8825904a104a532c06714b3006452c4a5d80ce2af252cc4431569295e032806f1c99292e145808c94870a2c1414a419ed603cc79448099012023251ecf6b01ee3e92513ca2701ea03cc7ad4a279e0203dc7894a1f9e5203d47d24a0780c63092501c497011927ee39c8f3093e727cc00c80171df927ce721801b1c5d27be4f78019002e3cf24f7ce77003639020e3c1c723d906de0db894091b7110446d498584be0aa448f497f893e20c24bbc5990b3a35ca389c4f900121c4c24a468391d21a0a4b3c44300362ad24a4c5cb092924be01780231be124b639d8fc4905311144144927a05a241639d9088902f008c40b48e580462ad2470c73b20a9236e0658058919f21a454348938556136c44945f58052136c7d7891323c512ce00484b30d2e17d405248c59f6a0d8c808489b81be015244cc267126122460348c5e910b3bec07b8f0a90f30d8c1414877801a3cac2a28fa690e7110c42ac7392075214e7d480f71ee1214639c9040906f3db40798f2a90673d740798f1a905f3dc40798f2e905b1d046fd4829992a444a40bc02d1ba9200e3a087ff8e72403a3e4c0230f911fbe3f7873b0e7e3bda3f7ced70e6e3b523f6cecd0fcf1cec77847d58e721d0476a46ef80121f5405180a107321bba3f1c73d0e823b5a3edc0e90a46015a3eac0090d2e0674050477981be002434b87791e291f3e2a084108df711142a086fa8f5f037c3d747c9888a10b23dfc0710bb316cc2ec91c28f5f35cc0e0c1c100b1171e2b285c68f5b190c32785028f431b7c02a479fa0d61cdc834471380121c4a3cdcd4911451e06011802d1bb51dfe2228e1683f311140fc477da1161cdc84447798bea0282389c0df0e26187c061477785be0fe23b6c01f02ae11340e287ff00951d6601587588e270024389475f922621aa3adc565005a10c23acc2a717791d168e8871b91fe2aaa389c0df21a6030c384c3c3042d1c1657888a28dff16cc29e85d911ad071e26881c715691bf62a0844300361bee20881f70ded1be635b86808def15944b346f58ac610c2377c1e3013a17d434b46dfa09205c42d080588d9316442ac46c7813e028c2ff81e28d8b11042688f46823b074c08e44e580f216a432e84e509211b0e24c8ac88d6b13bc2d446b388ba016a304c4430c111a6e15982528cb70e541c9865b07d60e541c980ef013d1a3e01690f68cf3174c05245c7805a171a1c8c1a3072119de26280a48cb7)) (q (ReplayFast.packedGroup 6 0x1b0c7a780f31f091b0e520800d0e7e337433280150d5a387a122c12519660424015887f0d86091243fc0090966160c376c0151a25091601590311c360c4c00a82448d8718146fc801510b91a7e36181470202289c58f8afd024a1264376810984ee1174084869f0d651bb666d887e8d87040436186db0dd9042613b823702121aca361c14702021ac43618875161211cc24c80711802376c0798dcc8d8705dc35886c308e623e466c80151c3523e658088f9002a18146fc4b018c0a4082361d02d0c0a421a0a3c10100122c0458c8d071a161b0c66b8c1109e212cc134810b1abe051c12b46c382022c0468386b108021b0c0048b1b1206335407b8f608d8705dc0808b191a0e342c00d8c8f0d862f047fa8c95029200747754d0ba10e365c5908ff89a0f2c6400d81011a0e335c1c48d09801213c4259858304da00846894d0796320404376c6ed124d2c666838b1902022f046594d0796022c646838a3d001a1cfc33286ad1f8e03dc7c44d078d621b6c00d8b19020232cc239800d1a0e37e4010806f054e43dc43486651ade1ab481a4d078036003466ec73f0cca1ab470f806f06c600846834b19963204044938bc199ba1cec5e04cdd9afe2c847e84bc19ff636645904b199602040449386b10db611cc00d8cdd17822c64810806f06c6341e87b8869214133760108bef9bf22f1639d8e1c960304045808bef19ae2f1466e4c1198221aac7fc4cdd824a006c0048cdd0966160c19d80251a7933766218ff8978b04045808bef003600ac1c48583801213c43558bc50876160c2484cd78012421c6ca84b297df33746478cd70932049400d8c431ff201cc5648025003e3b0c5f78df099af337400d8c95003e335a66ec01b0056335c376cd07001a199435486ed1a121cfc8108cdd1bf1342683d8cdd1c3d341e358907708e6386c66ec49919b701cc6004cd9a0ee23e47e14cd7978241ca668c73f0cca1ab47fe4b0182021dd4580418b8ea6062c3a74cb3801a0cb43be4b018db6049400d86b11966323c24c8cd108e6310c5808df099ab35b45908f9699a32c0464a4cb3803600ac5e08cb197fa4082654cd13164237c264acd951fea0c2c70b4c8fa0e636445908fec8d3f07cc34f4c01802a00845644bfb9b921cec6e84bf78e761cfc84e4bf58e76425a376c26d0dda0d6a5f7c4ff04d909160378244975f41f4486908096432be413482371a8e08d2580c01f175d2a868d48bd6952f3f4c6c1830b1bf5240e134876091f301bc24c8b2090ff37a407a8dcc90fb007c36148618f1a213e1dd87c0899f17f426747f3803e443a3ebc4ff057610ac892479d860a08e23b1c01f17dd1d8611b82352242095c12a91a905b60a741de90e923011cb607b8fc48bc30d4478844b38d56178221bc01f02ae11340cb41018f3a19b40808389a06209ee39d909082031e7433881010e3209ec7e88a411e5240cc18e8307221208dc143825b1602213c474838884f71cec7a88ffb01e603d47c386051f8904063eb879d0cda40c4286879d0fae006c07d827b0ce2197c0048fd1020228f47d287db0b9601ac24a84f31d9904063388fd1054e35fc38c866d0cbe19d4358800902ee01bc07c8437050e0a2c11c9141046a398c18284e509661b1c32a856d03c60ba4396827908b6377421c8ecd09a2040401387f302f2323a21bc8cf05023b344308f0d12022a5a080d0330ce23f44268843709e62e9c76687630ec2040242ec06f0fb51f5e00d827b00121cec3ce865f0cda19c47fd90910a1a1c643eb84971916110443e80f70b963e1c24a84d110b921f624b873b1b32143433690910ce23fec32f80fb001203e47e2836317ea323c14584d11d1210e42b684e48faf124c78684910b963bc42688bfb1f891e7613d8775801a1d5e33287438d5a143213dc27b0e86290481084990eea19b433890311fa21c647949033063a0c1c884823704b60a1c3ab477589320034332877520621aa43ce8f530e6e3d423ced0310d52287c81a85b706ce1f5c14391088eeb126450f80710cfe3ca23a1c27b0e762ff424c87430cda19c47fd8f51212203cc18391090e323e1c11b82870626096c3abc6bf10fa2c023a1c73b001a19943a1850d0d5242423a1c4990e763d4407a867f00e23f12372cf5301ea3f1a33fc719060e442411b828704b61afc481890711d6431447c8aaa8c0b00ac1b183132151150e431886111d60e26480867f0d7a1d9c3cb874e84f709ec43f8073071219b481883890ce2126400d871919161104226801b206637e47e885430c0a28f22a1c499003603ec0bb80f9054e206426884d708723b3409d8d7300ae398c06584a285130a2469643898932006c0068665071201c4033806d1cc63b343728c8b0e32150a372ca3d024a1104226843b087a18842ba85971ae637e21c4c00d0cca0e242a1cd2520610e2624c801b0e320e2464584410876134423e88bb117223ac42289010dca1afc3ab8c008713126400d87191916110421d84d108fa22ec45c8845113e240437290b10d7e1aec2a183890eea1e743a1893a94cf410c39b904490ff09ec81047db854e00ac3ac87d9050e42946b382348c0b0a9c123802b0fc909ee00d873b17fa09ec33686710c0a3f148488ffb00e603dc15387691f0d1e1e153876980560c4c43f46058ce219b424c873b003603ec8488ffb06c6) (q (ReplayFast.packedGroup 6 0x8d407e828705223a248bd81bf14061b4217ac26f1e820a641178e890eaa14fc86d424185ea2c54120490f8e82040439d850d0dce24dc0c2476380361d8a144cab10ce219b448787410e761b9c144860521212ac63a08101152f003439d850d0cca24de352908e921f1d0439d819092070f1c3e047978eaa1d3c2ed879690c31e8c43091c88fcb1f9454948f98f461d52359c0271f5d04ee2cd8770826b007c0ab8134821304242eb827702761aca45bc021116d233e1348234914b1cfc83d487f80ca38a243ec015126d21de39f8e1e90a710040048902906f00347ee483380da4712417c5b31fe51f8e7b1873b1eb91e5e2cd85588eeb1b9c37643178d3e0c5c51e469f8e821a7a3b0cbe51f9d1d163cb874c8e5b15045a8469f8e721a7a18bc73b062d1bb65cb8fd08dcf1cec3a08ffa8d771d045cb467f801a445a18bc72d1f0d0c4e18983171ff50a267e280f51ea106467c380f31ea104de09b87e082d701ac467406980d200940f581910fc1040633f828902021d0439c816b003615042248c17003603ec0bb86710cbe1aec64280091fae21d4013802109cb14347b990291b0a39ac76a8e0109ca116c6ee46bb8cda410a0b5c2890ce204043a087391fae1b9433690430e7a19fc334865f054e21743768019002a1aec32f80091e6240a46c28e6b1c02442418384e502d6116c2a881230132015a35dc7410e721b9439e82a70dda1aec38c903a8dcb3cc40798f728d770a9c24c8b4d117622e4461884512021fac373467f820219fc2a0801b051219c433687410e72410c7eb86bb20523eac08087390e82150400d82890cd2197c004903b0a1a172c24a849309a213cc24b8ed508260ab4450884510d51aee372869f9f5603dc7b9467f8b4e04022d7cf2f01ea3ea22d3c7410e72163e43e8faa89e31ce48214137a20204da144c7750511123e2fb847b8bf6379a239c6ad0929112e39e8fd887cb193c32385290ba2123a144c3e502020a24361844b08e621fc18584990d62002420085411286228445188a511d622f446a847b0b621d8412d8269001a1d0447c866510ee2cbc6ea86a9089a2aac429447382020f94361844b05121ac400484010ec209a45a688b9113e250c038800d0e821ce42868665106e1aa4579882e889704041f286c30512112c3a088f91eb9112e5a688b9113e250c3a088328893006c031858e85131ac4004840105121124225876104d2112c185849908e6169c07a87411b9213c479545a7861612643a08de31f4e13c60398bf888e70c2c24c812502ee13c407c84730e821cf46ff890d1c0511ce03887410cfe2a5a225c44b0e823c6c07a8f8e88971ac400684f10e821cf42d38ded0b5e11cc22545a78e821cf42d78fd4889704940bb80f900e212643a0867f1fa5112622487410d3e1cf481544498512112420080090d621d84134825b06161d045968df72046005400f844d0e890c2e7d9830a88931d047e742898d62002420085410512112c24c89431146229445e88d508f616c42d3876104d2098c1338735128622a400d800d08921f5c33286a916be1f8a224c54100361d042248dfe8b4f00342d385af8e8219943548fd88b4f1d047ea444b85121ac42a0800d0012100439e866508961d8412d826904ce2ebc3b68e13222e3852225cfef0d523fca144c90f093215044a188a3117a229446a847b0b5e169c2d888ed114223ac00d81250d62002420087411562310c3b0825b04ce126400d82891bf6112600f8b5085131c643b68aab0d7e1aec6878d110892112c1444ab189321b6c3588bf116a2134400f843b1bda11042398fd3144f1c646bd490f8a821ac400484010e823f3c3b0825b04d2099c8118df70edb006c3b64885a22207f42f9c5f3129d21de7ba80f71f5921d60378147854e43dc42b8869028d163e558890f17110f963ba83e486770cec279858f1e191bb643a806f02ee00ac09280f907ef0c1c1fb910887cb04041f286ed10ee21fe3a0888490ef21dc43f88f981ee2de243fc943114622f424c8541114a235423d85b110ca2284475801b001a1d043328f750d52214c36d84990d6201cc1538bf118020a042688287087608d4220825b1baa2aac2398b2e90ef1d0459e46ed87ca0404376800d0e821ce439e8665168e12640388c01105e1aa479980f31ee920be417849910ee03cc79848778d623bec6ea867f08e620da376c01b0a82305c36143e5820200ac1f286c30dda126400687410e721cf433288750d5201cc6008ac9003221dc43ec0f51e6121de3588f0b1f5239346f1867f08e621da43acf3301ea3eb2376c6c30a82006c372c02b16a11b0e3a08b9087cb0f94080469f921a409a1f2c50d001a199439c874107ca1aa482143e580560f940378583860e442415383f7846e0a1c12d8d2a87cb05dc6424245854e051e1408a7f0485040608081470cd2249a0a3c101028e09141f286e510e90f9634f82450202049465981091952005400f858307ca1b0c7e843e595f22c841f283f706760b12361c00d19a11a7e12281470202323c34f8a27163e2c8c0928c428d3f09140a381010d3e1b0c372cb251642355c0798d5e8d870494278810919511a7e43a8c9509e3005443e4245828e003434f8245143e1cfc33286ad0dc9091634f81470202091443a86c3001213c42598d0904da1bb2361c6b108e6) (ReplayFast.packedGroup 6 0x2dae1f183288eef0ef43bb41a1834206740074b018a662c025a9c2e319192d461728234969b19c41854b4788ae0e8a59ec07921c12cbe1ca81e6965b019400b87d88cb30d1432c47e5804e1f92121c2a7048528e61588a38964b1e8c35291c90f1e18742f785ce96470ae48ba4b2197e60a0258fc161233d079608d811f0bf6079208bc11702e12c6e3388576905f20bc7fe8f970b6e3fb2417c82f0b6a16c47ca482f905e3e722e8c6370ba12c661a7814a962b15dc2ba85930875253e299873288b311644a74b098bf6078a580c2ed01d929463aa874d0b3e0d443b8410582ae004c082497f8ada05d40a54949888e329a469c5ef0b22186432e48d1845e1a72449ca510ea5221e033849b08fd21761b883b903652166257841a90a70a941558ff8903f1ce471647f38e723a3a3bcc6690cc91db618382368e2713cc20343e58a460f9237fc01316a51bee01488928def00644bf46ef80361bea2aec2250ab907c63e581f08d3301b4863432d87fe0cb2084c66902110cee03e833a8d07004c3f9460797ee299a089c3f102250fd61fa888085a31f1c16840d58a2a03521e5c6a70795102603f8408880f01fc20345d78cd2175a2fac0df00b1043e112810e8bb3074c0d845c787fa42ca2d7c0df00ea232427f80c321a6189438445ad8d4a06122d3c2e307360a722c7c6450b9d0e3e1c7836e89cb1e8c3c644798a821db2224c3ff0cd60cb220cc3ff083110be279810a838f1e8c8954005838e001434f4427853e0942178c7210d31071e39c8741000a071c2a086e4838f071c39c82f10e82109c00d8c172051071e39c82f10e82143427284270a822c04037801b01f60034356866502ee112473581c70eea19ac337903b2086110c38c84110bea322c4548ed5092e47443bc80231c01071e356842f038e199c221903a88cf119c6ee442f805e1ab400481c7157a111424b8e010922124c37787790b8a181a214c59d00b51096435888708590bc658082f10e821ce4213801b205210a42a085b300de1092213c741000a19e2212c411085e4744212842710f6447c29e442f91ae230c2d6853c85e31d04002850d001a00243568b010e7219943728541085e19ac82081ed05e110be3729041085e07b600481ec88ef01c426985d885e3006c07d8401207639ac1788443037e0bdc8a78410885f006c07d800908021dd4735802f00c606fc178800705ee207a202cf6701e63c92178c6ad05e107de3d186d2838f00bc00481c6800b1014002801b0b4d0016202874103ee2c042b2802d0a1a0014354842f0a821a9439c902916a24102217cb2d0b5e01cc61c40059602101421784050b4e15040068665160200b42b281f70e721d04814903b0cce19ac8218fd72146134c23b88ab000a227c23c442f8dfa169a0fbc7390e821014092858f01f6150407c8b010a1a002420381f708131ab45d244078d5a2522202c50d085e1ab42e38001160215943a087392052101420384090dee42fc2fc45c78d06143421786a50d521ab432f87410e72171c0378ad7088641fc813885d10a63f3a2e3c02d0aca175437f84030b8d1a0e0bb812509ca1d04341871309321754015801f16123f32389c50d085e1ab43a084e520251a0e286842f0d4a1ce4272906e885f2c040bb842f0a7e1d0439c8713002a049442c812501f240ec18384430d062bc2389c8d10e721d04580903b08861c4a468c00d0cca1ce43a08b01005a19ac3338fd710ea410a42cc0f91c020c1c586471380de2b5a341c2370ea622ac12d87670d0510be0bb8125085e216400a87410e7203e45418e00885f2c04016856502ee04943a0873910b2000c00c8015080a3f5c07c90291cd638041fb82a5054e3b543899042880b16cc29e88d111a642b445e842f080a17e242cc7390e822c04016856500121bfc0378859157a134424b8491205107de24b84d1082607dc3ad4b0981f22a0c6fa4b0189ca2bf63a08b6a88ef00b42b287e910b22dfc46b84770a79040e110822302052ac611b823904ca4602545ca8b03892a5e3358b209407473c32049378c8a1562487c7a30da1208e86787d88eb31e943c844e58e721cf4120810109ca208c32f866d0ce219a48218fd72082411c3d189370eb2006c2a0890e8eb31ce439e90472086169c798875900321e5c73547598cbe320c3ac8359050e1f6a49bc07300d601948148ed5195a39aa487c02b0eb22af41438825892e1b5a411c7390e7a0904487479785324422272c7390e7a0904080840100121a7c037867901f6006c2a089370cbe19b4338866920863f5c820904720761e8c5318e01140640a43cb82f7104640a400d8ed509ca3c3486d84971049280e39c873d208e1e8c03781770b6642f424b849b0dae1b44735828705ce05ac3998ed50c9e3c5249bc7390e7a243e080800d0cca4104352904690f716cc86046798e721b920f6c1ed096a0a6433c91a690cf0ba40774823804e01ac0b590f7050e215c11a825b199d1f6e3d191c90f1e3d0417ac3e30fed0a26390869c84832ac433682890482243c00d874102021cec84790910fb601cc035806520f23bc46568e8885e31e8c3cb413b8e9e44e409d4241921e0a2400d874102021cec54b8317211e19b4334806f06c6424415390a110c621a443390a5100e208c87b887b00423874286873b0f461a9412082f105ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14c4061448f8c9e123a6a4c4e7092118ce21e843b1a92175a2bac43d0aea10ea05fc629017e18ca70ac161029535ee03c8d7a89d313ec2744e138bee19726f7c2690ed9372e6e58bee9bd70adc8ba4de9876a0efc0d84de79b060f0c0d84ddd802a37746fc80151789377600a8dcb8e82370639c8e00928b0ae44a283c104b136be18183f89b531d046dc4da789b6109255bc075156d2fee00d801517f5369613882349b47368c00d8019002a36a26d1cda31b96004471b4da3802e004c6d74da19b42381c0098f369b43006c00a8dcc908f211c4724d9f8caa459a6bec8b1218a0cba669c10b153635f2472c06d21dd063e031802f031d0de603e8cd28667111447242ef86f20bbc199888906d119660c984c682b70cdc096815a8a330e3432c43118a320c42694c7c70a2234a269ec61b0a4219722ebc621151d16462eb8aa30e0e09b42c885f70c42352432e4347876a08e411b83471a7936762238682882b105478a4d998ade13bc21c4d978d5a350c20a85c5092536561588250857f0f7c1f582be967b0ffc59e48ad9532136c4568d8a95430a9c655424f849e2a825a8c67104ad10767a3822b0a421072073c41502c216ec5a8852d012203b42aa856f02c2180402b820d01ce15526c9c07d0921364635681849aef03046bb80c895ff45d419183c3029529e653c844315fd29e653c8fb89b1f169485e4d8d893234ca6c4c8b1039210b46c3840e9ac320c4207844d1c19261607180a085fb449c76c4217878e085a0e6cefb06c603fc2f382fd039922163568d6083cf0f841ef811502e2079c2b481e28a37013c0b943818446179c07f838089c7146c022867b13090dce30b80b10dc6221206ac0d501620ebc1b943ab8a2a1b8406a910b09c507f61d5861503f9355602183370b1a057246fc2f905b60f7c16244b3878a1ef2242cd5509650f5e46f83d707b6057e242815e94bb006452e4ccd86aa0fe2245c38b091523c6309851311e1310611085ed199a0d0a34ac2eb0d2a44ba5dfc76f0cb9145e10f8517015a18541f3462b86ae168c89442178c56085a0d7c1ad035d2a062968d2c94eb01d446383990141293e5278bbf150204bc53a4bbf825204ac6204a4f9796293c0968bbe9abb147c6ae4d8584f20b8c884485390a63b0a6c1c38d076e0fe2215c671085609626c0c67104aa095c11b823515430ef45504d7f99260e9c4718cd08ef70a2c360877b050535f687388d3070535ee35584af07a535e626982a721f935de293863e8513199c144437386e607f26bace010e7237e26b9cdf3088637d26b8cd711be637d42218dfa9ae3448c6b7c447089a400a6b6c6250ae117ce7bb8f7b089a37621afcf5f1ec6158c7b041fb86be185c1b1836503f617cc3d844e989d219726b3c2a5054e036210ac2150431358e2a988809ac316fc2494d5f8c9a1dc26aec2d901b5356e1a790489aaf19c418691cd0c36197258fc161163e023c02a4d55801644ea6a9c1ff0299354603980651cad1806079816102990e76300839d03c53526290845f88be106a198c3fd02fa09dc084833108bb117402c4d478b2215c26a2c009018926c64d88664996f0e341fc41f9802a07e2550ccb715411dde65b8776951f32dc5474555996e15525fbccb717ed304665b8c1091a732dc4694659996e19625e0ccb717812fce65b8bf2956332dc5584a97996e2a5a5acccb716b12f6e65b8bda8b5332dc2d444b3996e12ca14dccb70535350e65b91d6887f32dc21f4d41996e460269fccb723050fd665b83f4883b32dc20e4d3d996e42aa1f6ccb707d90f7665b83dc87ab32dc1ea43d3996e0f4a5ebccb717ad29ce65b8a7294a732dc52947f5996e1fd2471ccb711c504ce65b81328cbb32dc32e43f9996e0fe269dc451094a106a69cccb700fa10e446984949a6b12b44404d2f85ce44ba2c4c335025a01040ad858904c134b604d91d89a5708d411b841b03261b34692c7490d410f2e03e83ca9a3b01ec1038c5a909b00a44264d1b80ce454a5b4c7e9118613542404435886a106a524ca4916d1346625686a70da1345e8628c4c9a2b03d40b74d13892e1752688c287038d043e2c6810e9a1f01f48bb4d0d888a47b2685c2ab050b43e41424d098d4e1b5a683c02921ed203e40780b28ef30ff43bc48e780ce239a66ecd51115d336e8d6804899b3135c43d4a71853a08d2504cc291412010c5384cd7985e31a40588bd299ab00443f44a93952643ea65bccb71afe1ce46c24cd1895a106a667c66b1231332e2698ad48f171e2c3324cb78e761d046cc4cb5893a0a946aa4c07980e32dc0958be6980f04b40948c06996719bc66f425384d219ac1294cada14a2cb2549d0a7152521364268d8a9953106c22091ec992b0ff45bfc66d19bd1a1e34387a316fd323e6658280991b1a944304c8b808e27a2642c40706dd320e0398c43a1ae32f261cc2a709a62a7a608c555132631fc32e45558a9e155432e4c0186aa0b8c13c4bf7846e08e413191048aeb18842ba4227844e1dc25f9cba504b20f0c1fc4b5184de2d4402e4be5893642f25e0c237215608e25d7c07d01912e9612b82dd04b11c763528ac2822f167408b463f85d203c2318c22f0ea908561df814f0429113e0a7821684630ffc11843d98846113a1e6c63f07b20f3431886dd0e3a32d43d94b898f461d3a5bfc65f0da1) (ReplayFast.packedGroup 6 0x17943cc410f8f8e1794087408791f206b41c987a30e9a0d4435283ff07f6234404381cd03c20b9c14986d10ee207ce3268655098d07861a883f9077613943b8864d0b1d073635287930f1e18746af85ce82f30b9c399415d8be2173c32384c682b718642b8410f912e072c3cc408791f206b41c987a30e9a0d4429482e707f20e7c34886930e421b343b786750016234400683fd0d4a1ac43b9830701fa078404387930f1e2b0c30e82c7157611bc48180c902a62c040f9815b070a043c4b689af135226944bc89a70b1a1f1c2888c40821f043c4b2895f12b225444aa895712b6254c1bf8587066a04bc07f81cc821f17a408787c707b618e44e98991134626044ba80ff0b11043e112815d03961e644dd899b1322268c4c089c312ea1604167833506fa043c188415d82f205741bf89ba870b0e14308898682f305744c7854b12dd057611285811735056e2f48989137e275c4e789c712c226dc4d5897d043e18540bc85871a51021e0d685290d9a1e8c46888f907260c1c3a6869301fa07842f48a9706a20b9c1fc86910e521c843b7800d07fe1ac43b9835907760ee428c83b709ca169431885cf0c06186430d815314b61f6c8ee80870f3224d449d833d0a92056c4c48997134225840ae89728c630d6400683fd07fe0d4432187ad0ae21f6c0a98b0103e6021c3cc893512760cf42a4815b1312265c4d0896113b225cc30b815d825246420adc15d136a25ec4ce896f0afe056a0aec3fd07fe160436581ef032a260c023833f02b9021e4dd89db133626444d189d712ea392c04345298f4623e43a68351035a0fec1ff86610d4a1b443188d3f01fa1a7429484c70be224a41dd84e494bf190c2f88860949304bc06a48d191f206b41c987a30e9a0d443528a3f0da22344524822f14bd2aee1e28bd694bf0034005876d1a7e03f48a883bb078e06c2524c3fb07fe1a943d1878f09ca0db42f8829b098d23463d186a50e9a23e41a881ad072628fc36886610caa14a446844e3866a08f42714a3f8d4a1e8c1738a5307f21e4c3c787b90f76170c51f86550e521dc251fcbbf0e6528de35287a30f1e13942f8861f0356173a4efc30507f123662f886190cb91f6e00580c901860b7c6c141ad838e1a943d186d30a561d343ed81ad0e421dbc43085f10cb906b60d687a30e9a23e41a882350cc2071c35287a30da614ac17583050e660fe43dc878f09ca294c52f47db8f461d3447c83510fb619143b847db8d4a1e8c369874d0d2608d2378c4e523921eec65b41ad8d4a1e8c369874d035a1a147ee45a38e76377a0d6c8f90f461d341a881ad0ee106560ca89e713be02c44f041ef9d5a3ad47528d791d5504b65248a3f025e04b451b41ad838e07bc27288f90f461a943c7838d0da614ac3a683510b4616543ed81ad0de21c9428c83f9077205448a5483b9eb220ec72147db8f461d340e381ef09ca23e4352878f0c8a17c435286d306a208d41758a530b9e121c007472b8fb623620f7c1c70d4a1e8c369852b0e9a23e439585f10c3a19743b781ef1fb91cae0e386a50f461b4c295835123920eec1c683f90e561c9443086451861297e295836f14be1bc41db87de85eb0bd4399459f8afa167c3654a5f8be2186c8ae4a5b8b4607cc0a9861f0cb91b2e365812f025a297c52d8a3715ee29aa365ca3f1622184409586cb15762afc56587c50a263102588cbe917ce2fb457bc60d0a261f1c620493f8e76405246cc22101fe2b945888b0f15ee1f143cc88f1127d1f6e2f385e5175111ae46c846b22c224fc3cc8c1917b2340a378c73307c60dba0f7c6a50f461b4c0f786f10fb520361c6880c9a5f118c0c9859d00ad2b062568cd10b322202472c4d71582239221ec5d7087934ae1878aa308ca05f458682770136017408bc34f022d07b603c81ed001d33de011844509a6317a65cc8e70022127406688b910020f423a3c6470d561d1a18cc2a5150e009c18c4c578ce20952625c27708ca34aa5d1c02319712e860e98ad891a323443b84b9380262522319c3d51101115622a8632959f1e8c20d81c71a5e1b42566c73d1cc51c260618709018929b61558a99159e21aa209c801113e023420981bd23811b2e566812f14d917ce77f8b931e0d158662b8c630be631b222ccc4b0b361b2c3aa431f8eca0eb419b812d0ac2116418f45618eca15825cdc51d112d17ce21185f296cf2d9c5cd876517452e4e2b18f00971f3d442f5c7411e6117a62f485eb0bca179c5c945eb8bd22e3c2f68cf68bd3178c2f485eb174102ee1fe83ff01761412726c00b0a02084415e80c88c9319841da86489c970114023895099171d048274c4b86aa1dc2618c7b70ee20fc4399498d87f60ff46b849839306255c055898c8e8f13d43854373875e0dca365cc310e8e1b2c17382328d9730c43a385c10d9608ca307c60d0c1e31aa618c74705d61704365823886af168c1ab87708d731ae41d683a91861113e4368d45089d29de53b8c8b144529de022804115c5282e6258a770086282a0adc0ff02b515861d6856087670ecc3d84d97894a1972649c6ad1a6e216487385231b2d139635284e487970f2c03e8d4309ce324a600c30722121db46008752822300b40884e41974a09648d48d829c670e3433883ef174a38ca71bc1d3023520ee031883a9c6746a41fc4e31853212ec0e34e298a46)) (q (ReplayFast.packedGroup 6 0x191c253886103ea1e2406381e11a0232946648c231a0a04bc3b2837283c30b5c0f0871f123a223c144830705350df66728cbf193a28b41c28cfa81b304ac3d1874d010e1a94332868b0da21dbc0ec813303be043c33a80d919e628d46808cff194a161c289804505aa02bc1ec876b01b503663d188f90d4a1d341a8812b010e1994335832503de1a2c3bc86d10ede076409981df021e19d435881e10326036214dc6e1015e3a7a0f0ca2b1466287450d8423047a1b847f440d985ae078448e888f122a233428a80d9051332846518c9b0afe01141ec40d98a2a1b8405784e101b211d422742258f2618743c741e18a2a1c7a0efc6a50d1a19920ecc32507cd04ce2908d3d02661392087c7a30e9a04ac3b786750d4a1b4404388f9035a0e4c1a886b10ee607643328779064a19ac34581ef08de1e3c27284830346236430c850f0a5a15e4092810f027e0ee41fc82cb03be07846388c8118c2311c5a48a890f8a161c19b8c690c260e020f0c1cd09162d0a0efc93b127a152417d871f18ba2a145098d551889043e087862d03be245c0e5879918d218545e941df83c2185450781df18cd07865e7841f1775043e0878b4118aa283c6338c6318d217b42c3855c821f07840878c7b185e03545e941e1979230ac06a8c6e821f087c0e6810f126a161c19e8bc31852464450641d98256021c3d1874d0d4a0764345866483b30f6c3d188f90d4a1d341a8812b22f20a240f786750da206b4358877303ea0764287852d03c22aec10f822518ca2f2c62c8c6d18ee18542884225844a18343088bc6844b08941638c6918f631846178cd708460eaa112cc3f179230ac6318a4918dd087e10f8225140107860ec850f053604ac14481f50f4623e4352874d06a245e40f786750da206b435887730f1e120c0d186b9079a183c1be84b50f8e0dfc3b28b3b187a078461f437f86fe31ca1e6cc6518f231646368c7718ea0f3430985118b0e043a0ecc12b051207d40ec87a30d4a1b441f381ad0532131a25acc810eca311a0ecc7a311f21a943a68351025645e414481ef0da206b455183a31502076214dc12b051207d43d186a50da20f9c47c874d06a245e40f781ad09ca472443083bb0c8e1bc414d82e5098e2a8c1d181d99ce2293c0ec43e78d4a297a0fac7a30d4a1b443808a3683df2b0c1da832683b30f6c095869d0cd20a248bc87a30d4a1b440d6874d11f20d44358877302a20f9c3c784e506b216942f881a30906076406381ee83b302a46b481d90c1e065466b81f50b0a1f1c2878c410b1d120e1db8bd683eb35a40ca8cd703ea161407d83a30b1e0b44227c083098d0f9e47c87a30e9a0d440d68abb018e05441ed812b0d3a19a414491790d4a1b4424b82870d621dcc0ec8307068207d47568eb518723aaa1edc12b0f461d343b786a50da223e40d68393094e12c4203865d0b8a13948e487bb06dd07d60ca8d690b0a17cc2c781f501fe0ab461541d99d4a0d7c6b4412b8f461a94368808711f206b41c9874d06a21ac43b9877106ae178452886550c8a15f41ed8abb0906144425a840709420764095822f00ba163c0fa86db10c2240c3e08789018e0f040a88a4f060e06dc5058a09055618f20dbcdd31b5606fc6e3412b8942096c02e812b089e088c02383e70a2e14740db860d0a26043c1eb8a34836f2e640db8cfa87af088c306810f176632942f380ff015e0f5a28ecba71a0206de41381b70685145e5178b9f19fe33f467c851d0f8e145a1f3c04707cd113e12d805d09c614742278a47160a2c1c5818af50f96145e3068c40889f1474112844f16262c2c2c68afa889f01141f3c67b075f388439c8e168257128409584e315c62bb45728ae915c208942f241d985ca03b41fc807d078e0322095c22309420764318812b0cca19bc48141d984461284318812b078e085c8b48327089d04ae0af8ce91446339c6708ced192230143e585ed0255057e2f380ff02be28a46778cf319c6325c60587c702570ebc095851682bf1f2c0af8a171442281428a83af01622894111860d02560f9a0afc2d7067e01040ec851f02bd18c64fa8b8b17062e1c5c68b850bcb147c2c6c60d058d14a657680ff19d907d62c781f5141a318462c8c5d18aa17b429441f58bca163428e87c70916310449e82fb03ea31d43068c668bcb28445078af71429163e5a08b3f13e22d0c5a28b490c1a144c112810e8b1b31c463b8c6918f6179c29444878c1a121a2c4c9fd01fe28ba2a5c34301fe33fa294c60d03e1138e4f589dd13ce278c57b89ec89071e8c52888f90e9a0d443b886a50da2138c3c984830a2306b40c9829903e5138e1ed87a30e9a23e41a887710c8a021c1dd87c10e06337a1edc8f90f461d341a881ad0d4a1b443b8878f14a2138c28883da890f144c16343db91f21e8c3a68351035a1a9436885e10ee21934322878f09ca294427183db06ae021c1c983f90a320ee40a88193060e07cc24380f9001d14461f1838e89c713943d186a50f1e23e40d6874d06a2172c5298193052607ca0d1c1a309410f6e25a85ce870b0b64271437d870a31b461f8bc9025e0df21c2c37f0f62251c4a681cb1096073463b8c4717a6335c634812f03f90dfe63c8c8118d631f45a5857f0f8e1454620437d98e62f24615837318c50c4659489f701562d52163c57f021d07862c38c40839b) (ReplayFast.packedGroup 6 0x2415d80c883c300845a741df893a019c2d890d883b30f0c1de814a839b188431187148397351c0c941b78e76396a0d6c363050906ae24f84a283470a9c76e41a18b2e052c58a41958f46011a0afc073191d0116061850100890576176894e82b713e4203412f94a6173a096c4d518bd04ae3e583a105dd043e296841a81ff0d7c07f8feb0aca3fea07fc5670ad63f9a06dcf87062a3daa06acf730e723daa043d01d0aca40ca034c5c90cb90116276865c80871adc0f840418f461d340d6808700820b9c0218fdd0d0a1bca021c8f9035a010417387a30e9a0d44043839307f201a428c83b9008a010c29980d50d0a0d5c117829900b6476206ac0871fb901163d1874d00821a445284043835a0104366841711f20e4c3d1874d06a20b9c1fc808700d20eec27285a506b21a940238a3f0d621dcc02280c701b603543ef866f0cda1dc41ab85e1045e19342be8a4f00ba0544183821f0ac20a641c889f30b1e06dc504804301fe35a466b80af090e283207fce931d563894752818f1d45010e62a8a0f008629f206dc8f9035a0e4c3d1874d06a2010417383f9010e01a41dd84e50d0a1e2a034c6a50f461e3c3dc8068808f0f141db878e808b096c0d680410d9a105c47c83930f461d341a882e707f228fc04386a50d621dcc06380d50db61c843dc878f09ca1f7c1ac866f0cda1dc41ab85e10c9a15f402e8151060e0a641c885e9008e29dc06d859f008a11ac3958b770a8d036e6d180ff0b4a036a07fcf0304ba3be206dc0db0a82391c7ad8f79031e3d8206dcea9070e20ea023c25b0f461d3402080d50e4223e40d6839306a20b9c1fc87b90fbe0d5c02e8a3f0ee2193427285e10d4a1e3c18386cd082e0a646d1839102a219b42d28359008e377c6e38dd71bb606dc2a08b66808f096c3a6835700ba031c02380d99b8a1cec6dc40d5835a010447c87a30e9a0d4417380870d4a01a633286850e6619543b8404784b601740ca8069180e011c53c8de4808f011c6034045872604b42e9916f23c101063d1874d0d4a04ac3b7877900821e3c23787a311f21a943a683510256021c332866b064a07bc36881d90ede0104112865d0f26143c3c787f7073e06b41c9813315760a24380868b0ef2077c08786750d621dcc02283070431011606380d9008a088c19f80d501b60df414982c701fe057c0f08047146a0f5c68040db8f8e0e2c1a1893d12820bec44e81a3059a0b5450c40d5825a0572022c195008a035206cc1a10941011606c82d5008a24f40e6848b148d03561be8a6b16262b2c5878aa9025e185406a40d989c627ac2bf89e880831e8c47c874d06a206b402083bb1a7d01161bb82fb01b6068c0228ae88083056c47c87a30e9a0d440d680d901f60a6435286d1072604ac3b7808703b204cc24182890cca19ac19281ef0d16077c087867509ca0864020850f0cba171432c404181f60d041a884830d621dcc0fe82d7034607d448f891701520aa40e581ab032a0cfc1308a77008e01040e68a2a83fb07f416a82cd0b12278210cc0591ce106ae30f83b9035608620fec2d103fa08845ad41fd866a08f40fe8ba717322ed452686e3063d07f60fe893b10b6097c53b80ff16162c4c57d860d05350b465638cc101fe2db20adc7a30e9a1a94095876f010e0c943bc82cb02b61392110cc9f01fe2a920fec54b09162c4a0fac7cb03fa068c110891d122e072c245837d052614a416380ff0bce23c458b415d82ba07d45c689ff17662d741c28b6e8597188c42740d9810e04ac19286a501b20b2c272862310c10b2e06c87a30e9a1a94095876f0ef2056a163c58b0b0e2bb2149cced19fe330c5188385194107f638f8915123a245c8b0871103960a4c0e681fd06f90a4e4fc8a7701b507f65db8b6f075a184c36e87b283eb1e640e6862d173e2e545ab80d51655057649a893d067a0bec0ae81a385ae1c7a0aecb9916da2cc44fe80ad03f903663d1874d11f20d440d683930d4a1b44095876f010e0764099848305121994335832503de19d4358877301b205742878647094e12ec4308789034607d41498b67039a24f417d85cf14a60b2c38f8bb516da1d945d342938f461a94368874d02561dbc04381d9026623e41a881ad0726120c144832502ba129c323886101b21ac418841f58f461a94368874d02561dbc04381d9026623e41a881ad07260a2419281f5018e2184332866b03de1de40ef810f092e0a1c35882c705a20a4c188c31b02ee173a168cfff1fe2049c7624293818e0a4c771906120e20ab426b8b548527031c14990831dea13541884293805e0a4c77484d300ce332c4fb8b9916ca0e145aa42c785a23a3c72d8e7b1c5a0a4e15684db16a905760d687a30d4a1b441498087025607643a6876f0cba17142e486650d160a640c9815c85271e8c35286d10e9a04ac3b7808703b223e41a881ad0cba199434584e50de21eec14986590f461a94368874d02561dbc04381d9026623e40d6839319090a6e11087c718820b1c2c08ce8851314b41728d2d013603b432e83f91546131c1088bae81b323e43d1874d06a206b424186a50256021c332866b064a07bc34586d10ede076409981df021e1ac41be82890cba180c06c42898d621e8c35286d10e9a04ac3b7808703b204cc47c81ad03be043c332868b06a219ac19281ef09060df43bc86750a1e))) (q (q (ReplayFast.packedGroup 6 0xb2c27247bb8e2e478a0cac6a5032906060c0874900811ece5c890208f632dcc76647a98cda0e423cdc7d50fd91e66269887a8d871b0c658419f89ae067a3c5d0eb0f911e2624b8c4c8edf1ee42d5463b8d5218ea3b5c66d0ca51d663a08df68e0b0ff4382474780823bb2349c7e90d251cae24d854114b91c8e00889488e3f009c00880cd088e097466d47118e763e1a387c8e310b11c2e1458aa087ab102420384ef07aa14846a181928e1301fc1ff823e8e0b19a47ee470380d6342a2d4c45b0fe913de2228d88892b01e435684f7092212542e285a889ef01e427b84870b52221237ac8851e291bce35b8e628de31a046b380488dc701f41ff8005001d1b8614f80c48db31ce473546d197563ca2366c3cd157916c6334832c86771ab41bc85c50b6213cc786833b07aa10e2250c4af0b6a1282365c73b1cf51a5e0108e048917122c41f84af1a6e238c34b448b80f220fc8738d37007a122a35cc7412035122601384888d6f1cec74446a78e061e32350c93f20d11a762ab80408d33110c00d91ec8d2b1c84369458989321622349c8c3110d1a468e78ad28d1714dc479468580323262329c3fb19bd17d622680211569159e24d8a648ac7125c688445d888217d2067c49b019d107620e841a86b70c1c88483a302e6048a198c5630ca509b610580c080a70c1c88483a300a6048a073c707153a0fec07390e08247155c0918880826b159c18e8135220642d205bc27704da0cc41ad845d016e2c0232dc3e92261196600d8a028c9b099c690848304a107160e2888303c1108e2118fa28abb11342ae4639888636322eac4630ba918c6010846a881701cc3188a910a6e14ec382840a8c6322ac457889f117a102c29c90cc899f124c8e584ce8383070402b462d8b3a166402b42d58a4a0b52311c5211c2518760618709028a003a069c0d30c3a41f426a906c8c3b136c26b905e8c2f081c06146158936019c62146138c421972308c5250e19085610a814c820300140808241205d183e27286271919183601486f48c0746942f7913f02a5066627d81988be72bac20d45ed901602ca297c52f19a1121e27384868bd3106c440830b152e166423845e7818218a4281455d8e3215722f2c7190bc30a9c23d442f86f2197c21745db83aa1ea41cb82388bb33bb438c8eea87270e4c14e45d385ce1a82171c2e31215170621a827e8b1f12e420d42e18b820b841758c568abb0784678855c86771ab469d807d06f213cc786833b067e18642e58d370b1e2a742e945d7a11e424438c90888bab118432e45d38e1203c462983e317b916de32e88d90eb112362558d9688671a9c69a84ad1a76234c246843319a116d603e8d488b1b12dc2c645b19e1a17c41bc458f89e63664252858f0871167e22884530cba2f6c2b7820d021e05322c7c56d0cb91636230841a8b13230c454847f0a7242c22c3c019003638ea2bcc019093e15e22c2c49f0afd16065ea902e8aff1e6c2074485890a1432258c61d0e8d129e145887886cf12c4253865c86cb23141b383651f3d12ce38584b30f7a1c3c1f18bb08af70064404840e8af3347c1b0456180d601bc75d455d84ba1a022a5cda507f1065e00e81968a930f643a088e08a8f0be414e82e70e1d14ce00483f90cb62ac2294c26304ca0fe228ec26304ca277c558451781be29d21e5c4ad0796220228ac7a70e9d144e066801d0af514461718ccc8a1f176c2cc865c89db1cdc74444e380da43da096c02900da04b2270c31506c62a4a135c26b1b29137e00e8ac8898f1d0484244c1869a360a25dc04d029512d604d8ada894701dc2ec427f87fe09fa244c06b054a208a23dc28b164110fe24e81bf002e292a21ac009095e439c42c843f0f861c1c21a918708a213cc277847b0cb910fe21f865f0912334a250c00921ce216469b848b8bb61664243c4f70cb91206356891888d709741214459954e353222ac07300d63b2a227c353235510ee21d90350b6e408221dc5b30b6a40aa20bc2ab082d108e39d8fbc883f1d048294417804a137a1f9c4d719b20f9e3fc886a87b7127400b85d486fb135c1be43d98ffe401a082cab310420412091c11f024603d425043d7a3ce356c17f81730325068e1eb81a31d810f5e15282ab1fbd0f3629f804086971d3c3aa859b06950ee603682ad16f50ece4bf8152839f111c12e88eb039d0b7e16d82df0d8d0eb6351865d0ab212dc39186d0875717bc8c38d56874319c41c8d1c708ae0e1c2eb843a870f05fc54d438587c6379a19bcb250081021619b808487031544449437f80f2324a1bec06b14d90dce0148da686bf19bc4a2418f802e063a199c01506650d5626b884686a3008c414434386aa36121a0cd6f1ae50cfe2798d38867b191c68e433580d61f9218fc02f105107f60fe823886370edc1c7431180d622b217dc01b0f9d0bc600c8d1a85df009c34c42ed91320fca16bc0f51c6d07b61ff81ec817718a405d42d58d261162168c61707650b360358a98858f03dc6a942bb80e60a02154c07309010a6e1da8c48852719b456242898cce0bc2130c4ff17a1097e2f88d3c847b19bc591422180e643fa10fc4c1053207f48d340518a6201444334219854a13541ae911d197907f611a888108361d2c36c86d70d461a520fac66908a9043e00480c9018607d40878c5283eb00247148c5a83e3) (ReplayFast.packedGroup 6 0xcd406e8073125a080c39d9091033e3bc2101c3910cda115c0c9841b0bee08ec1fe80e500f634541f387af0405079e07b83fd03cd080e03d854d1a862f6c103843901920dd416083df076e45140da41e78ade080c21c81530c360c9c1da81e7036910ee22b8b470a9a070429680ed07e20ba459c8650866b0cd413043e78caa14b40e1433587421b9a130c74104c10b6618388f084c3152413080dd05b21adc00c83fd0482003c039873b1f8a01ec77882f3854a0cd2177c2f305090b6612083fd11ba24b2168c0190d250b2e39f8ffc84c32d3437341338bee153409987a31a8610e430c82ca81bb098406e8b910e82098665880dd81ba1ea4168826101ba1c1c24b8457032614fc1d085b300e217e439c88bf1fae410c2a688d50a7a156c0cf84390faa13f431142d18e82098606e87a904c201c406e903108ae10747e8841b092e067c76682a70722197c81981930bee164481681770e6e40d42a68bdb0872469416587bd0e9640bc11c8719050e2c82130c0dd0b22115c130827b0a1a10744a38193083617dc24b807102ee1cec2a6860517b63e1c21c91a50ade1ef454785810b1e0b42130c0dd08ae107420d8497128e098477784e12121098603887e7033f067c01382d881bb037417783e708761ffc00285c70b66098422089290e7a2434736443b81ba0f9c130844105de05dc803847b1252243421d447b919213fc1fe84210f16398c00485af01be15bc30e43e785de0374038854907ce16cc00285c708f639a449f873d0a7e1f3c28f904488f716cc5a680050b8e01c423d8887127e1cf4461853f0a821ce43f585df054e2a841b08287208201048848f328bbf3c6c7ec851f860e0104478447b800a208a1f3c2ef2062152406e807102ee0ff45a68fd107ce0024080810d1cc6006443a802b1ed6438428f85a5087632340208643126d043600480df0532469c463809f09860e5408681e287cf0bbc81880dd0a922d347e882a7016e40b403884210f16126c1f3902f08f6147e443893f118614fc3f585df008240d223dc2ef00e240c405b902d0a9203745a68fd1054e10843c5849b07ce40bc0bb85a50876323419b804109ca190c32283bb071e3ec21f3c71908f50ee639c85411e610dde1fe83559fba1432189c3e710f50bbe3a082ee85e300648aa42ef85de325406e82ef169a238412085c70e7614344a390911d12010400c849b16c214fc453886885df0ab406e8b4d016e01c42a482410b8e1cec2c084991ff60b4684885d70bc23a2206ec31305e20b441778c95169a00c45cb873d0e721f54821802709ae037400c87be85df0b445a682f106260ff47638fcb05de2dfc80642ef804e01c466c82d9a18a03aa168c2f106260ee4156c90d0a19037601385b300e2336426b82ad05de0d5445d82d121da21144a580b30dd20ddc28f82d901b90ee605b8b4d0faa2e5c39c903b2082410c15683f285e30c4c8038ecd07722d347e8807107fa0bc45bf903085e340cc39b9035055a135c02087170a7e0a641788e62877340bc24c80b7205a40cc5a68fd1077240c4486850686271d045a680710a921cec1898c950a1a251c77890910082135c156853f0e2e0bc414c8e8886271cec05b831287731c641dc43138a1a251c2c08ef1121a126484885d70771036e18980db1ec1251e3738fd0928b006400b8f2292530064494494180e601bc211493f80322f9249ec26f046924ee03980651d0124d66fd8aab1bf924a624d90c9110d248660783ea889f113c894491f892e2faa481c3630e0523e648188f88b1f11442c7491d97f63ce40098e0a922f245c00980171b59245e6e480111c69245673a80171e75105e26b841692172fec6f980131e45240e00980171b5523e66e380111c5d16ee2dd8db5002e37422ddc011002638fa075c85710d20912048c3fd08ae1c1c2dd800f0a5a024407548f191b20482472c16b14fe122246cc23716a608e2468c2ff046d17ee24c85fa919b0a2c1be48c59b5e08e2456c02512411c7e39d8fe08bf74354207410997c23afa05bc10907fa02dc00745f5802a17d22c2c0610e3d10fe00c858487d7018c21f42df87d60b7a1c2c3e10709048e0919108823b03d408e45db8bfa176a0f3c5fb03cd22762f786c880a7014c3b64897895a34221d5c6710755128e07a84a2912703cc70a41f78d4a07da260c2dd098102ee29380ba834319140d044138032104a0f7c34503dd223e03688e491071a945674861893629720d6c06f0359216e00a8cf6909f1abc0c2484b8e7e1cec84c4847908e36e40128dd4908f007400f8ea68a6f22a429b84109083126c20546f184ba113457986f103c111ae656846a907f432465e44eb89d62a6a41dc88116120282414c0cb018d179e0bf85e6904f16e458a48238b8e1b6240cc8b1218a202a3d7c9770f5d1f0e14387c29017134c626880991ea10b2278c4f120611f3e3e790308ff327ec79447f780f6451a3fac49b15911fb63a08bc48fcb01ec0e986b48fbf17dc2ac47938a72221a3c5d0150b8e398a121c02f09a61e2c121456380ea438222ec25b08b90a0e87b8869066e01041ac853f0506158c55e42cb8f1a0b2c3c947cf8a823cba3e5c5f109890cd6013828505e60cd23e3c7411d051f168d181ba8e2f1a940e381f7092e1c5c40c47c386b2472442081c6847f0fec11f47bda392)) (q (ReplayFast.packedGroup 6 0x1cec3a0895520f224ec70e83190f5613741218c091f8a3e1c84882b514a61c82154c073005e134c075896d1162431424d8431055214ec731496d805e345c075496587fe03ec02f806f143e003a378c0150de1257e0488df692b70fe45298959840a128a346c76d060e1e8c7ee868d0e9d0c6611b83190471255e13f809092ab006400a8db086871a943bc8342896301ac258495380be45224a8cd410469104e00c8413000d23160108cd486871db418387a300821d3c09d8342917f019400c91ce89ef005427b484987fe1ab4332868d0ea61d3c2a884950b4d1dee15e826c8e4301ec0ff877b094623622a3c6a90a8e1c543dc8d408c47423c83c8fc51f0e212478e42b584ea0ad43dc8d3f046a08e41388dae86931c8435485ab117e0d243dc85050a42188a15ac5ab04ea0af415a8d3f1189253e0108015028d1fae00c8065028d091687987eb0489153e2a78c7e91a308ec46844738c8a11ca4a6c0750972261249fc07300ca39f2487c28f1a82294c10084a291a32344470c55700a63002175c2eb04f123462ab83a30eda0c1c606454b9a7e152a1ebc11d07ae352a45fc3490c4e16aa453c073101300bc07584d3116243144048cbc88bf12dc22f41d58aae44243e6830703aa1d5218cc28704b60c623e1c01511c1138603e84e08f7b019c49f4061802201823bdc0f7114d097e32a825e8d6b01d435a475b8d4a243a387c06b0e1d128601688be8927128424946b380f630da091c307024509d613a88d08b3f115c2cf44b380ca1dea036c5b319ba1d6a013c2a500da009c359828502d6230c3e1422180360882144c59b051112c60378ea2894b1aac8dc849109621294259452f9a3214bc3de422189aa00a47d78221116614ec218494b8db2398a35bc7410d6d15161fd85448e2f1c5c6fc460f8b96101c437860e90ef1d0443b45fb89aa11142fd44598052136c1558459059924de81d8739205923c63a08e1890df0ffc47847c989b61f2219ac02900d61f648768faf122622cc26d82ab0e060cd443786eb03f602d2245c65f091523c633786ab0cc90cbe3a0873b065e41e2473c7411c3521fe0118db684f71d0413d47bb89b610ca0afd16b0556057a38bc73d1c051c3e039887e80c30074030870e824f1a9426b82ab00d61c5c14382cd024e218c24b88450f76243a470c01d151523566a5859d05ad1c3e0668cda8c6712b4204450f9d9a001476344ef9bf200146f94493801234dc257870f092510f633880090d5a34ec5ac84ef087a143c31948c98e762e3a463cbcd1dbd22fe012801f1b79229e0ff81b0912f038436344158aa61052448c66f0cfd221e35280410f4608946a1487b8cde2ab4286485fa20e455a41dc44320e520ce8ab8d5918991c7638e82509047134c473480f8cde2ab23f3c49b06651efe24c833288e7171423947bd912e05e468c44f7804613da09bc02d026d1ebe33786528f5701bc87c88788f531114653479f8e723a423c5c49f00ca2ad2370c0731cc10e463d683908cb70dc41c6865a8263007c0ab8131156504de2b5885f152a04da36ac0df0f411a4e3cf867b8e821eaa336d02d200e40bc37b8e628ca30c143aa46239a7e1b5229ac1bb0a6a06ca30ec0131065183600e8702821f13cc19f85c1021d181600e81ac8a5700744814433803a14aa1c8c61b0b990cfe22b8391153a34ec19f43a788660e9c1d58d34867f197c19f457b80e206fc24d857a8bf3126c0338cca8bc312a42da45df8972117a295c0610a550986014826086a3101c20484d1092e0d422ecc3ff0b71097e296825f119516be00984ec8b231fa445988c3101514ae00880cd101d147e03a80df0a2e20ea27fc7b521da22bc45d832e89db01cc64188f518bd138e24e8017190511ee032847b002243e2239c07d090e11ca270c54d0aa6350c24385c508e5133600881e688f70194521436180ca005c1b0423f80fe08fa1f3c2a7213d0d8687c836086eb136c035884c866b136c306431580120f2c6bf426189b62242101c4d101961b820f3c023088e23ca0cfc01d09c5039e2768e8a81bb35dc62b409181ba02443d940dd812203740f380e708ae064c20d83910bee125c32f866d04c201cc18b850d024a2d1c2a681c101f214b40cf81330e72132c82187af0629067e07b8073072219b422b841b092e40c40cf82031d99098607383910cda115c20d849703ce024406e83fd001e017c130873916f2410c8f48315833e1f52130c3fd01ce003c02f83910cda115c20d849703ce024406e8fa5206247a40cf8ecc81cf079c04880dd04c201cc2a48005020228f450f802b003643dc07580e684c3079c04880dd07fa003c18a8549066a237403d805f016e1b6424d82611d9e009c15287390e7a40f41fb837515ce3caa130c7d50e72126c130850d06eb0dd464a819f20850dd6486819f207d0cd606e8b78862b0ff4007805f016e3e94803902d11ba01ec7318ecd093609848178c95033e40c2130c2a5051615e4590867b0631081e39e903c83cf079c0488b4d172d079e0488b4d1fa1039e64a903081231d045fe8741040e03741fe80910b7224b2048c0dd04c20cd410380e7072219b422b841b092e064c11d8591125a0b0c07b809102d2059c0f38d43099a16342958439028209ec03982a7033e3bc42ec83151911081e3a08261072219b422b841b092e) (q (ReplayFast.packedGroup 6 0x20aa1bccd991a850d9e04886ad083213cc1bc8f0d01f217142d483670ada10e2217c8810326118c24643e7989609dc0be8b0d08ca2a8c1c987490ba50f2e13b817d161a448402a87f1069e1b7a0c0c27703022c321c8c0f7000509163f887a0800701ec007827702fa2c3456f91211a7e08143e2836d09060eec3ed85ab07221eb459781b28003000c000824486933a2400b8f50868716341488a53110d0cee09d838d0f720dba193ce7f1cfa38e42218342838b0ffc20c80051ca216e4723404b809635d402587ec828b201c872410f8832043c1fd85b9041a05142e8842e826b18ec49b404b838a04d42a480c5122e2394025850d064e11ac032833b1c4d0c9e01090f701d62434278404b818a04d448b81c50a92143402580651295012e4728021018a43dc07584f1004243dc42b8007031a1f6431d8c1f126e1ec44a583e704ba111c2668723116e07840e78cdb00962b5c2ad84d106120a7c1938f72826b159c1e580c50e82161439f873b0e8203144729093026a0ab423d4135826a01bc032834888f71cec3a0847a83eb019c0fa43cb8ace1d04062850d0796160c2c2c013002238ea2c1c73b0e82160c0328e888b071cec3a08c1d05de424223dc02121ee03ac84843cb8e761d0401080c50c7616ec47285831d123bc41e5815b211e3f141b1847a8b071cec2dd874112760ee601090f710ae001c0c6906920f23bc48448f5109da097422381e70dfe078445b84d119b6012c2ad83b91f0d159e0e285488ac71d0482582ef20a504d60398065026907d626981f50d21157603780651c9d07d624b8ca8826b254c4a08e7d1c7207d407b8e7f1c8a097409a893a8a8f12f46b1446b80e624e2209c7950e0206d21e8d0b907a1102e3db83ac87cf0084003818d1746215c79490310c7640b412e8723099a111c37f858503c222dc66d804b09a2156c7b58ecd07730a7c1848327819605546a2814e838b372c2868327018a2fec2058c1f018a104c35684850ef213c449b82a70aba07141dc83e68827104c4a543e787ce40bc1e681c48827019401088c521ee230c43487b3121a033c23583cd082511ae0328793019d104e817870b2061102e205873b0e8200842868327018a104c356877904ea3a247a8846b2111104e205873b0e820c9c74480c517f6019439d8741004243dc42b827520f218c42098669211110c61538360882701943fa440b864e30721fbcacd1cd90f9e817870520590d2671587131ca107ce0f987de85df00bc87b8857054e0bbc1f34327818a2fec2868349064e2fbc22283f71c7639f403983330cb2126429f80411d090fde0328445117e0ccc454849b093e10441e69074864f0314286834917f62fbc37984450d5a019445f8327066622a42688497093e1044248853f00fa23943a34349805e2fec3a08349071e11146d68dc90e5637da1c7c741071e150420888a9239e22fc370438f8e823c9c4208e3486931d0439c8bfb1c021d040178445063e295c3f4853711e50c7e203831f08110d0e2a0865880ab08d489087f100a90c7e2688497063d0c9e00a8d0c8633135426b904c805700bc0158f66818b031428642d583a601dc42e88ee834b0c0c0d242b580321e2a121c66d2029036e52c9088818b03141ff88d101b6090c3b6830704b615242788319090a30cc60f893708860ad48198ecd1ad601f48708f6a856b1b8c3ea424381b60314468823b060e152418c8243183e0d0c154c10108321ec2121c30701b60c64153876d22121b6c06286ad07fe199411d8421005e19cc1fb868d10921f544b240db818a0ffc11d873b0e82090c884876d060e0a1c12d90910632302403e815b21c23f1406d887910c642948718274848703144688243060e30742a482410632106460442438db6031435683ff0cca08ec21091090eda0c1c33983190d1a212460440c58486031415484f1121a307a154c2430d86031403982a707ee008460f80911ae9090e062824304eb1d0439d8c1d055a4242121c7410e761b0c0628073054e0fdc0108c1d01223872062c8d1084200bc15491090eda0c1c14c825b04860b5415a87b304ea0c6403983f7053e0c9c354893708860d2481790331d9a12646b5807515aa3dac268856321a61984062846d013626c21a4c739081612648204327a06240fc81c84990886102a13ac02f04e90b5612182a922120a64183802f0e761d0415a9079063201cc1fb829f211e4224604849908862b5426890d30bea387213ac0730b05090e3b6825b0552442414a8299050e0c1c01788d104ea152413b8d4104861ecc18c807307ee0a7c15384f10d52199c619867f0f72151c1c0870d09a20b54393874f0ea61e9429f865d03f239346dc4243805e1cec3a09079211e387418c80730932444c00a82431812228c3d584dd21220af445e8622855300bc46882a9064e15243d989370ace252a193c8d10e761d04884876d060e0a1c12d854920f23a243a0873b005e03ec00c8067093613740c88412856b23442a442a991a210842a48275005e08ec884876d060e09dc13884310f660c6403982a907ee0a7c27886a90cce19fc1c78327056a0d22193c5a5060e0e043b6910905c60a742d388d907be1d541129131064e14fc2b886030f7a21b4713438f94e600cc1c7876f05c510c6468876d04e209dc12d9109050e0c1c2a48275005e) (ReplayFast.packedGroup 6 0x1cc453838f006637fc0249038806701cc01780270a1a0e3c3f08821047603143f488c3015204d401982350472450417b830515de0f8c1748ab705e605b40de8497020e11fc29c856d1bf100ce039802f0fc2208487b886910ae1fa447f88c309da1344062821f0ee60a1c14a82bb184e0a7c150835900660f841808add0a22096c5dc87530e9e438c0d4853f0aa615343db865d09722534081841b037a0e74220810702ee04ac3404033851e00cc6a085a50f7243340d484970be50e3e0098d7487170a940c081c2843309cc8d38299060a11cc1774049805e1f648528048841b37f44a18df8840700bc00d87e9115209cc06284430d32103c20884d1092e1f3c8698517057a0bba0facecd1d9e298c6dc418d80ea01cc00d802f010608ec0c687e90fc2469c07e82991152208417b8aef05d22adc05181bd092e041c4188541205906360178073000e063487b88570fd223fc45481f5088a1bc44b4903683eb37f41c88dfa83bf05f46a0829900ea0f2c06f877a838713540fa40cf914e40c2022c07501be451c697804501be34bc03a83fb019e070c23085d51a86264a022c0f90a3e01d425c84bf0cba083402241af818a087c8178497083622042308d4303023b340678414830335f41c540cf80ee037c2808616804f033c0138c1c819f009c60f408d9a7e1e741a1402780061ecc00180cf035e03140138247011a00bc0c0806709361b340628027048e033c0c080cf00ce06bc24d896d0c0d060601782a31cd1033e0d780c5004e091c04681df0a82012c01780c508d60e3c067844307ee060473241df811a077c0d741f5843229fc54f41df9cc6012c139850d0f4601040c0853f0f7a04ec2d2830509ca1ee41a141af804e1522046c003011904de39f89ee811b04dc013802f011a402c3958e66811b012c01880c5004e091c0178b81035e019c0ef808c835f1cb472e4137a05e009c5c08e63018a091c025803100ce473c461847f005e43dc434890909660232013c02700061eca013c02715fa009c0178003026e080c00b806703ea1f8439c88212086012c2c6854704e603141f3800307f61a8c113850d0f460104443874f0a7e153420582f721b61e340d78faa8407000c36c41378006009c1e88850804f000c80a83d11cc6005c09b902f0a1a009c766413787a2398c00b8067009600bc81787e1104243dc42b827307ce0fec113850d0f460104819874f0a7e04dc17b90db1f49012601787d90ff6111c12e894903c2080c024427384e62b722d5c74109990f46001804b00620f4439c873d1cd617d42d5846b0f66127404645ab802e39aa1e8c003202a398c810846b0b5600bc00b8921093a3b341b087dd1f4a01ec276829f100a0f420b3c16704e6175402d462386a608ca301c017140d133e26786a68beb3804048901c8ba7228c45e8c4c843b08740d4430f88ca09dc0be830f096a01622e8c1010b8d16ee0fd896a88bb4014002902086bb4294856802f085a11741ae410d821a42ca1c5c86911fa29ec54342a380e6051a046c28b02d600bc8e78921000e0d84613890910020a8c36086bf011a20ac1c58d5d06d2222440a45ab89aa32d22d4c7e91152358455a877f20c50f2e13b86d50795161e7a180131c2116168489069101241522c1c013028d15b63ec81cf077113362c284cd1b99159e32a817089e739f44058e8682ff05fc28141cba326072a270c7390b7513362c280171b611236017869688e701d406f82bd08e5120e10280c088f70af486944738182081436344638e7a1e7a171c23905c608da21cc8d9072a0d9a217c6370b990d9e8a2915111010d2615386e886870fe469f893c86771aac6014327876e0bba192c01b11c90bce03a8d41112e0fe2177c3f91a8224f2123c9451c6a006c72e41378b7201ec7b5831d048e0a7c09b40038096000c39d8741018a0d2404884210e761d04062850d1d1209d4032878711ca3e1c6048709067e10641b380db82021522001c73b0e8203141a480db0096000c3a082ef00d60194715850d05070a0c24042ef87f60bcc28686ad0cca3024141c6ad00fa00f41e984e1095611cc21740db8e761d0406d80c50691063e73c80171e7d036e39d87411d1203140258741000624fc17983e70e7614346048c1d20f23d4401782ef09da1f7484884d1100a036c7e2832706c6063c02087a3066e169419d84e481b70fec3fb85b91f0e13743b4825b053e08d48908add1a8a0d0c3f840038e76031400180db05060c9448a40db8e761d047448c1d005e0ffc39d874100ca0bcc17785490a1a30248488d0f1866125c06d4325803638fa141c0191229000e3a080c50006161c79b80171ce5000e3a0893f00960bcc6048741127e1cec062800305060c9401787dd100a3a2439d8741018a0c9e83c908f1ea20fac7e24325a0ba419473c8f3f1f6e0a2c1f5893310f10a0e0018741127e1cec0628177183a473c46188a90506152419283271d0a3a0c1c8c49910610c9684786f721110a0e13b817d07964484092854905f2188a001c741127e1cfc39d8c1d000600bc2a482832125000e3a0893f0e7e1cec60e802f239e22a400185491d120c94020853f019e20ec2084325a0f6422c22182f080071d0449f80c5183a00bc3ee880505de1cec13b817d0722000c56f8287001a1e847a883250196158c83b8e870936))))) (q (q (q (ReplayFast.packedGroup 6 0x1241f180b703060ffc24287a300823f740468f41027616fc117855908b610a2001c003018a1fe4010804b009200041ff80c504760114200850d00823f740ca808d0b7e156402d802b00b9016e2ce85990caa0f8c02d862d04ee03b433984f904162eba02ec0210a1a0104000804b009202340228401018a16fc2ac859d0b3219542e5801b07c603e420c80ed00ba096c52b848919762ae476a408d89ca0eec8e4404984e60232022c021009600041ff823b0a1a3f74022867307ce0f62022c0210a1a01043d180c50002012c13983ff067604ec18283430f7213942df85c5075a2b042a44021800603143fc80030042031402282470002152447282a8808b00040258d3b0e0e2a7422b833f06f210ea01ecfa5000a3e7a010cc1f005e00f4022804b07ce00844a587eb09e1011600083ff067500f60628049007a091c01080451cbe406480b901b00ca127c2f2404580022394022806500de39947138e630dfa071201ec04b000200f472f9015002e239476482830cf500f60178049009609cc062800107fe033c3568665050600f452b812b002e23940a38ed2825700bc7328e671cd2389c38c814709b604aa01ec43900fe1c2420385cb007a142c3148645036a05c41718a5300aa08bc49e40cf87ee005c032814714cd012660f80010a1a0ffc35586650092033c062824714ae473c45482430a9215044398410819f1aac03f84070b96133a024c00100961434141894b002e06f2022c02f239e43dc45480eb207e40e437b8e688043400c8058e5d201a00bc2184001804200043a080c51755008606287f90003000439d8020800300043d9402180022ffc814800180e6011400080910fda008400990f7084203ac13a4045800202442868d75121a008400982a309e1009e24e91568003009c0008bfe8067087c0678044804f1ecc000c027000204d456f80330a1a03140398049043e1a943d18041234e03f414c86d30dae17dc12d82770d12125c8f288370d9204bc03980c5047625b439d81ef123a053c26e8f8a825f04bc39d9071129e383a024c04900e604d4019802f02d6063439d8180831b006c2a44181a1ee03ac82d909b15ce42420becadf1a82254411c827113bd05ae20080730e821cec2c24135804e143400081350d5206ba09ac0490002143431d802715be00cc062813503be05f209ac0730c761d0439d8549211e1efc3f6412b82560d22097ce05091a160c82640cf8d521e8c02091a701fa0a6406786d70bee0c14180826f0ab20bbc32287b909ca04bc3c74049983a00ca000c03300023072022c6a50f46469c07e8299024e1b4c18082ea800300bc019850d004e01cc024804502d604d409380010036239487b80eb03523bca000cc8b0476068c00041278d4a1e8c07e82991c621b4c1378732800301cc3a0856305fa3b64829812700021d7c828413582d601cc062818d026a060400d91cf035242542c49086835300bc4b38741211906060c6841e826b1a9409a416b820605ac0bec54902db006c4728c0882d701cc01780c5043215244b38c12825700044894045809200cc013821f114e0114095816b054a1d040e1908d0302040a0b5c8a717bd04ae139823b00ea037c083829f0256134406183c31a8224f41604045843e304c02281038e822412022c0c5008a0e2c604404980e600bc01980270a1a040c0b6816b21ee03ac4738bf500e600bc3ec87fb21ee215c8e788ff1152020c11d81e10de2068c03a804882db01cc01780830476033c0b5873b239e43dc3ec88a911fe215c0b6817d098e1fec01786f120b105f68e788a902fa23dc82b417da39e22a4579854882db01cc8e788f1115205b470485891c2d05b63a08e07093235820b5c0c50e823682067c6a9019d040e062803300e61fb4009873b11ca1d041dc40cf8f46469c07e82990da60c0439282788067009c2868033019e01cc0b69003003606a46fa817d050e0a640b590191d92037c0819014835301cc0b690030042253c80d86a9202a2b9c0d7901882db087c31d85df203605b46fa80210b05033e013850d0066033c0178073035205f414c81f50a92006c87b80eb207e2b9c81841f5804e143401980cf03522b7c06281df07b2006c0dec8e50f6106a6039802f018a242c3f490f7115203ac0d4900d1bfe40c42c484450a8240fc20686a50f460a6441241a9818a242c35481a9035f1e8c14c8694835322a44598073035206bc3ff8589066241020d7d00711ee40ba0d4c20d1be505b60be8277161a2a8c2328b371a49033e453863b20861ce406741358f46010414c86d712ee1f7a081c541003601cc5738bf1182e00ac26888cb1f4100ce60f8033020604d48168ecf0442402209ac073005e152400d844311ca1fa447985371d99040e0398027020600cc0c6813502da40e209ac073005e031410c8135206e40b45739008831b134c153812a82db080c806413580e61b6c1018548825701cc1ae886311760aec593847c8207040c0628033121601cc47281f51d8d040e0138075018a00cc4858073031a40240248df28067009c28680330206087c09588a71da640fc1c590388257087c09a87b1054a070c0c08851035d040e019850d005e040c6ba91650b5d040e09a8d750026097424487b08067009c0818032820f037c03a85e721a5040e0628045114e13c2019c02700ea) (ReplayFast.packedGroup 6 0x268404283c3131204a44b982bd008a0ffc3d683b7078a002c28186551c5214840b886b50fca04542e781da810b037c025826d01520ff40278243000203fc2bb800b07fe020c01890d30182265c10880d70db609e410b86550a05015e3088504809f012c331800104860ff41ff866100620e7c0618109009e080410783c3077e0f1c02b82150e2a09d44ca89cd133e271c3b282ab1ffd015e084812507fa198c1ff8661232e04fc6b687150afa165413a89cb139a267c4b8875d0109013e00683fd0506056c02b80010486030c0848663001a0fec1fe800b07fe19840e681530976052c44981a1046a013c2b8809b0132190c30c81b30ab2076c1508715034609d44d989bd080627120edc00d07f6002c33183ff0f2a06ec4d689d1138226e42018364839b0ffc08483df024a0ff433186610eee0ed438a827504ba0a4c4c389cd13521ce40fd415b80ae03a406183e30cc60004121800d07f60ff400583ff1b3e465c2828153029a1804321861b0c4e0ed4026804f0ab2056c3ca81bb01fa26e44d689d1098a0d9420189c080af000412180c3021200341fe800b0cc60ffc330805702a60ef41e083b5039a0b2438685250a0a186c0dd8999131602ac4b141cd87fa198c1ff86610e2a09c202bc1cd02d2164c02b41cda32e00041218109001a0ff4005866307fe198423785710c32076c0dd82a1039a09c613a899512ba02ac4c341bb8f2a06ec41741db9392262c05689628187003406f820b04da054c13885970295011606f800b21a6030c02283c3034a0bba0bdc00d00160ffc0bd85cd03b606c2150c243057e0c9a149c3fd07fe3f3c7e684d51faa0aac4ca428387820a0c0a9816908dd0a0e1e383c10295085600683fd00160ffc28282150c9e149c29080a10c6a05840f1415b848600341fe800b0a6a054c3f1817101fe056a06bc3fd0aee03fc4b089a1059e035c1d482af102509e61fe83ff0592037c3d6800b018218a428186550a42148c78a8a6103810116121800b01be434c06183c305820b7c4658044842f037c12183fd0016198c1ff90d301821eb431485030ae614843f282171666173c07f8795105e275213ac2751fca135c7f4427589b613547f741a385860ff41ff82c902120fec7ed81a306322652138c00d07fa002c06181530c4215c2137c34f069a226a136c00b077a0efc060425d87fa0ffc16488531329090e330830a8443044c13383391a420bb446f839316d6094210cd16d189e15d2106cf110fa208aa101c64b0ce245f428486450c2645b20facd810ce216b41fe841d043e07540818547070e45fc22981d107be0fbc32e8367041207d4040800f040603e2104cd5711a60fd2101c20f0ade0c8c0a841f5841206d2097d1431a7e04bc11a41cf8c12073c6dd412787fa32ca024ca970f46049c02482670672044c1f1819502561c72099c4b7026507be05b8aac83c3023402441df860606320e7c445088e3b6a047c08f0f41019e03382d0838b128443f8eaa83873edc76f9067120640520dec56b03cd06be3308dea8353052c0a98c35069e188a0c6ca3b047a0fe4190818c83330adc1364135864204d20c6c66f047a14a412b418b8b3215620c1c883096e221a0c0c345163105f6223806082db0ae457c835e82d7295428e895082b726844b981291311051e17180e7071a20341b782510416099c6bb413b8f42467c2b3881a826b0c8c69f412f8a5234fc522412b8a321932081ca551a7e08d411c83050a5103ae52a82b301d503b62a38a550d4619bc20e829308a628ec32e8199039a03ae15c8d3f0f3a0fe205bc001016d039e3e98235098208e2067c18b0471032e01680291d8616e47b040c58002251a05bc0b7018a19bc37340c58cde2e5a05bc66f128d01760148fae80b701ac5b1404587e20b7436a402f8e823f9a010c07300d63b92001c46301cd00060018001004216c428640038006017402d8044800700041ff8021008a017405b850d18661ab4017800300f21ec4278806b054a136c07588b1102213dc6c58d4d1aea1104065827700b102de02e8045018a3c941928ec880bb017460e80c5000600041ff805d0042143424a8c33008a00bc13d80cf08ce02da067c04500020ffc010850d1866017413d802f018a000c0f68adf079602de5fd88750e821cec3f6831f1f89017660f800300020ffc010850d092a30cc022840109e2017485985d908ce13bc01e806f129d0176153802f018a000c00083ff004205f41f18c3303da1ab42f08731008a2b7c11d832b0aee0f2c02e8bfb10ea02dc7ab831f1ba902de18e856b190e210c66283c50dba331a02ed0331e6238043778f72805701e4257885900a2028a010c0450056008402dc0c502da2322022c001000614341bf8548805700ac08180208057000400181ed005617442e08548805700041ff823b008a00840008d0f092e000c6bd86db018a1d0439d88c90a9209d4286801b005e110c0ad8ab500de3f12010c93700b600ac001800103da00842e88548805700ac02dc021018a15243d888e500361fe2015c00300020ffc11d802b0096011427c847a809709cc6a0879d05dd00ae00083ff047600ac022c6730ead00ae01080011a1e125c286815b018a242c1a08c1f0a9235d40178831156a228403781cf1f550086001800106fe1432001c00300020084062804b0a1a)) (q (ReplayFast.packedGroup 6 0xa1c2bd883f1cc61264086902e82cb03540029031152e40b42218a41003603cc07b800900de03d46fc82671a420a1c0b28497092222142da84871e2a05e40b4875b00a905960028a410036103c45088a311d6201447690e5144e398c0f6902e81eb00244a48d87066502fe06a8549000a03dc01e800d0616199427780bf0e86408205fc023000a290454b902d001a01c44b3885b205e32cc818408386c60074009870280f71074228811d1b0219c407a84390c7e020c0da807b017e195a0b1cad111f5056e1828514827f134c40b84ec82670c2c09183a30b42113a094c6290c4a0c3208ec41d08a2114c31b8208822b026c34e80f880731aac1e980390cde203c18285db094a1d4427a8d42821744b408540b1891602c2085cd2104ce091206ac0d50e821c42058c009095e21642f480b107ca148c0ce8382806700cc0e241098672099c13786d481ff14a41fc823505b6094200fc01f0d06004c8d640ef8516180a070c5b307d6127440088b92199032e12d82671c3a004c00f84370fb241543fd86830882111c20e90688187148c0634085983a307a019c0a90052128400e8dd8805f00a402d400780161d040038a97001600045cb400b805e00040058fd0805f001c54b80010dcd001e00384210016000401786ec800f002c00380010109001e000800b0066001c06182308067030c118800b01363f2c7e984431fa21d8403980331ca6006449485a50a76079c0f08dec8067002c022803281870004005809b0186001c2038409175a134424b871f001a001472c8ff501961a12061cfd1000a3f2a005c60f0136002c08e80ee811b368c3f4400b853203f40e3914104c6294c07e82630532233c35280c2800f1d8404680e10e8203fc8e48359008a00bc04d800b1e3e006c0398041184e1f740038287117a227c0e38497098620c4626818b0ab23fd41448ff8801700b4497800b1ec103fe022809b079a170c2d2802f00821e8c44e85590b3616743a782f700e61d0478f801b01fe3d8400582c7125e2da408440ff805a041487f8df109aa25dc084408d81fe026c3d180ef011a0a5c69f83010e9e144411b40ff836e1d842d283cd0f7a038604d871e81070ff419e8827021500be01785ad0dcd00be01781150106183c07040838c1e03fc04181ed183504568a180410f460c1c2a88a970229020e23a8083023b01043d18a9701c2450c1838551022b1dc43a740e18d4a2a5c3d1804105220a6404d81f30eb6295469f8a53011a1e3c2e187b905ea19542ac408388ea038404180ff813603be02081c7221207ca070c09b0d4a038473781c701fa4504467826314a6030a070c1c7092e1b2c3a0804500823cfc29f816b003601cc6c7808c81871e8c0b581f70f1e1ee479a4057910e12dc02b409b81861a9404d80e103de2464443836b06da19cc56f854a81d31a9448c86871105038622f84b703de220a04dccaf0cd21dac31980910135030e3d780c281bf0074008913281af0f7c1df8bf280f701ec15b848281871a94667810306da060a056d0271bfe40e47978fa91ee2410c0388013037902ae1fd84d30196317c3ee8441117a1e2420d40a380261eaa050c77d1096081a022c1d300ee03d4022804d014223bc0d9820503fe196c884828f1a82248c17f80d681434424050861f094618642e480f5008a01340e98077052a0dc41f08de910da44f2050c0a10bde02b2050c0c31a9e011405080e1014602ac2e6865d11aa0bfc52989591a81030e02280a101c202ac07a804d0be22a042e681a52282256a050c0a3015603d4022804d03a601dc56c80a1053217c406184c4814703d4022804d03a601dc32a80e30142097c2908ceb0146035e16b91350ed902ae07a827e8147074c56c804500ee03d417f8d41040a0e14063404583a601dc07a80ab008a2b64050829505aa028c2f8864709521732051c07703a6011405080f501562b6414a82d50be20a642a2827f0989011602284b52211011605580f51a9e028c14a82d5008a03bc32786470b9a2cf406b40ab808a035c06f890f174202ac433823481bf058c17f82d681af074c07a83070eda0b5c1a99130818701dc0e980b10aaa197408e816507ad02c625c80a10a62106a056c3071a9502ae5d0852d1a9d028e0e9807701420b946a7409b80821a94441914d0265011607a8077008902160178fcc80d318dc0344015802a17ea02bc75b0e52221a005c00b0ad1013e2a08d9a809b002c8594045801e002e139800104860ff433183ff0cc2013c025857701fe0114084800b045a0f0c02682c90c52015a026c3fd0cc60ffc33089c70e2a09d2005c0010486011408483fd009e03fc2bb804b0fc600341fd800b131207ac04289c7016202b44cb896105420ef44d0812912e6146c02689b7046e08d408b80990136273c0d889bf08063e42042c2430002013c3f1804502120ff42bb80ff131207ac1fd800b07fe367c0428505231e03a429080590382028c05082770532074c7cc8f9b1f22108c31c8f92810b0ff41ff80451b3e013c2bb8243000203fc4c4810900961f8c006800b0cc6186c31389d503760a841da8997134202ac094896112e601343b68170808b0ff40278243000203fc2bb804b001a002c33183ff010a0af41e283c3076e0114061861b03762752061c3fd009e090c00080ff0aee1f8c06f804b04da) (q (ReplayFast.packedGroup 6 0x12c06e808301ce02fc07990651842314480a8e79031e3b7c18a829705221eac1b181bf20ba06341b3801d0592231c7068b750672044c09540e181aa003402580dd0106039c05f80f301ee3484070879b01ea063c706801d0f5e070a07ac0e701c21e6c06a800d062a08d412d8d2101ee012c04180dd017e03cc612874102ce404c6fa891708820074689841a817f087c05f40e7801a038410f80d501c2039c11a813504a20adc08140e781aa0384004826701ce040a070c08301ba012c05f408381ba003406a80f301ee0024338841d1b0204740e88265010603d40708deb0a5204340a1810e821b087c69f859f097a07f2070c671021a0ddc070410d9b02098c13280f3083a07442298671070e0e84004817881c3360412d841d08820e8407040f59b02098c132825b083a11041d080f7047a0524093853301c31d0407a408381aa00346c0826304ca096c20e84410742037407b8083047a052409385330219020e06a8a9701c200346c08265041a03cc20e81d10742037409c81f5205e3d3470c908d01063bb209ccd8104ca1074338817081c303540068d8101e610740e880f701ba3f0410f85470b3e07d206ec31701aa038400680dd027205940a841719bd614a40b583050b3e2fdc0cc416586c6360412d841d088219c41d08a9701e609ec39d850d1b962324844843d00262aac5ff860d11fa3bc44038deb07d605ac7444151827201bc06a800d01c2360412d841d088219c41d080dd152e40b45208df920622aac00988fd0a1a201c87b843d003a408476683eb1bd605ac7314139855a038606e804b0d41037606e8139028a21bc09c804b01aa03dc61280dd027205440258741080a397c070901282a303540a28147847a05aa0a2c04b0d7104e600680d501e600241d08671083a36041c3845303a20994131813902f2050e33880d51bd605aa09cc0d501ee00346c0826501e610740e8811d0d62002409c852902860524087c147021d050e3ea800d1b02096c20e8441028a00341d08dca8273360413280f3083a07442298671070e0c8c1f780d722ea05441e2856f1a8622042db850c81bb1ac406a800902ca060c09c80dd07be0f8c14e82350faa039e15b820b1aed037606a818302ca012c0738afd0d6204e40049137028603743ea40e781aa1ac40c180710db6003407980e703160ac40b883f9083a360408e81d1021f167c32187c103222fdc08741998aa61d420c8c11d072e043e3c8810f109d062e16288df04c608d20c1c1650db6012c00680d503061f540b580f300120f841918deb056e066410586710916038c064817f0f5a0f74322817502a10596025816503072d3457e416582ca02a400680d501e600240b88671083a36042c7845304ca098c0e881798a660c8c06b81510ade1974247899282e3012c57e40b18012324c0584165809600340b8825b02ca110420e8afc82e3360457e41679bea018472f416581aa1ac409c8dcb028b1d04030894a821b3a1470c80611dd903d66fe8ed101df018473340bf973a4192038c3f107d20a748a0404b80e2012c05f9047017e01c439e9032817f01c4025873f118101c6283804b817e1cec06a800d00e2043409c830b0cbe124c05f83171a420a1c185866f04ce2a5c43c874117fe160413d88632112012c26988450646109c4354071817e1d0405f87ed00e202fc011873b001a035407b80091f8a064483c831519261ab41e9908f01ea3a22038c00d01aa2a5c07b80ef028a3f1484481911c3a01c4223801300462524096859109a23bc484881f1028644920a2c73b017d03be3a080bf817e372c07780d5152e1084006830b1a420434337828702720514428885509e201cc06a80f301ee20cc24b837d0836220420a87d4828b0354006810d02723484143830b0cde11d454b902d205e40c41be8ecd00960adc08340ef817e003406a800901de40846fc8315192604e2077c69f01de1eca086c30b0cde197c690826706722a5c07b81351106094425e86cf008e0c6c5eb822502cd03be05f800d01aa2a5c0048315192604e46fd8dfd021a03ba09cc2671a4244b402a82f902720942086c2871a420a2c6d640ef801a002435683d3092e324c077886f09e103be8ab87391296241c0a286e4817f003406a80f7004602fc086867916e2008c0778851062a2e42077c00917221ab41e98c93092e1ce40778e6a821b003406a80f700123e945209021062a324c356902f1cc60f4c07ac49701dd02fe05f80f5112240c207ac0bf0e72224482140bf81aa2a5c07980f70db6134c07a810d017e3e9a086c0d5152e134c07a802301ee111c21688af117a1e645b840f58046035407b902d1f4a290422380710026317a05fc0231e5640e40098476801b1524006873b0e82035454b80f3017e143407a83171192422403780410036110c29f8b350822008c45187ed10ca3484080c28710f103d605f800d0e761d0406a8a9701e60c5c4649089211e224400d84432122175c07a907900e212642e9840e81eb1cec54b87412112110c07988c9003622448488261181203dc00486ad00de03d43f68d21050e15fc21f84970dea1ada05fc00d04823072006c549000a003480a8101007b16b4286400d81aa15240028a4100362a5c81680f7007a003422180bf0cbe19bc818850d04c2143c0b2845d00e2216c2698df91a42) (ReplayFast.packedGroup 6 0x52e27084cc82930c8419183f8828b080c32a8218828709948d48232827f2c7423e413989362a341784005800a05ba098c0050301049e00288dc824300140d4411f800a0b6208ec00519d5046e0028952822f00144ab4115800a451a088c0051039043e002827e821b00141d9410b800a0762084c0052291041e0028afe820b00141094101800a052a07fc00503c903ee002913081f300141c040f7800a42ca07ac0050b8d03ce002841881d7001408f404d800a0132074c0051235039e002819a81c300140a740dd800a06c206dc0050299035e002815281ab001408d40bf800a0482007c005001d02c600281b88157139c078406380c62482027c1ef01d1006e00d804e8137035489440878d6e252a041c019035501ee13d84f080e721dc38b406f800e0cda006c3e101ad002e34e81d480131a2c2084005800a1d040054005800200140048855001500260058a97172d001600580051006020c004850d00161ce40068125022a4102004c00b001200342b284210cea049435887390aee143452a80e1101e3cc427887190df61f540378dcb2092111c0ab8ae51e422c2a004c0010cea01cc0048fcd0ec22384005800d024a03e41ea844a801301cc33a800d024a026c3388b4d1b02107408e825b04ca1104228808701f603e400482e1015610d405f843900f606d409480d7043502ae006895f204a007c34184550ffa1f5c47e8aab204d0026006841d0882360412d8009074e257c10f846b003d01ce041807301372bf4005407380e610742208d8104b62d340068087003e372a043c00b0e723604132800d024a0384798408380021aec005406f801a049413386d5021500fe12d8287045e150c43c400b8016031200bc07312cd002e00580ab152e08ec0068125007e40b4831801701ce3d2a01fc0dd001a049407580f901b6096c11a823700722c6c3378287005a002c0558a9701e63ca4818903300de0c442b581110e6e3b348569035165a026c7318581016204241478a550e32408404380830e5e2c2c01f813e81e7002c11d8017119103ae06d825b0ed9036e005800d024a036c073d14301c3014c1ad40db80de0034016800b0476049406d830b1a4219bc14386d1002e40c4819831102223b348568109165a398a06dc06f010e1b4400580ab0476003400f801700e6019473180b12041021e005823b1bf2005c6e6406f801608ec22084470326021c6fc801700de3732043c00d024a0ce408b8d2680df0e8c005ca97124e037406d8549001a0494221806f06723484143831101c2143452a830701f20424005406f8a92037406d8ddd0886003401680ab024a372c07384d301d605dc037887d01f223cc43491090ad6040404340eb8a1a03ac39d902106a23e92075d07906a23f12073c50d088600340168949085a07e4455853f11d2240402085810e32109433e827d0ece1d1435e40e19812143a06ec0ab0d41036e28688910711002e005810a817f360413182e30a3238ca055c671152e003409280ab2066422412090551b0204cc7a880cb017e019421a8e88815702ac33880db106e143206ac1730b2e08aa055cb4d0ce20034092841d1b02110412d81330e7600346fc8f29003e01cc0329021086a398a04bc441003d00e61178257049e095200bc039002e02ac2868097152e1cec05fc00d211241e403980ca812f02fc0b58a97046a08dc04b8257077a095204bc0fb001a049407c836d0136197c06a825107820efc56187950f4a1d2c2d285c91102064c04b85d50e76424483c8ef10c3a387206ac65f053e0adc023874b0326110439d90892122423c1b98ef0817f03ec006812501f2026c038810b099a10e454b802d0842089c0ad80d50cbe03745d2825901fe2fcc529829d056e06d411c870f0f0a0bdc05f40dd952e03ec006812501f2026c0388227021610e419483b5077e3d540da82390b921e1417b817f0e9a1acc29f870f020a1fb206aca9701f6003409280f9013601c4113815b12320354194824d07c629c206ac919152e03ec006812501f2026c03882270216133421c802d084203fc1f1836d053a104c11a82390b92069c12582f702fe0f2435987830e1e02fe3a687dd0fd214fc45e88b3020a13cc70d8e1910463842055c0170072108407d800d024a03e4058831514aa10e428686ad0b96104c171836b06da0a6c07f401780723fe405f80fb001a049407c8315043e1d8472c8d51002e02aa05fc03900123fdc05f80d519260b2a06ac0391fee02fc006802d01f6049407c8e590872019400b828b0e7e309c7fe83590d5a172c20940bf9ff21d84269800d005a1084092807309da138c40c80131cb224446f88d2b1fea21ac14f810710a500e60f780bf06120b2c05b800d01f628ec1858a55224a096414f80eb057205ac1fc84cd060a08e414380390e1e1a3c534403994aa2a5c0048227007102fe0f78009017e2a5c51d8a5501aa229418a86ab044e0d7c01c83f881ab02fc05b830b03de037439f80d481bb01cc006873f1c3e004c2238b93026204b426881e903e21fba06acffd152e422a006c001001902fe39f81ef1ff900360068774810747940ba85a10325012e00086ba801b02fc06a804b010603dc61280bf01c20a1c073808301ba012c00680d501e640647648315052e404c0c685b302be0512079c741017f038414380d5001a)))) (q (q (ReplayFast.packedGroup 6 0xfe016804d03362be2016c04d005a09a4119800d002a011457c815307360a1c14f8bfb010e372c286865100ca32ac224853f10d21b0c24d8190807b1d046d8402d84720034026803f1a7e04d41df83b5010e01140068291009a34fc15b8055002a0a1c5fd803d010a1b0c03a8817005a008c39f806f1bc101d624d80650fba185440284d11052022a02ac07d175e02ac060403f807e0e6c1a5403f801a2f8c11b400d809a043c07b807501ea1984331803f234e08e45588295056e00340b686490286096406480e30782140c30d87950a1900fe07a80f70cc6198403a810f009a005401c823500aa00fc0488249060a14a406a800d02da038c06487ad02be19da048c0f70cc2096415b816a807f03dc33080390cc62a5c03a804d007e449412c8153072e0e54369815d013d00fe07b86611472053c087803e80ab03dc3308039147202440a78055000e0664006817b0d65024603a8e4104b2054c1ca809f0172037202ac0f70cc200e411a8a3900ea043c124814f00aa434435980e30a520e5405287cb0161015607b8661007208d403a8055072a027c05d80dc80ab03dc331866101ea043c29480d5001a05b4071817d01cd0136132804d01ee08d411b8661007101361e78265002a01145fd825116a20a7c1808233050e02146e58023010e01260328188808b0114024804d00aa0fc41f4829d1a410156024804d01e6024400a804504ce08a40b7912d1a4201540a9829d0fe205a412880e508d204f406140498f36099c6908287169a021418580b702ee01ea022c267048600545a680fd196634840428045022604ec0248131026e091a022cd2105220ce40798a55025600fe037850c802b005401f80150f2e0c1c0978a9707be03fc1ab8b890a1900fe003850c802b00fc3a08093002a1db41838a5504ce025200ac099012637bc01f8045128200542e880f7009a02144c68ddd15ae305200ac0151506377200ac0450132024c00a8109012203aa00ac03f013225040498def150602146b88ad700290266087809a812737bc049810f0131024e6f7803f01260a7c04d804512821b0c3b6910904ce0a1c140886903921ce449b8dcb15e64102049cdef013237bc49b80451282450c0d2818d02e204a41918251226e099c04291651ae237744a4884d1b7100fe6f7809301362cf407c803f205e40b48109143034a05c409483231d9a44dc31c8084807f011449685810e7642243b69109028e175c01f40f98126026c6f780f9053e2cf40228941228606940c6817102a6042c0b08ddd022e046407d8e19211a3bb42958fc082333efc70b86051dd5045e77284230c0a384207dc0fb1b7e3aec5798cf50c5d03ee24c8ddd0c7202143388ac9003a1fb207cc29f0126026c59e8045128237bc817902d204212648a181a5031a054c8188b7d1d99026e6f780998a1a1db4884830714aa03e45f1877102b5024e04c80850ce20c2c04c80850ce203ec08b81090136024a08bc3f1023103ee04c80850212045c075d109060e29540c040999bde1084884830714aa0ce4143878101f6025404c81dd008a05ac06a81830a7e1d4c31580ea81ab03dc33081428127442418380d5012602520cdc30502a5066652a89de82f7039c30d817a8323201c0e490f7011600d4206404b809603120c7c15304a104a60d780f6820f2954113406d80da002a06dcd81083a063c0e8826508a219c408382270a520c145fb874d1a8604a42b780da831f19c4028800a8317360413282630ce20fbc0a78e41178105ce3388129001a086a033c0670a722182027c01d009d015e0f7806f0f46015c297413f8ab60382091c28b093a217c253406d82461f341d180530b4212e4238404f80263eba013c4ad0a5e1d2c44040198032000435d801915fa03cc3618019009e372c02682671132090c00287391cd63eac82184d30f3201b445c8f73120205cc11a9041050e009a027c019009e04fc1148854827f00045cb8018809f370400cc00101e637e40268fd12066405423590211cc622641149031205a134c39b90350032401c09f8497093a106c027902e827f099c026846b204208a481688992062134c11a82870e6e40d441a883306b201bc81740198936006409f40979b02107412d8096830737740bf8a790822228445490ad0fd23ebc25885611d722bc475e417f8f5647446b88640828703dc0a9826d04b1047e15c817e823b2d4412d9137053e10cc362806082330fa414e81428017155c005811e814f142432e855503ae04740ef80be812b236407d4051834a36042c7852918220034028856f0646035a028c1111b021074028854f0212450c18581830072025408e914d014d025608c80951101060e11c8181812603ea00acdd51ede3d9475380151ed105fe33785290d360fe20bec61b0a0505e606380c900ea18fa0bbc45911b60c420bac2ab0f7504c61338d21001e04c4143813500be1e6c1288d0714dd05ce0078267026308d48908237026a09440a980bd026105c6294895080e301c411a823722420e4c17c83e3155d05be03883391a4208841c983e3065209aa0b3c05f022a15720b2c05f001d057e0f183992229054e15882b707f1054639d806b00520aac02e84db0fb21c0c48985bb0dd5053e28c8346829b096c03940a1924a23d403040738fde1a4c050807302fa000a0a2c6710289) (ReplayFast.packedGroup 6 0x88c0ac80d10bba223c05a8d65074a182c6914015801a042402f8a97169a19c400a8051004237fc797809701b63dc2010c00d083a360454b867104c6087c39a824908a610ac27485531325005600680031b020924131841d152e04240c586710102009439a80211cd2005421588d911c600ba010c02500420034001810900be360412d841d08822d3401a903f1bfe409c24e8512806b003454b8d8104c619c439a810900060204124841d08a2114c0c58b4d0856238c27d80a7087200be0da80db02e50096006802501da39a2010c00d0ce200843298e69004b00346c0825b083a11045a686710ca601846ff4021850e08e40068d8104b610742208b4d002a0a2c0308dfc802b003454b8d8104c619c439a810900060204124841d08a2114c0c58b4d1cd210ac47184fb014e10e40da83bf0331000e6c0825b083a110454b8109169a19c4242807922fe008400a800301de37f2001c28b065a000a010c671065a1fba00ac015059a218c3fd88eb126a037c7338aab1cc9005673480a11bfd00360428015001a0454185830f04ce44b419c8d21016e0d14143802106462c7c0a481351a820b9c1728439233e01640a08441005e009411f803502ee13c201acecd1da23b3c7698ed51d2a3adc44a8e26805f1e6c0bb8d331cd2127481f40259d9605dc8134021801a0ce41a2805300373484133801b0275003654b800d002a0214004c9370f6200242238dca801b005400680250ff1005652a800d002a05ac191801b004200b646480258026372a010c01502d60c8c52a800d003600cc042879b0a1a3ebc1bf88b311860cba00dc11504ce023c6904015801a021400a850d0e761d0411a8287101e006c266879b02ee424200dc73b0e821e6c0179090802f3bac02d9086802b098c0a7826904ce096c00a80170472098c1348a55007e0a7200bc11504c60934134826704b600340428305029200cc00b848100e5005e02f814b0fd222cc461832f0f35005602b8072801b37bc0364007809615240068007008a021400a84451b9500560428015008a1e6c5fd800986ea04b403d886f0d85001e003800d0096152402280090a1a364448685ad0f36372c361807b09ae00740338cb90b0100260228a970012043c0b583230a1a24340a24009808a000c2d68d91002e1d047138e671b5a00247304017808a36c47158e851cfa002624c806b0ce200540228bfb09bd001e006854900960054022803704ca09a400480070ce2043401f8bf2800f00dc1348263000e011400a80850042005c6d48085004600540228085002e073c2368025103e01943a0801b1d290096087802d004a3a6a016c085028e043c39782c9004a3a7474f8d311d2d009600d874108a9005e0e78eeb1d323bb46df8023002e0ad4772810f1c550086042826904b600540228bfb00420094222802900d6065c4798155027d0096014812517f637e470c8e1702a2110c70d82b5028e36c2010c085008a372c00a8445005201ac39c874100363cc2004c04b0a92003401b826904b6001c00a804517f600840428033004a01ac02e88a9005a372c2228008805b021400a804517f600b403585a91b960174454806b1a0e23f422287a9032e336c20884d90b1602bc2f1804100861a047c081571e9500960428033039e00f43a08eeb1d323bb46df8eaf002e007c772856106a21fba010c04b0a92003401b8269002a096c0038045226e0a7c012803d0e822fec7758e991dda36fc7578035086e38ac0878020807b36e474a8ecd1d9e11e47534025809644dc14f8549001a00dc134801504b6001c0228bfb00d60094423804d1f5e1f6445487fb007a01d402a8541205a3dac3b18df880ab3cb471a8dc91e56043c5798f26807b15240258015008a2fec0359137053e0a141bd87dd0f6a3ebc45488d7001a00dc1348055157a1044220822b1e8e156c268853d016a02cc39e85dd0c16061c1d2808905a60da4446888b116a21c42de8bf1051900960359137053e00dc134801504b6001c022804d004a007408e803c804b011400a8007006e09a412d8741226e0a7c026806b1c32376c1458025007b01bc0358bfb007a02345af801d1b5501d608e828b1c3215046e7403d91fe22a403a87c7007a01f42268e4705f638ba03ec44d0df22fe203acbfb1b66392471e84371d1901be00a804517f644dc14f81ad0ce20ff4003810f024e108c56484990e823f0202ac06b205a1f0c6fc404d97f601ac5de8025003a168c4234037a23200da020c06b1a0e29a201bc8390f362d440428015008a2fec03d802d80ba22cc1d8805d116610841ba87c91ae20cd470b4007952e29543cd8015008a2fec01b829f226e0214014805d115214340038041005a14fc143841102fe29e201bc79b006e14342d68195010a34fc02e88a9005900de3cd806b226e0214683805d10d222a414082870a1a00b6020891f038d00362a4804b002a01145fd804d001a00b488c803f006d00d62bc8083006a0d8201fc50d02b61e9c3b8859b0ca100de892815304b244dc6e5808700f6197c0428023088a01941998c5f0bf2125c2688d930d8500b6026802d060a00fc0068015008a2fec02a80850ce228e40a4851901e6046c8248dcb010e143410c806f09921b0c3fa8655093603c48be84d1027200dc01a89e480ab003402280f31b96021c36180650fcd)) (q (ReplayFast.packedGroup 6 0x2c042823504b6000c88c87d909da1fec26980d309aa370c74f8d9d1d69004e007800d046a08e418285290016348452a801900060484070820f039500460a98258801300346908dcb1282003c042800d0006446469083fb0046004c07b8087006a00440044013801e0214011800b12820034690800300f61b0c3cd82ab09b613fc27680b50166004c01681e90076048477d400f801a08e41828003223234840058a5507f619c489b841d0316042406d845117e6054c0fa801b002e1d2c440800f0996049c6e5803d0029005e00d800d04720c1452a8003226e054c08f81f5046a14a41e2841d08a2062c00b8553030a1abc3c883ed0755006e338832d0a19005e001911914aa08343a64015801a08e41828a55000644dc0a99119023e07d400580db0212017c6908015004200ba007c8810c6e264c25585ff036a0202006c00d010a000c89b800f14aa054c88c803e801f000c00680852232036c084800f001605cc00b80ed090a243421c80250101005e001800d010a44dc00781f511bd0036006866b016e003c0058a55000600740548017022a099c89683390c9a006c8cf825106ce0be45eb802702d2151c2c683c30102197406b86190369005e00b8dca803b005c52a80031b9600743cd4017801a19ac05b83fb0062008c00b801f02ca00263ee87e9117a22cc00487b3006e134c278400981e6002200fc01f050e008c00b87ab001a19ac08380b7001e000c1fd80490e7e0a7c01480f3000a0944211822f09da134c3a78fc90f46169a014c017050e008c00680b71812016c03d401f850e008c00b87ab001a02dc00783fb00523a1c728805b003d00a600b8023001a02dc007828707f6157c002881f00b61fca00bc031001e002c0a5400d801a0c2c00782870016000c0148917002d00a6185800b001a003c14385ab0006005e4958040801b005c185800f050e002c52a800308020fec3cd8005022a095c12c816700320a7c05e810111f22ef40068816802f0fec00b91170a19005e52a8003002e446412c803f02a5005e00b879a803f0014715401787f60d540548125001e295400188df00e2094c01f8be2801f003c1178a551a82000c1fd810500720944440865f0e96011c286400f87f6003c025841b08820ce4001911914aa3504143805f00f201dc00f913701b60ae400b80290e8200be0058dff1ee2025c7974029800644dc14f828110c623ac434911901b6002c11b825b0672087c08880291556010c017809700263acc0cf8f7e805f00bc74e40438e8224d2017cf051e8a3c5c20b8f2c8053000c88c80db00160ce410f8111005e20b43a08020802f000c89b829f0502218c475911901b6002c11b825b0672087c0888043008a2aac01788ad0052005a022c00b1f0a3d3c04b8e1a8087002c7a68e19012e3e0a014c0032232036c19c800b1e96385c04b8c2c803f002c03b807900be012c20d84410672295411b801904b6000c0888287010a007c1888029008a010c4348281053e096405b807a808b02140888339046e096c0058a550032017c03c8077003e0c440018739009a013c0288259053e01141408d7d10d1014605b8e22809f00a40098041109a02bc66d404d801617aa00fc00b00060364011804d003e1ce402780131d41013e61388f3027e18f2026cecd1d32028c75d404b87f6041200fc01f1079011619c8758808701ac00590f71afa161a005c7cd0aae4424183800b013a02fa01bc42d0882106c24b8cbd2046111c6fb401d84ce44b40c7401983a247940c9400d8e821e02001c3fb000603dc0028a9701e6041c005800d01b60c8c0428103003a00640188023122e1ecc27684d3008602dc51d9117006d010e7978e6920623ea41ed903e803b007402182670fd9010e0018a97001a0c8c08183fb01ee00140798931006b1d0439d86b700f61b0c2c08fc50246422200ec00d0646040c0018a9701b602141fd80f700160014079803100461d0439d86b7119200b4361858100c63f12006c00307f603dc0058401000a059c1e78a9701e630ec19483df07c60efc1da83c1001a00742868057053a08d43a0873b11923e1c0659088803b021400c80310046245c3d984ed09a2134c063821d0159003620e80030ce213ac5a68d81079e0ca41df8c3b02f213f46a1845317b622042fe83b50c6e0f043c8850c800700340018035003a2a5c3388051007b042402f8b4d0e821cec4648dcb012e3e1a00ec00d03ea003401a81730ce204cc21c801d0a1900de0cc80ce806b003454b80da805f042402f8a97169a0ebc74d80971d610096084818b00fe06d421786190c360c3200ec41d08a2114c084818b1b22020403481b4800700340018015969a36e4084805f152e19c406d81331d4e025c74a4003801a000c6c0825b083a110400a8025005e00740308e60803b00bc0068003002a0094155810900be360412d841d08822a5c26b8035003a399c73281631555007600e80cd0bda037a01ac1f5001900be0068003002a009454b8b4d12be37ec6d688cd03ea37f2012c2ab152e2d3433883fb043e049c0288021075e257c6fc8de307e637f2010cd8104b610742208a9700423c9c8119025009e1c6a010c2ab152e135c0108f291e563cb41898f0a8043135c00e82ab0212017c6c0825b083a110404b80130c3a1fa43ec819719b6320c30688c321da) (q (ReplayFast.packedGroup 2 0x3411a800501e600ac04340038006003488c800501e608d40158d21001e0532002c00f001a08d412d8239060a000c88c8d2114aa0fec002821f001200447ee807280130014006823504c6000c88c80b71e821e8c286400590f60fec0048005022a03a402f86c300260034690800b0296003c0068d210066) (ReplayFast.packedGroup 1 0x1c00180010d760314001c0050006203c079800f010a003469080091b9601ec0ba879a8013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35257 : (runProg 6 (evenMask 217) (s35257,get4 s35257 0) p35257).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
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
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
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
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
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
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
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
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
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
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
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
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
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
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 24] [15] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 24] [63] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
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
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h57 h66 h67 h82 h85 h89 h105 h114 h122 h123
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u33 := (R u57 (R u49 Z2502 49) 57)
  have u17 := (R u57 (R u49 Z2503 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have good : Claims4 f s35257 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3372,(R Z7632 u123 123),(R u1 Z3 1)⟩,⟨Z762,Z4768,Z762,Z762⟩,⟨Z1712,Z5268,Z1712,Z1712⟩,⟨(R u112 Z2390 112),(R (R Z6837 u89 89) u123 123),(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨(R Z244 u85 85),Z3566,Z7807,(R Z244 u85 85)⟩,⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z4946,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨(R (R Z1897 u33 33) u53 53),Z5417,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7014 u123 123),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z475,Z3810,Z475,Z475⟩,⟨(R u122 (R u82 Z1348 82) 122),Z5035,(R u122 (R u82 Z1348 82) 122),(R u122 (R u82 Z1348 82) 122)⟩,⟨Z2023,Z5858,Z2023,Z2023⟩,⟨Z2829,(R Z7181 u105 105),Z2829,Z2829⟩⟩,⟨⟨Z628,Z4184,Z628,Z628⟩,⟨(R u32 Z1530 32),Z5147,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2247 48),(R (R Z6508 u89 89) u105 105),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3133,(R Z7377 u105 105),Z3133,Z3133⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3417,(R (R Z7705 u89 89) u105 105),(R u1 Z91 1)⟩,⟨(R u48 (R u32 Z793 32) 48),Z4860,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1765,Z5306,Z1765,Z1765⟩,⟨(R u112 Z2432 112),(R Z6872 u123 123),(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R Z295 u66 66),Z3633,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u21 Z1149 21),Z4973,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z1946,Z5570,Z1946,Z1946⟩,⟨(R Z2680 u114 114),(R Z7051 u123 123),(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨(R Z510 u66 66),Z3837,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1394,Z5061,Z1394,Z1394⟩,⟨(R u112 Z2058 112),Z6036,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2867,(R Z7225 u123 123),Z2867,Z2867⟩⟩,⟨⟨Z653,Z4492,Z653,Z653⟩,⟨(R u32 Z1573 32),Z5176,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2286 112),Z6686,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3184 u58 58),(R Z7435 u89 89),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩⟩,⟨⟨⟨Z158,Z3452,(R (R Z7725 u89 89) u123 123),Z158⟩,⟨(R (R Z958 u17 17) u51 51),Z4910,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1818,Z5357,Z1818,Z1818⟩,⟨(R u48 Z2471 48),Z6916,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R Z347 u67 67),Z3668,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R Z1196 u85 85),Z4995,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z1969,Z5689,Z1969,Z1969⟩,⟨(R (R Z2759 u50 50) u53 53),Z7097,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z548,Z3879,Z548,Z548⟩,⟨(R u32 Z1431 32),Z5080,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2145,(R Z6162 u123 123),Z2145,Z2145⟩,⟨(R u57 (R u49 Z2913 49) 57),(R Z7263 u123 123),(R u57 (R u49 Z2913 49) 57),(R u57 (R u49 Z2913 49) 57)⟩⟩,⟨⟨Z677,Z4604,Z677,Z677⟩,⟨(R u96 Z1605 96),Z5197,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2330,Z6742,Z2330,Z2330⟩,⟨(R Z3262 u123 123),(R Z7469 u105 105),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3517,(R Z7774 u123 123),(R u1 Z195 1)⟩,⟨(R Z1015 u18 18),Z4930,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1857,Z5380,Z1857,Z1857⟩,⟨(R u113 Z2513 113),(R Z6984 u89 89),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z382,Z3715,Z382,Z382⟩,⟨(R u96 Z1236 96),Z5013,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2001,Z5761,Z2001,Z2001⟩,⟨Z2797,Z7139,Z2797,Z2797⟩⟩,⟨⟨Z593,Z4028,Z593,Z593⟩,⟨(R u21 Z1480 21),Z5122,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2202,(R Z6286 u123 123),Z2202,Z2202⟩,⟨(R u57 Z3011 57),(R Z7325 u105 105),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z718,Z4737,Z718,Z718⟩,⟨(R u96 Z1644 96),Z5236,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2352 48),Z6778,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3323,(R Z7595 u123 123),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3380,(R Z7691 u89 89),(R u65 Z28 65)⟩,⟨Z766,Z4785,Z766,Z766⟩,⟨Z1730,Z5272,Z1730,Z1730⟩,⟨(R u48 Z2404 48),Z6842,(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z263,Z3591,(R (R Z7821 u105 105) u123 123),Z263⟩,⟨(R u21 Z1104 21),Z4950,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1911,Z5528,Z1911,Z1911⟩,⟨Z2661,(R (R Z7020 u105 105) u123 123),Z2661,Z2661⟩⟩,⟨⟨Z488,Z3817,Z488,Z488⟩,⟨Z1360,Z5042,Z1360,Z1360⟩,⟨Z2027,Z5883,Z2027,Z2027⟩,⟨Z2833,Z7189,Z2833,Z2833⟩⟩,⟨⟨Z638,Z4232,Z638,Z638⟩,⟨(R u32 Z1534 32),Z5152,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2254 48),Z6538,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3147,(R Z7382 u105 105),Z3147,Z3147⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3425,(R (R Z7710 u89 89) u123 123),(R u1 Z101 1)⟩,⟨(R u112 (R u96 Z819 96) 112),Z4864,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1783,Z5330,Z1783,Z1783⟩,⟨(R u112 Z2436 112),Z6893,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z300,Z3641,Z300,Z300⟩,⟨(R u21 Z1162 21),Z4977,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1954,Z5603,Z1954,Z1954⟩,⟨(R u113 Z2718 113),Z7058,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z518,Z3860,Z518,Z518⟩,⟨(R (R Z1409 u89 89) u123 123),Z5065,(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,⟨(R u112 Z2067 112),(R Z6058 u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2878,(R (R Z7241 u89 89) u105 105),Z2878,Z2878⟩⟩,⟨⟨Z658,Z4524,Z658,Z658⟩,⟨(R u32 Z1577 32),Z5181,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2302,Z6714,Z2302,Z2302⟩,⟨Z3208,(R Z7440 u89 89),Z3208,Z3208⟩⟩⟩,⟨⟨⟨Z164,Z3460,Z7733,Z164⟩,⟨Z967,Z4915,Z967,Z967⟩,⟨Z1830,Z5362,Z1830,Z1830⟩,⟨(R u112 Z2475 112),Z6927,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨(R Z352 u67 67),Z3675,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R Z1200 u85 85),Z4999,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z1973,Z5703,Z1973,Z1973⟩,⟨Z2774,(R Z7119 u89 89),Z2774,Z2774⟩⟩,⟨⟨Z557,Z3883,Z557,Z557⟩,⟨(R u96 Z1445 96),Z5086,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2161 u58 58),Z6176,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u122 Z2988 122),Z7271,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z692,Z4632,Z692,Z692⟩,⟨Z1624,Z5201,Z1624,Z1624⟩,⟨Z2337,(R Z6753 u89 89),Z2337,Z2337⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7485,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3524,(R (R Z7780 u105 105) u123 123),(R u1 Z205 1)⟩,⟨(R u82 Z1019 82),Z4934,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1865,Z5395,Z1865,Z1865⟩,⟨(R u113 Z2604 113),(R Z6988 u89 89),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z392,Z3758,Z392,Z392⟩,⟨(R u96 Z1244 96),Z5017,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2009,Z5770,Z2009,Z2009⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7150 u123 123),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z600,Z4060,Z600,Z600⟩,⟨Z1489,Z5132,Z1489,Z1489⟩,⟨Z2208,Z6311,Z2208,Z2208⟩,⟨(R Z3075 u58 58),(R Z7345 u89 89),(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z724,Z4744,Z724,Z724⟩,⟨(R u96 Z1648 96),Z5250,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2362 48),(R Z6786 u105 105),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3327,Z7601,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3388,(R Z7696 u89 89),(R u1 Z36 1)⟩,⟨Z770,Z4793,Z770,Z770⟩,⟨(R (R Z1736 u33 33) u50 50),Z5280,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2408 48),(R Z6856 u105 105),(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z277,Z3614,(R (R Z7828 u105 105) u123 123),Z277⟩,⟨(R u82 Z1134 82),Z4958,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1920,Z5544,Z1920,Z1920⟩,⟨Z2671,(R Z7036 u123 123),Z2671,Z2671⟩⟩,⟨⟨Z495,Z3824,Z495,Z495⟩,⟨Z1372,Z5046,Z1372,Z1372⟩,⟨(R u48 Z2032 48),(R Z5987 u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2837,Z7194,Z2837,Z2837⟩⟩,⟨⟨(R Z644 u9 9),Z4308,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1548 96),Z5160,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2269 112),(R Z6602 u105 105),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3154 u121 121),Z7413,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩⟩,⟨⟨⟨Z141,Z3434,(R (R Z7714 u89 89) u105 105),Z141⟩,⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z4887,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨(R (R Z1791 u33 33) u51 51),Z5339,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u48 Z2460 48),Z6902,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z320,Z3649,Z320,Z320⟩,⟨Z1180,Z4983,Z1180,Z1180⟩,⟨Z1958,Z5653,Z1958,Z1958⟩,⟨Z2734,Z7062,Z2734,Z2734⟩⟩,⟨⟨(R Z533 u9 9),Z3866,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1413,Z5069,Z1413,Z1413⟩,⟨(R u112 Z2074 112),Z6064,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2890,(R (R Z7246 u89 89) u123 123),Z2890,Z2890⟩⟩,⟨⟨Z665,Z4556,Z665,Z665⟩,⟨(R u32 Z1581 32),Z5186,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2312,(R Z6724 u105 105),Z2312,Z2312⟩,⟨Z3234,(R Z7446 u105 105),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z186,Z3500,(R Z7749 u105 105),Z186⟩,⟨(R (R Z983 u67 67) u81 81),Z4922,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1845,Z5368,Z1845,Z1845⟩,⟨(R u112 Z2479 112),(R Z6939 u105 105),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z360,Z3699,Z360,Z360⟩,⟨(R u32 Z1210 32),Z5003,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1977,Z5714,Z1977,Z1977⟩,⟨(R Z2781 u114 114),(R Z7123 u89 89),(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨(R Z563 u67 67),Z3976,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1452 96),Z5100,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u122 Z2178 122),Z6196,(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨(R u122 (R Z2995 u121 121) 122),(R (R Z7276 u105 105) u123 123),(R u122 (R Z2995 u121 121) 122),(R u122 (R Z2995 u121 121) 122)⟩⟩,⟨⟨Z697,Z4656,Z697,Z697⟩,⟨(R u32 Z1633 32),Z5205,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R Z2344 u105 105),(R Z6762 u123 123),(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7581 u89 89) u105 105),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3531,(R Z7792 u123 123),(R u1 Z212 1)⟩,⟨(R u82 Z1028 82),Z4938,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1869,Z5401,Z1869,Z1869⟩,⟨(R u113 Z2617 113),Z6993,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z405,Z3762,Z405,Z405⟩,⟨(R u57 Z1258 57),Z5021,(R u57 Z1258 57),(R u57 Z1258 57)⟩,⟨Z2015,Z5776,Z2015,Z2015⟩,⟨Z2818,(R (R Z7156 u105 105) u123 123),Z2818,Z2818⟩⟩,⟨⟨Z614,Z4092,Z614,Z614⟩,⟨(R (R Z1514 u85 85) u89 89),Z5138,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R (R Z2236 u105 105) u123 123),(R Z6342 u123 123),(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,⟨(R Z3103 u123 123),(R Z7349 u89 89),(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨Z738,Z4752,Z738,Z738⟩,⟨(R u96 Z1652 96),Z5259,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2376 112),(R Z6811 u105 105),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3335,(R Z7610 u123 123),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3395,(R Z7700 u89 89),(R u1 Z42 1)⟩,⟨Z774,Z4822,Z774,Z774⟩,⟨(R Z1760 u66 66),Z5301,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u112 Z2428 112),(R Z6864 u105 105),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z287,Z3618,(R Z7842 u123 123),Z287⟩,⟨(R u82 Z1140 82),Z4969,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z1930,Z5548,Z1930,Z1930⟩,⟨(R Z2675 u114 114),(R Z7046 u105 105),(R Z2675 u114 114),(R Z2675 u114 114)⟩⟩,⟨⟨Z504,Z3829,Z504,Z504⟩,⟨Z1377,Z5057,Z1377,Z1377⟩,⟨(R u48 Z2045 48),Z6026,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2841,Z7198,Z2841,Z2841⟩⟩,⟨⟨Z648,Z4404,Z648,Z648⟩,⟨(R u96 Z1559 96),Z5168,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2279 112),(R (R Z6646 u105 105) u123 123),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3179 u58 58),Z7417,(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩⟩,⟨⟨⟨Z152,Z3443,(R Z7719 u89 89),Z152⟩,⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),Z4905,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1813 u67 67),Z5346,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u48 Z2466 48),Z6909,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z334,Z3661,Z334,Z334⟩,⟨Z1192,Z4991,Z1192,Z1192⟩,⟨Z1963,Z5667,Z1963,Z1963⟩,⟨Z2754,Z7073,Z2754,Z2754⟩⟩,⟨⟨Z541,Z3875,Z541,Z541⟩,⟨(R u32 Z1420 32),Z5074,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u57 Z2089 57),Z6118,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 (R u49 Z2907 49) 57),Z7253,(R u57 (R u49 Z2907 49) 57),(R u57 (R u49 Z2907 49) 57)⟩⟩,⟨⟨Z669,Z4572,Z669,Z669⟩,⟨(R u96 Z1601 96),Z5193,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2316,(R Z6737 u89 89),Z2316,Z2316⟩,⟨Z3252,Z7455,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3506,(R Z7761 u123 123),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R Z988 u67 67) u81 81),Z4926,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1852,Z5376,Z1852,Z1852⟩,⟨(R u112 Z2483 112),(R Z6964 u105 105),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z377,Z3707,Z377,Z377⟩,⟨(R u32 Z1221 32),Z5009,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1995,Z5743,Z1995,Z1995⟩,⟨(R Z2786 u114 114),(R Z7130 u105 105),(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z580,Z4004,Z580,Z580⟩,⟨Z1466,Z5110,Z1466,Z1466⟩,⟨(R Z2184 u105 105),Z6216,(R Z2184 u105 105),(R Z2184 u105 105)⟩,⟨(R u57 Z3003 57),Z7297,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z705,Z4692,Z705,Z705⟩,⟨(R u32 Z1639 32),Z5217,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2348,Z6770,Z2348,Z2348⟩,⟨Z3319,(R Z7587 u89 89),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3555,(R (R Z7801 u105 105) u123 123),(R u65 Z227 65)⟩,⟨Z1040,Z4942,Z1040,Z1040⟩,⟨Z1880,Z5407,Z1880,Z1880⟩,⟨Z2646,(R Z7002 u105 105),Z2646,Z2646⟩⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z3794,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,⟨(R Z1328 u18 18),Z5031,(R Z1328 u18 18),(R Z1328 u18 18)⟩,⟨Z2019,Z5819,Z2019,Z2019⟩,⟨Z2822,Z7175,Z2822,Z2822⟩⟩,⟨⟨Z621,Z4148,Z621,Z621⟩,⟨(R u32 Z1520 32),Z5143,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2240 u123 123),Z6446,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3109,(R Z7363 u105 105),Z3109,Z3109⟩⟩,⟨⟨Z742,Z4761,Z742,Z742⟩,⟨(R u96 Z1658 96),Z5264,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2386 112),(R (R Z6832 u89 89) u105 105),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3351,(R Z7614 u105 105),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3373,(R Z7688 u89 89),(R u1 Z4 1)⟩,⟨Z763,Z4773,Z763,Z763⟩,⟨Z1723,Z5269,Z1723,Z1723⟩,⟨Z2401,(R Z6838 u89 89),Z2401,Z2401⟩⟩,⟨⟨Z247,Z3572,(R Z7813 u123 123),Z247⟩,⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z4947,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1899,Z5459,Z1899,Z1899⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7016 u105 105),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R Z481 u9 9),Z3811,(R Z481 u9 9),(R Z481 u9 9)⟩,⟨(R u82 Z1350 82),Z5036,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2024,Z5862,Z2024,Z2024⟩,⟨Z2830,Z7182,Z2830,Z2830⟩⟩,⟨⟨Z632,Z4192,Z632,Z632⟩,⟨(R u32 Z1531 32),Z5149,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2248 48),(R Z6510 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3134,(R Z7378 u105 105),Z3134,Z3134⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3418,(R Z7706 u89 89),(R u1 Z92 1)⟩,⟨(R u48 (R u32 Z796 32) 48),Z4861,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1770,Z5308,Z1770,Z1770⟩,⟨(R u112 Z2433 112),(R Z6879 u123 123),(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R Z296 u66 66),Z3635,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u21 Z1159 21),Z4974,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1950,Z5575,Z1950,Z1950⟩,⟨(R u113 Z2708 113),Z7053,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z511 u66 66),Z3854,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨Z1403,Z5062,Z1403,Z1403⟩,⟨(R u112 Z2061 112),Z6042,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2869,(R Z7238 u89 89),Z2869,Z2869⟩⟩,⟨⟨Z654,Z4508,Z654,Z654⟩,⟨(R u32 Z1574 32),Z5177,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2287 112),(R Z6694 u123 123),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u122 Z3189 122),(R Z7436 u89 89),(R u122 Z3189 122),(R u122 Z3189 122)⟩⟩⟩,⟨⟨⟨Z159,Z3454,(R (R Z7728 u89 89) u123 123),Z159⟩,⟨(R (R Z959 u17 17) u51 51),Z4911,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨Z1821,Z5358,Z1821,Z1821⟩,⟨(R u112 Z2472 112),Z6922,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R Z348 u67 67),Z3670,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R Z1197 u85 85),Z4996,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z1970,Z5691,Z1970,Z1970⟩,⟨Z2763,(R Z7100 u105 105),Z2763,Z2763⟩⟩,⟨⟨Z550,Z3880,Z550,Z550⟩,⟨(R u32 Z1432 32),Z5081,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2154,Z6166,Z2154,Z2154⟩,⟨(R (R u57 Z2916 57) u58 58),(R Z7265 u105 105),(R (R u57 Z2916 57) u58 58),(R (R u57 Z2916 57) u58 58)⟩⟩,⟨⟨Z678,Z4616,Z678,Z678⟩,⟨(R u96 Z1606 96),Z5198,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2331,Z6744,Z2331,Z2331⟩,⟨Z3264,(R Z7470 u105 105),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3519,(R Z7776 u105 105),(R u1 Z199 1)⟩,⟨(R u82 Z1016 82),Z4931,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1859,Z5390,Z1859,Z1859⟩,⟨(R u113 Z2516 113),(R (R Z6985 u89 89) u105 105),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z383,Z3733,Z383,Z383⟩,⟨(R u96 Z1238 96),Z5014,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2002,Z5764,Z2002,Z2002⟩,⟨Z2807,(R Z7143 u123 123),Z2807,Z2807⟩⟩,⟨⟨Z594,Z4032,Z594,Z594⟩,⟨(R u21 Z1483 21),Z5127,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2203,(R Z6306 u89 89),Z2203,Z2203⟩,⟨(R u57 Z3015 57),(R Z7330 u123 123),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z720,Z4741,Z720,Z720⟩,⟨(R u96 Z1645 96),Z5237,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2359 48),(R Z6782 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3324,Z7596,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3382,(R Z7692 u89 89),(R u65 Z30 65)⟩,⟨Z767,Z4788,Z767,Z767⟩,⟨(R (R Z1733 u33 33) u50 50),Z5273,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2405 48),Z6844,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z270,Z3594,(R Z7822 u105 105),Z270⟩,⟨(R u21 Z1105 21),Z4951,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1912,Z5537,Z1912,Z1912⟩,⟨Z2662,(R Z7021 u105 105),Z2662,Z2662⟩⟩,⟨⟨Z489,Z3820,Z489,Z489⟩,⟨Z1363,Z5043,Z1363,Z1363⟩,⟨Z2028,Z5887,Z2028,Z2028⟩,⟨Z2834,(R Z7191 u89 89),Z2834,Z2834⟩⟩,⟨⟨(R Z639 u9 9),Z4236,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1535 32),Z5153,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2255 48),Z6539,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3151,(R Z7393 u123 123),Z3151,Z3151⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3427,(R Z7711 u89 89),(R u1 Z102 1)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4866,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1787 u33 33),Z5333,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2437 112),(R Z6894 u105 105),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z308,Z3642,Z308,Z308⟩,⟨(R u21 Z1164 21),Z4978,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1955,Z5610,Z1955,Z1955⟩,⟨(R u113 Z2719 113),Z7059,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z519,Z3861,Z519,Z519⟩,⟨(R (R Z1410 u89 89) u123 123),Z5066,(R (R Z1410 u89 89) u123 123),(R (R Z1410 u89 89) u123 123)⟩,⟨(R u112 Z2070 112),(R Z6059 u89 89),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2879,(R Z7242 u89 89),Z2879,Z2879⟩⟩,⟨⟨Z660,Z4532,Z660,Z660⟩,⟨(R u32 Z1578 32),Z5183,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2304,Z6715,Z2304,Z2304⟩,⟨Z3211,(R (R Z7442 u89 89) u123 123),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z165,Z3465,(R Z7734 u105 105),Z165⟩,⟨Z969,Z4916,Z969,Z969⟩,⟨Z1832,Z5363,Z1832,Z1832⟩,⟨(R u112 Z2476 112),Z6933,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z353,Z3677,Z353,Z353⟩,⟨Z1201,Z5000,Z1201,Z1201⟩,⟨Z1974,Z5710,Z1974,Z1974⟩,⟨Z2775,(R Z7120 u89 89),Z2775,Z2775⟩⟩,⟨⟨(R Z559 u67 67),Z3884,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1446 96),Z5087,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2162 u58 58),(R Z6190 u89 89),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u122 Z2991 122),(R Z7272 u105 105),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z693,Z4640,Z693,Z693⟩,⟨(R u32 Z1629 32),Z5202,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2341,Z6754,Z2341,Z2341⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7578 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3525,(R Z7781 u105 105),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1021,Z4935,Z1021,Z1021⟩,⟨Z1866,Z5396,Z1866,Z1866⟩,⟨(R u113 Z2605 113),(R (R Z6990 u89 89) u123 123),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z401,Z3759,Z401,Z401⟩,⟨(R u96 Z1245 96),Z5018,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2010,Z5771,Z2010,Z2010⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7152 u105 105),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨Z606,Z4068,Z606,Z606⟩,⟨Z1502,Z5133,Z1502,Z1502⟩,⟨Z2209,Z6312,Z2209,Z2209⟩,⟨Z3077,(R (R Z7346 u89 89) u105 105),Z3077,Z3077⟩⟩,⟨⟨Z735,Z4745,Z735,Z735⟩,⟨(R u96 Z1649 96),Z5253,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2363 48),Z6787,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3328,(R Z7603 u123 123),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3392,(R Z7697 u89 89),(R u1 Z37 1)⟩,⟨Z771,Z4795,Z771,Z771⟩,⟨(R (R Z1737 u33 33) u50 50),Z5287,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2409 48),Z6859,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z281,Z3615,(R (R Z7832 u105 105) u123 123),Z281⟩,⟨Z1137,Z4966,Z1137,Z1137⟩,⟨Z1922,Z5545,Z1922,Z1922⟩,⟨Z2672,Z7037,Z2672,Z2672⟩⟩,⟨⟨Z497,Z3825,Z497,Z497⟩,⟨Z1374,Z5052,Z1374,Z1374⟩,⟨(R u48 Z2035 48),(R Z6002 u105 105),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2838,(R Z7195 u105 105),Z2838,Z2838⟩⟩,⟨⟨Z645,Z4384,Z645,Z645⟩,⟨(R u96 Z1556 96),Z5163,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2273 112),Z6606,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3156 u121 121),Z7414,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩⟩,⟨⟨⟨Z146,Z3436,(R (R (R Z7716 u89 89) u105 105) u123 123),Z146⟩,⟨(R (R u82 (R Z931 u81 81) 82) u114 114),Z4892,(R (R u82 (R Z931 u81 81) 82) u114 114),(R (R u82 (R Z931 u81 81) 82) u114 114)⟩,⟨Z1796,Z5342,Z1796,Z1796⟩,⟨(R u48 Z2461 48),Z6904,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z323,Z3651,Z323,Z323⟩,⟨Z1181,Z4985,Z1181,Z1181⟩,⟨Z1959,Z5658,Z1959,Z1959⟩,⟨Z2748,Z7063,Z2748,Z2748⟩⟩,⟨⟨(R Z534 u9 9),Z3868,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u32 Z1414 32),Z5070,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2076 112),(R Z6074 u105 105),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2891,(R Z7247 u89 89),Z2891,Z2891⟩⟩,⟨⟨Z666,Z4560,Z666,Z666⟩,⟨(R u32 Z1582 32),Z5188,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2313,Z6726,Z2313,Z2313⟩,⟨Z3235,(R Z7451 u123 123),Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z187,Z3501,(R Z7750 u105 105),Z187⟩,⟨(R Z984 u81 81),Z4923,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1846,Z5373,Z1846,Z1846⟩,⟨(R u112 Z2480 112),(R Z6960 u89 89),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z365,Z3701,Z365,Z365⟩,⟨(R u32 Z1215 32),Z5004,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1989,Z5720,Z1989,Z1989⟩,⟨(R Z2782 u114 114),(R Z7124 u89 89),(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨(R Z564 u67 67),Z3980,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1456 96),Z5104,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u122 Z2179 122),Z6202,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u122 (R (R Z2996 u114 114) u121 121) 122),(R Z7277 u105 105),(R u122 (R (R Z2996 u114 114) u121 121) 122),(R u122 (R (R Z2996 u114 114) u121 121) 122)⟩⟩,⟨⟨Z702,Z4668,Z702,Z702⟩,⟨(R u32 Z1635 32),Z5206,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨Z2345,Z6764,Z2345,Z2345⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7582 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z3533,(R Z7797 u105 105),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u82 Z1029 82),Z4939,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1870,Z5402,Z1870,Z1870⟩,⟨(R Z2626 u123 123),(R Z6994 u105 105),(R Z2626 u123 123),(R Z2626 u123 123)⟩⟩,⟨⟨(R u65 Z434 65),Z3763,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u57 Z1267 57),Z5024,(R u57 Z1267 57),(R u57 Z1267 57)⟩,⟨Z2016,Z5784,Z2016,Z2016⟩,⟨Z2819,Z7159,Z2819,Z2819⟩⟩,⟨⟨Z616,Z4100,Z616,Z616⟩,⟨(R Z1515 u89 89),Z5139,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R Z2237 u105 105),(R Z6344 u123 123),(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3105,(R (R Z7351 u89 89) u123 123),Z3105,Z3105⟩⟩,⟨⟨Z739,Z4757,Z739,Z739⟩,⟨(R u96 Z1653 96),Z5260,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2377 112),(R Z6829 u89 89),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3337,Z7611,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3397,(R Z7701 u89 89),(R u1 Z44 1)⟩,⟨Z775,Z4824,Z775,Z775⟩,⟨(R (R Z1761 u66 66) u114 114),Z5303,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2429 112),(R Z6865 u105 105),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z289,Z3619,(R Z7844 u123 123),Z289⟩,⟨Z1141,Z4970,Z1141,Z1141⟩,⟨Z1931,Z5549,Z1931,Z1931⟩,⟨(R Z2676 u114 114),Z7047,(R Z2676 u114 114),(R Z2676 u114 114)⟩⟩,⟨⟨(R Z506 u66 66),Z3830,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨Z1379,Z5058,Z1379,Z1379⟩,⟨(R u48 Z2047 48),Z6030,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2864,(R Z7216 u89 89),Z2864,Z2864⟩⟩,⟨⟨Z650,Z4416,Z650,Z650⟩,⟨(R u96 Z1560 96),Z5172,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2280 112),(R (R Z6648 u105 105) u123 123),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3180 u58 58),Z7418,(R Z3180 u58 58),(R Z3180 u58 58)⟩⟩⟩,⟨⟨⟨Z153,Z3445,(R (R Z7721 u89 89) u123 123),Z153⟩,⟨Z936,Z4907,Z936,Z936⟩,⟨(R Z1814 u67 67),Z5347,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u48 Z2467 48),(R Z6910 u105 105),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z335,Z3663,Z335,Z335⟩,⟨Z1193,Z4992,Z1193,Z1193⟩,⟨Z1966,Z5669,Z1966,Z1966⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7075 u105 105),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z542,Z3876,Z542,Z542⟩,⟨(R u32 Z1425 32),Z5076,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u57 Z2095 57),Z6134,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 (R u49 Z2908 49) 57),(R Z7255 u123 123),(R u57 (R u49 Z2908 49) 57),(R u57 (R u49 Z2908 49) 57)⟩⟩,⟨⟨Z670,Z4584,Z670,Z670⟩,⟨(R u96 Z1602 96),Z5194,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2318,Z6738,Z2318,Z2318⟩,⟨Z3253,(R Z7461 u105 105),Z3253,Z3253⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3510,(R Z7764 u123 123),(R (R Z191 u66 66) u67 67)⟩,⟨Z989,Z4927,Z989,Z989⟩,⟨Z1853,Z5377,Z1853,Z1853⟩,⟨(R u112 Z2485 112),(R Z6969 u123 123),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z378,Z3708,Z378,Z378⟩,⟨(R u96 Z1229 96),Z5010,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1996,Z5744,Z1996,Z1996⟩,⟨Z2787,Z7131,Z2787,Z2787⟩⟩,⟨⟨Z588,Z4012,Z588,Z588⟩,⟨Z1472,Z5111,Z1472,Z1472⟩,⟨Z2189,(R Z6228 u123 123),Z2189,Z2189⟩,⟨Z3005,(R Z7300 u105 105),Z3005,Z3005⟩⟩,⟨⟨Z706,Z4732,Z706,Z706⟩,⟨(R u32 Z1640 32),Z5224,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2349 48),(R Z6772 u105 105),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3320,Z7589,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3559,(R Z7802 u105 105),(R u65 Z231 65)⟩,⟨(R u21 Z1044 21),Z4943,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5413,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2647,(R Z7007 u123 123),Z2647,Z2647⟩⟩,⟨⟨Z459,Z3795,Z459,Z459⟩,⟨(R (R Z1332 u18 18) u58 58),Z5032,(R (R Z1332 u18 18) u58 58),(R (R Z1332 u18 18) u58 58)⟩,⟨Z2020,Z5833,Z2020,Z2020⟩,⟨Z2823,(R Z7177 u89 89),Z2823,Z2823⟩⟩,⟨⟨Z622,Z4152,Z622,Z622⟩,⟨(R u32 Z1521 32),Z5144,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R (R Z2241 u105 105) u123 123),(R Z6502 u89 89),(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,⟨Z3115,Z7364,Z3115,Z3115⟩⟩,⟨⟨Z747,Z4763,Z747,Z747⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5265,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2387 112),(R Z6833 u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3352,(R (R Z7616 u105 105) u123 123),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3375,(R Z7689 u89 89),(R u1 Z8 1)⟩,⟨Z764,Z4774,Z764,Z764⟩,⟨Z1725,Z5270,Z1725,Z1725⟩,⟨(R u48 Z2402 48),Z6839,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z261,Z3579,(R Z7818 u105 105),Z261⟩,⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z4948,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z1900,Z5511,Z1900,Z1900⟩,⟨Z2659,(R Z7017 u105 105),Z2659,Z2659⟩⟩,⟨⟨(R Z483 u9 9),Z3813,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u122 (R u82 Z1351 82) 122),Z5038,(R u122 (R u82 Z1351 82) 122),(R u122 (R u82 Z1351 82) 122)⟩,⟨Z2025,Z5871,Z2025,Z2025⟩,⟨Z2831,Z7183,Z2831,Z2831⟩⟩,⟨⟨Z633,Z4212,Z633,Z633⟩,⟨(R u32 Z1532 32),Z5150,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2249 48),(R (R Z6526 u89 89) u123 123),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3139,(R Z7379 u105 105),Z3139,Z3139⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3420,(R Z7707 u89 89),(R u1 Z99 1)⟩,⟨(R u48 (R u32 Z797 32) 48),Z4862,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1772,Z5327,Z1772,Z1772⟩,⟨(R u112 Z2434 112),Z6885,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R Z298 u66 66),Z3637,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u21 Z1160 21),Z4975,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1951,Z5582,Z1951,Z1951⟩,⟨(R u113 Z2712 113),Z7055,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z512,Z3858,Z512,Z512⟩,⟨(R Z1407 u89 89),Z5063,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u112 Z2064 112),Z6043,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2870,(R Z7239 u89 89),Z2870,Z2870⟩⟩,⟨⟨Z656,Z4516,Z656,Z656⟩,⟨(R u32 Z1575 32),Z5178,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2295,Z6698,Z2295,Z2295⟩,⟨(R u122 Z3190 122),(R (R Z7437 u89 89) u105 105),(R u122 Z3190 122),(R u122 Z3190 122)⟩⟩⟩,⟨⟨⟨Z160,Z3455,(R Z7729 u89 89),Z160⟩,⟨(R (R Z960 u17 17) u51 51),Z4913,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨Z1822,Z5359,Z1822,Z1822⟩,⟨(R u112 Z2473 112),Z6924,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R Z349 u67 67),Z3671,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R Z1198 u85 85),Z4997,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z1971,Z5694,Z1971,Z1971⟩,⟨Z2764,(R Z7105 u123 123),Z2764,Z2764⟩⟩,⟨⟨Z551,Z3881,Z551,Z551⟩,⟨(R u96 Z1440 96),Z5082,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2158,Z6174,Z2158,Z2158⟩,⟨(R u122 Z2984 122),Z7267,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z679,Z4624,Z679,Z679⟩,⟨(R u96 Z1607 96),Z5199,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2335,(R Z6746 u123 123),Z2335,Z2335⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7472 u105 105) u123 123),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3521,(R Z7777 u105 105),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u82 Z1017 82),Z4932,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1860,Z5391,Z1860,Z1860⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),(R Z6986 u89 89),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121)⟩⟩,⟨⟨Z385,Z3739,Z385,Z385⟩,⟨(R u96 Z1241 96),Z5015,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2004,Z5766,Z2004,Z2004⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z7145 u105 105),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨Z595,Z4044,Z595,Z595⟩,⟨(R u21 Z1484 21),Z5130,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2204,(R Z6307 u89 89),Z2204,Z2204⟩,⟨Z3018,(R Z7343 u89 89),Z3018,Z3018⟩⟩,⟨⟨Z721,Z4742,Z721,Z721⟩,⟨(R u96 Z1646 96),Z5242,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2360 48),Z6783,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3325,Z7597,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3384,(R Z7693 u89 89),(R u65 Z32 65)⟩,⟨Z768,Z4789,Z768,Z768⟩,⟨(R Z1734 u33 33),Z5274,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u48 Z2406 48),(R Z6849 u105 105),(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z272,Z3595,(R Z7823 u105 105),Z272⟩,⟨(R Z1121 u18 18),Z4952,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z1918,Z5542,Z1918,Z1918⟩,⟨Z2663,Z7022,Z2663,Z2663⟩⟩,⟨⟨Z491,Z3821,Z491,Z491⟩,⟨Z1368,Z5044,Z1368,Z1368⟩,⟨Z2029,Z5951,Z2029,Z2029⟩,⟨Z2835,Z7192,Z2835,Z2835⟩⟩,⟨⟨(R Z640 u9 9),Z4260,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1546 96),Z5155,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2260 48),Z6566,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3152 u121 121),(R Z7397 u123 123),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3432,(R (R Z7712 u89 89) u105 105),(R u1 Z103 1)⟩,⟨(R u112 (R u96 Z823 96) 112),Z4881,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1788 u33 33) u51 51),Z5337,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u48 Z2456 48),(R Z6899 u123 123),(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨Z309,Z3644,Z309,Z309⟩,⟨Z1167,Z4979,Z1167,Z1167⟩,⟨Z1956,Z5611,Z1956,Z1956⟩,⟨(R u113 Z2724 113),Z7060,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z522,Z3863,Z522,Z522⟩,⟨(R Z1411 u123 123),Z5067,(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R u112 Z2071 112),(R Z6060 u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2887,(R Z7243 u89 89),Z2887,Z2887⟩⟩,⟨⟨Z663,Z4536,Z663,Z663⟩,⟨(R u32 Z1579 32),Z5184,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2305,(R Z6720 u89 89),Z2305,Z2305⟩,⟨Z3222,(R Z7443 u89 89),Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z184,Z3467,Z7737,Z184⟩,⟨Z971,Z4917,Z971,Z971⟩,⟨Z1834,Z5366,Z1834,Z1834⟩,⟨(R u112 Z2477 112),(R Z6935 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z354,Z3680,Z354,Z354⟩,⟨(R u32 Z1206 32),Z5001,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1975,Z5711,Z1975,Z1975⟩,⟨Z2776,(R (R Z7121 u89 89) u105 105),Z2776,Z2776⟩⟩,⟨⟨(R Z560 u67 67),Z3885,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1450 96),Z5091,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u122 Z2176 122),(R Z6192 u89 89),(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R u122 (R (R Z2993 u114 114) u121 121) 122),(R Z7273 u105 105),(R u122 (R (R Z2993 u114 114) u121 121) 122),(R u122 (R (R Z2993 u114 114) u121 121) 122)⟩⟩,⟨⟨Z694,Z4648,Z694,Z694⟩,⟨(R u32 Z1630 32),Z5203,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R Z2342 u105 105),(R Z6757 u105 105),(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7579 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3528,Z7783,(R u1 Z207 1)⟩,⟨Z1024,Z4936,Z1024,Z1024⟩,⟨Z1867,Z5397,Z1867,Z1867⟩,⟨(R u113 Z2613 113),(R Z6991 u89 89),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z403,Z3760,Z403,Z403⟩,⟨(R u96 Z1247 96),Z5019,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2013,Z5772,Z2013,Z2013⟩,⟨Z2816,(R Z7153 u105 105),Z2816,Z2816⟩⟩,⟨⟨Z612,Z4080,Z612,Z612⟩,⟨Z1508,Z5134,Z1508,Z1508⟩,⟨Z2224,(R Z6322 u105 105),Z2224,Z2224⟩,⟨(R Z3078 u58 58),(R Z7347 u89 89),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z736,Z4749,Z736,Z736⟩,⟨(R u96 Z1650 96),Z5256,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2364 48),(R Z6807 u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3331,(R Z7605 u105 105),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3393,(R (R Z7698 u89 89) u105 105),(R u1 Z39 1)⟩,⟨Z772,Z4797,Z772,Z772⟩,⟨Z1749,Z5293,Z1749,Z1749⟩,⟨(R u48 Z2410 48),Z6862,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z282,Z3616,Z7833,Z282⟩,⟨(R u82 Z1138 82),Z4967,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z1923,Z5546,Z1923,Z1923⟩,⟨Z2673,(R Z7042 u89 89),Z2673,Z2673⟩⟩,⟨⟨Z498,Z3826,Z498,Z498⟩,⟨Z1375,Z5055,Z1375,Z1375⟩,⟨(R u48 Z2038 48),Z6014,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2839,Z7196,Z2839,Z2839⟩⟩,⟨⟨Z646,Z4392,Z646,Z646⟩,⟨(R u96 Z1557 96),Z5165,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2274 112),(R Z6630 u105 105),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3157 u121 121),Z7415,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩⟩,⟨⟨⟨Z148,Z3437,(R (R Z7717 u89 89) u105 105),Z148⟩,⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),Z4899,(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u114 114)⟩,⟨Z1797,Z5344,Z1797,Z1797⟩,⟨(R u48 Z2462 48),(R Z6906 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z326,Z3658,Z326,Z326⟩,⟨Z1184,Z4986,Z1184,Z1184⟩,⟨Z1960,Z5665,Z1960,Z1960⟩,⟨Z2749,Z7064,Z2749,Z2749⟩⟩,⟨⟨(R Z536 u9 9),Z3873,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u32 Z1418 32),Z5071,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2084,(R Z6076 u105 105),Z2084,Z2084⟩,⟨Z2892,Z7249,Z2892,Z2892⟩⟩,⟨⟨Z667,Z4564,Z667,Z667⟩,⟨(R u96 Z1599 96),Z5189,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2314,(R Z6729 u123 123),Z2314,Z2314⟩,⟨Z3236,Z7452,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3503,(R (R Z7752 u105 105) u123 123),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z985 u67 67) u81 81),Z4924,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1847,Z5374,Z1847,Z1847⟩,⟨(R u112 Z2481 112),Z6961,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z366,Z3703,Z366,Z366⟩,⟨(R u32 Z1218 32),Z5006,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1990,Z5727,Z1990,Z1990⟩,⟨(R Z2783 u114 114),(R (R Z7126 u89 89) u123 123),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z565,Z3984,Z565,Z565⟩,⟨(R u96 Z1457 96),Z5107,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2180,Z6204,Z2180,Z2180⟩,⟨(R u122 (R (R Z2997 u114 114) u121 121) 122),(R Z7288 u123 123),(R u122 (R (R Z2997 u114 114) u121 121) 122),(R u122 (R (R Z2997 u114 114) u121 121) 122)⟩⟩,⟨⟨Z703,Z4676,Z703,Z703⟩,⟨(R u32 Z1636 32),Z5211,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R Z2346 u105 105),(R Z6768 u89 89),(R Z2346 u105 105),(R Z2346 u105 105)⟩,⟨Z3317,(R Z7584 u89 89),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3536,(R Z7798 u105 105),(R u65 Z221 65)⟩,⟨(R u82 Z1030 82),Z4940,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1871,Z5404,Z1871,Z1871⟩,⟨Z2628,(R Z6999 u123 123),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z437 65),Z3764,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5029,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2017,Z5787,Z2017,Z2017⟩,⟨Z2820,(R Z7168 u123 123),Z2820,Z2820⟩⟩,⟨⟨Z617,Z4116,Z617,Z617⟩,⟨(R (R Z1517 u85 85) u89 89),Z5140,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R (R Z2238 u105 105) u123 123),Z6346,(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩,⟨(R u57 Z3106 57),(R Z7352 u89 89),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z740,Z4758,Z740,Z740⟩,⟨(R u96 Z1654 96),Z5261,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2378 112),(R Z6830 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3339,(R Z7612 u105 105),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3399,(R (R Z7703 u89 89) u123 123),(R u1 Z89 1)⟩,⟨Z777,Z4847,Z777,Z777⟩,⟨(R (R Z1762 u66 66) u114 114),Z5304,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u112 Z2430 112),(R (R Z6867 u105 105) u123 123),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z293,Z3620,(R Z7851 u123 123),Z293⟩,⟨(R Z1145 u85 85),Z4971,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1934,Z5564,Z1934,Z1934⟩,⟨(R Z2677 u114 114),Z7048,(R Z2677 u114 114),(R Z2677 u114 114)⟩⟩,⟨⟨(R Z507 u66 66),Z3831,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1380,Z5059,Z1380,Z1380⟩,⟨(R u48 Z2048 48),Z6034,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2865,Z7217,Z2865,Z2865⟩⟩,⟨⟨Z651,Z4476,Z651,Z651⟩,⟨(R u96 Z1561 96),Z5173,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2281 112),(R Z6650 u105 105),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3181 u58 58),Z7422,(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩⟩,⟨⟨⟨Z154,Z3446,(R Z7722 u89 89),Z154⟩,⟨Z941,Z4908,Z941,Z941⟩,⟨(R Z1815 u67 67),Z5353,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u48 Z2468 48),Z6912,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z340,Z3665,Z340,Z340⟩,⟨Z1194,Z4993,Z1194,Z1194⟩,⟨Z1967,Z5681,Z1967,Z1967⟩,⟨(R (R Z2756 u50 50) u53 53),Z7076,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z544,Z3877,Z544,Z544⟩,⟨(R u32 Z1426 32),Z5077,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6142 u105 105),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u57 (R u49 Z2910 49) 57),Z7256,(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨Z671,Z4592,Z671,Z671⟩,⟨(R u96 Z1603 96),Z5195,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2319,Z6739,Z2319,Z2319⟩,⟨(R Z3260 u123 123),(R Z7466 u123 123),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3512,(R Z7769 u105 105),(R Z192 u67 67)⟩,⟨Z999,Z4928,Z999,Z999⟩,⟨Z1854,Z5378,Z1854,Z1854⟩,⟨(R u112 Z2487 112),(R Z6982 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z379,Z3710,Z379,Z379⟩,⟨(R u96 Z1232 96),Z5011,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1997,Z5745,Z1997,Z1997⟩,⟨Z2795,Z7133,Z2795,Z2795⟩⟩,⟨⟨Z590,Z4020,Z590,Z590⟩,⟨(R u21 Z1474 21),Z5113,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2193,Z6230,Z2193,Z2193⟩,⟨Z3006,(R Z7321 u89 89),Z3006,Z3006⟩⟩,⟨⟨Z714,Z4733,Z714,Z714⟩,⟨(R u32 Z1642 32),Z5225,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2350 48),Z6773,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3321,(R Z7590 u105 105),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3560,Z7804,(R u65 Z233 65)⟩,⟨(R u21 Z1045 21),Z4944,(R u21 Z1045 21),(R u21 Z1045 21)⟩,⟨(R (R Z1894 u33 33) u53 53),Z5414,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7009 u105 105),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z471,Z3799,Z471,Z471⟩,⟨(R (R Z1333 u18 18) u58 58),Z5033,(R (R Z1333 u18 18) u58 58),(R (R Z1333 u18 18) u58 58)⟩,⟨Z2021,Z5839,Z2021,Z2021⟩,⟨Z2827,Z7178,Z2827,Z2827⟩⟩,⟨⟨Z626,Z4168,Z626,Z626⟩,⟨(R u32 Z1522 32),Z5145,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2242,(R Z6504 u89 89),Z2242,Z2242⟩,⟨(R u57 Z3118 57),(R Z7370 u105 105),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z749,Z4764,Z749,Z749⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5266,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2388 112),(R Z6834 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3357,(R Z7617 u105 105),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3378,(R (R Z7690 u89 89) u105 105),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z765,Z4779,Z765,Z765⟩,⟨Z1727,Z5271,Z1727,Z1727⟩,⟨(R u48 Z2403 48),(R Z6841 u105 105),(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z262,Z3589,(R Z7819 u105 105),Z262⟩,⟨Z1095,Z4949,Z1095,Z1095⟩,⟨Z1906,Z5526,Z1906,Z1906⟩,⟨Z2660,(R Z7018 u105 105),Z2660,Z2660⟩⟩,⟨⟨(R Z484 u9 9),Z3816,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u122 (R u82 Z1353 82) 122),Z5040,(R u122 (R u82 Z1353 82) 122),(R u122 (R u82 Z1353 82) 122)⟩,⟨Z2026,Z5879,Z2026,Z2026⟩,⟨Z2832,(R Z7186 u123 123),Z2832,Z2832⟩⟩,⟨⟨Z634,Z4224,Z634,Z634⟩,⟨(R u32 Z1533 32),Z5151,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2253 48),(R (R Z6528 u89 89) u123 123),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3141,(R (R Z7381 u105 105) u123 123),Z3141,Z3141⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3424,(R Z7708 u89 89),(R u1 Z100 1)⟩,⟨(R u112 (R u96 Z813 96) 112),Z4863,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1774,Z5328,Z1774,Z1774⟩,⟨(R u112 Z2435 112),(R Z6890 u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R Z299 u66 66),Z3639,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u21 Z1161 21),Z4976,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1953,Z5588,Z1953,Z1953⟩,⟨(R u113 Z2713 113),(R Z7057 u89 89),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z517,Z3859,Z517,Z517⟩,⟨(R (R Z1408 u89 89) u123 123),Z5064,(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,⟨(R u112 Z2065 112),Z6044,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2872,(R Z7240 u89 89),Z2872,Z2872⟩⟩,⟨⟨Z657,Z4520,Z657,Z657⟩,⟨(R u32 Z1576 32),Z5179,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2300,(R Z6710 u123 123),Z2300,Z2300⟩,⟨(R u122 Z3191 122),(R Z7438 u89 89),(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩⟩,⟨⟨⟨Z161,Z3456,(R (R Z7732 u89 89) u123 123),Z161⟩,⟨(R (R Z962 u17 17) u51 51),Z4914,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨Z1828,Z5361,Z1828,Z1828⟩,⟨(R u112 Z2474 112),(R Z6925 u105 105),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨(R Z351 u67 67),Z3672,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1199,Z4998,Z1199,Z1199⟩,⟨Z1972,Z5697,Z1972,Z1972⟩,⟨Z2768,(R Z7118 u89 89),Z2768,Z2768⟩⟩,⟨⟨Z554,Z3882,Z554,Z554⟩,⟨(R u96 Z1444 96),Z5083,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2159 u58 58),Z6175,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u122 Z2985 122),(R Z7270 u123 123),(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z680,Z4628,Z680,Z680⟩,⟨(R u96 Z1608 96),Z5200,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2336,Z6748,Z2336,Z2336⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7473 u105 105),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3522,(R Z7778 u105 105),(R u1 Z201 1)⟩,⟨(R u82 Z1018 82),Z4933,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1864,Z5393,Z1864,Z1864⟩,⟨(R u113 Z2602 113),(R Z6987 u89 89),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z386,Z3756,Z386,Z386⟩,⟨(R u96 Z1242 96),Z5016,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2007,Z5768,Z2007,Z2007⟩,⟨(R (R Z2809 u51 51) u53 53),Z7146,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z599,Z4056,Z599,Z599⟩,⟨(R u21 Z1486 21),Z5131,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2205,Z6310,Z2205,Z2205⟩,⟨Z3052,(R Z7344 u89 89),Z3052,Z3052⟩⟩,⟨⟨Z723,Z4743,Z723,Z723⟩,⟨(R u96 Z1647 96),Z5248,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2361 48),Z6784,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3326,(R Z7598 u105 105),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z3385,(R (R Z7695 u89 89) u123 123),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨Z769,Z4791,Z769,Z769⟩,⟨(R (R Z1735 u33 33) u50 50),Z5275,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2407 48),(R Z6854 u123 123),(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z276,Z3613,(R (R Z7825 u105 105) u123 123),Z276⟩,⟨(R u82 Z1133 82),Z4956,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1919,Z5543,Z1919,Z1919⟩,⟨Z2664,(R Z7032 u123 123),Z2664,Z2664⟩⟩,⟨⟨Z492,Z3823,Z492,Z492⟩,⟨Z1370,Z5045,Z1370,Z1370⟩,⟨Z2030,(R Z5985 u89 89),Z2030,Z2030⟩,⟨Z2836,Z7193,Z2836,Z2836⟩⟩,⟨⟨(R Z643 u9 9),Z4276,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1547 96),Z5158,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2261 48),Z6598,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3153 u121 121),(R Z7412 u89 89),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3433,(R (R Z7713 u89 89) u105 105),(R u1 Z104 1)⟩,⟨(R u82 Z920 82),Z4885,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R (R Z1789 u33 33) u51 51),Z5338,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u48 Z2458 48),Z6901,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z310,Z3645,Z310,Z310⟩,⟨Z1173,Z4981,Z1173,Z1173⟩,⟨Z1957,Z5612,Z1957,Z1957⟩,⟨(R Z2731 u85 85),(R Z7061 u105 105),(R Z2731 u85 85),(R Z2731 u85 85)⟩⟩,⟨⟨Z531,Z3864,Z531,Z531⟩,⟨(R (R Z1412 u89 89) u123 123),Z5068,(R (R Z1412 u89 89) u123 123),(R (R Z1412 u89 89) u123 123)⟩,⟨(R u112 Z2073 112),Z6062,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2888,(R Z7244 u89 89),Z2888,Z2888⟩⟩,⟨⟨Z664,Z4548,Z664,Z664⟩,⟨(R u32 Z1580 32),Z5185,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2306,Z6721,Z2306,Z2306⟩,⟨Z3228,Z7444,Z3228,Z3228⟩⟩⟩,⟨⟨⟨Z185,Z3498,(R Z7748 u105 105),Z185⟩,⟨Z980,Z4921,Z980,Z980⟩,⟨Z1843,Z5367,Z1843,Z1843⟩,⟨(R u112 Z2478 112),Z6936,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z359,Z3684,Z359,Z359⟩,⟨(R u32 Z1209 32),Z5002,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1976,Z5712,Z1976,Z1976⟩,⟨Z2780,(R Z7122 u89 89),Z2780,Z2780⟩⟩,⟨⟨(R Z562 u67 67),Z3886,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1451 96),Z5097,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2177,Z6194,Z2177,Z2177⟩,⟨(R u122 (R (R Z2994 u114 114) u121 121) 122),(R Z7274 u105 105),(R u122 (R (R Z2994 u114 114) u121 121) 122),(R u122 (R (R Z2994 u114 114) u121 121) 122)⟩⟩,⟨⟨Z695,Z4652,Z695,Z695⟩,⟨(R u32 Z1632 32),Z5204,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R Z2343 u105 105),Z6759,(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7580 u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3530,(R Z7789 u123 123),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u82 Z1027 82),Z4937,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1868,Z5399,Z1868,Z1868⟩,⟨(R u113 Z2614 113),Z6992,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z404,Z3761,Z404,Z404⟩,⟨Z1255,Z5020,Z1255,Z1255⟩,⟨Z2014,Z5775,Z2014,Z2014⟩,⟨Z2817,(R Z7154 u105 105),Z2817,Z2817⟩⟩,⟨⟨Z613,Z4084,Z613,Z613⟩,⟨(R (R Z1513 u85 85) u89 89),Z5136,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2233,(R Z6323 u105 105),Z2233,Z2233⟩,⟨(R u122 Z3092 122),(R Z7348 u89 89),(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z737,Z4751,Z737,Z737⟩,⟨(R u96 Z1651 96),Z5258,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2375 112),Z6809,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3333,Z7608,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3394,(R Z7699 u89 89),(R u1 Z40 1)⟩,⟨Z773,Z4816,Z773,Z773⟩,⟨(R Z1759 u114 114),Z5298,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2411 48),(R Z6863 u105 105),(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z283,Z3617,(R Z7838 u123 123),Z283⟩,⟨(R u82 Z1139 82),Z4968,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z1924,Z5547,Z1924,Z1924⟩,⟨Z2674,Z7045,Z2674,Z2674⟩⟩,⟨⟨Z501,Z3827,Z501,Z501⟩,⟨Z1376,Z5056,Z1376,Z1376⟩,⟨(R u48 Z2039 48),(R Z6022 u123 123),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2840,Z7197,Z2840,Z2840⟩⟩,⟨⟨Z647,Z4400,Z647,Z647⟩,⟨(R u96 Z1558 96),Z5167,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2275 112),(R Z6638 u105 105),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3158,(R Z7416 u105 105),Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z150,Z3439,(R Z7718 u89 89),Z150⟩,⟨(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),Z4904,(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z933 u66 66) u81 81) 82) u114 114)⟩,⟨Z1808,Z5345,Z1808,Z1808⟩,⟨(R u48 Z2463 48),Z6907,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z330,Z3660,Z330,Z330⟩,⟨Z1191,Z4988,Z1191,Z1191⟩,⟨Z1962,Z5666,Z1962,Z1962⟩,⟨Z2750,(R Z7071 u89 89),Z2750,Z2750⟩⟩,⟨⟨(R Z538 u9 9),Z3874,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u32 Z1419 32),Z5072,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u57 Z2086 57),(R Z6096 u123 123),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 (R u49 Z2904 49) 57),(R Z7250 u105 105),(R u57 (R u49 Z2904 49) 57),(R u57 (R u49 Z2904 49) 57)⟩⟩,⟨⟨Z668,Z4568,Z668,Z668⟩,⟨(R u96 Z1600 96),Z5192,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2315,Z6732,Z2315,Z2315⟩,⟨Z3251,(R Z7454 u105 105),Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3505,(R Z7757 u123 123),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R Z986 u67 67) u81 81),Z4925,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1848,Z5375,Z1848,Z1848⟩,⟨(R u112 Z2482 112),Z6963,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z374,Z3706,Z374,Z374⟩,⟨(R u32 Z1219 32),Z5007,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1993,Z5733,Z1993,Z1993⟩,⟨(R Z2785 u114 114),(R Z7127 u89 89),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z567,Z3988,Z567,Z567⟩,⟨(R u96 Z1458 96),Z5108,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u122 Z2182 122),(R Z6206 u105 105),(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u57 Z3000 57),(R Z7296 u89 89),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z704,Z4688,Z704,Z704⟩,⟨(R u32 Z1638 32),Z5212,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R Z2347 u105 105),Z6769,(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨Z3318,(R (R Z7586 u89 89) u123 123),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3542,(R Z7799 u105 105),(R u65 Z225 65)⟩,⟨(R u82 Z1031 82),Z4941,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1873,Z5406,Z1873,Z1873⟩,⟨Z2645,Z7000,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z443 65),Z3793,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1307,Z5030,Z1307,Z1307⟩,⟨Z2018,Z5800,Z2018,Z2018⟩,⟨Z2821,(R Z7172 u123 123),Z2821,Z2821⟩⟩,⟨⟨Z618,Z4124,Z618,Z618⟩,⟨Z1519,Z5141,Z1519,Z1519⟩,⟨(R (R Z2239 u105 105) u123 123),(R Z6422 u105 105),(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,⟨Z3108,Z7353,Z3108,Z3108⟩⟩,⟨⟨Z741,Z4760,Z741,Z741⟩,⟨(R u96 Z1655 96),Z5263,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2385 112),(R Z6831 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3341,(R Z7613 u105 105),Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3412,(R Z7704 u89 89),(R u1 Z90 1)⟩,⟨(R u48 (R u32 Z787 32) 48),Z4854,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1763 u66 66) u114 114),Z5305,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u112 Z2431 112),(R Z6868 u105 105),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R Z294 u66 66),Z3632,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1148,Z4972,Z1148,Z1148⟩,⟨Z1943,Z5568,Z1943,Z1943⟩,⟨(R Z2678 u114 114),Z7049,(R Z2678 u114 114),(R Z2678 u114 114)⟩⟩,⟨⟨(R Z509 u66 66),Z3832,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1385,Z5060,Z1385,Z1385⟩,⟨(R u48 Z2050 48),Z6035,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2866,(R Z7220 u105 105),Z2866,Z2866⟩⟩,⟨⟨Z652,Z4484,Z652,Z652⟩,⟨Z1572,Z5174,Z1572,Z1572⟩,⟨(R u112 Z2285 112),Z6670,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3182,(R Z7434 u89 89),Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z155,Z3451,(R Z7723 u89 89),Z155⟩,⟨(R Z957 u17 17),Z4909,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R Z1817 u67 67),Z5356,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u48 Z2469 48),(R Z6915 u123 123),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z346,Z3666,Z346,Z346⟩,⟨(R Z1195 u85 85),Z4994,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1968,Z5685,Z1968,Z1968⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z7096 u89 89),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z545,Z3878,Z545,Z545⟩,⟨(R u32 Z1430 32),Z5078,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2136,Z6146,Z2136,Z2136⟩,⟨(R u57 (R u49 Z2911 49) 57),(R Z7258 u105 105),(R u57 (R u49 Z2911 49) 57),(R u57 (R u49 Z2911 49) 57)⟩⟩,⟨⟨Z676,Z4600,Z676,Z676⟩,⟨(R u96 Z1604 96),Z5196,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2329,(R Z6741 u105 105),Z2329,Z2329⟩,⟨Z3261,(R Z7468 u105 105),Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z194,Z3515,Z7770,Z194⟩,⟨Z1014,Z4929,Z1014,Z1014⟩,⟨Z1856,Z5379,Z1856,Z1856⟩,⟨(R u113 Z2511 113),(R Z6983 u89 89),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z380,Z3713,Z380,Z380⟩,⟨(R u96 Z1235 96),Z5012,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1999,Z5746,Z1999,Z1999⟩,⟨Z2796,(R Z7138 u105 105),Z2796,Z2796⟩⟩,⟨⟨Z591,Z4024,Z591,Z591⟩,⟨(R u21 Z1477 21),Z5116,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2198,(R Z6266 u105 105),Z2198,Z2198⟩,⟨Z3009,Z7323,Z3009,Z3009⟩⟩,⟨⟨Z715,Z4734,Z715,Z715⟩,⟨(R u96 Z1643 96),Z5230,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2351 48),(R Z6777 u123 123),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3322,Z7593,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3564,(R Z7806 u123 123),(R u65 Z238 65)⟩,⟨(R u21 (R Z1063 u17 17) 21),Z4945,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R (R Z1896 u33 33) u53 53),Z5416,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R (R Z2650 u50 50) u51 51),Z7010,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z472,Z3800,Z472,Z472⟩,⟨(R u82 Z1347 82),Z5034,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2022,Z5848,Z2022,Z2022⟩,⟨Z2828,Z7179,Z2828,Z2828⟩⟩,⟨⟨Z627,Z4172,Z627,Z627⟩,⟨(R u32 Z1523 32),Z5146,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2243 48),(R (R Z6506 u89 89) u105 105),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3121,Z7372,Z3121,Z3121⟩⟩,⟨⟨Z761,Z4766,Z761,Z761⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5267,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2389 112),(R Z6835 u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3359,(R Z7628 u123 123),Z3359,Z3359⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35257 ok35257)
