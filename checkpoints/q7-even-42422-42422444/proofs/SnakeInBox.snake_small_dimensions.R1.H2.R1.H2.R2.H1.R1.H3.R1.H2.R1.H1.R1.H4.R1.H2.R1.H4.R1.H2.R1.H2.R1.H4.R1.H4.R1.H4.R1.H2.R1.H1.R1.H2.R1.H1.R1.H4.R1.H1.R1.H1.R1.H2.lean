import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s40872 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 7231763265011608305676) (lf 57349)) (node (lf 11342766245) (lf 6346436649659320827928) (lf 9076861025044543668262) (lf 11342766245)) (node (lf 47834058006599) (lf 9371765739143089799212) (lf 47834058006599) (lf 47834058006599)) (node (lf 1056861) (lf 141296774529038) (lf 1056861) (lf 1056861))) (node (node (lf 13758734477) (lf 3457325) (lf 6567779558648170446862) (lf 13758734477)) (node (lf 168228903354419) (lf 9150512885654113337368) (lf 891820485741428804) (lf 168228903354419)) (node (lf 121509793849541) (lf 8855419035764380090414) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507057873101) (lf 945847192018108454) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10256777031044749778950) (lf 3490145) (lf 108861718052886) (lf 10256777031044749778950)) (node (lf 9076653869361651826838) (lf 9371846795140289593372) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12544308438262711230546) (lf 9372062984415078187066) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 139104664461525) (lf 1157554859894734918) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 52228882915351) (lf 7526983229984559317008) (lf 11006754852) (lf 52228882915351)) (node (lf 4228341791) (lf 8043681222930297585694) (lf 4228341791) (lf 4228341791)) (node (lf 67626206978131) (lf 725162012505718792) (lf 67626206978131) (lf 67626206978131)) (node (lf 138005018534075) (lf 6124994647185017716744) (lf 138005018534075) (lf 138005018534075)))) (node (node (node (lf 4764917767) (lf 3375377) (lf 9224110704167666089996) (lf 4764917767)) (node (lf 11068532865974057410572) (lf 7379472332187444281368) (lf 13154238532) (lf 11068532865974057410572)) (node (lf 12101460473106039095364) (lf 8855419034664868462636) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1925349) (lf 1098966829831716886) (lf 1925349) (lf 1925349))) (node (node (lf 11745239183) (lf 3375425) (lf 97866064740366) (lf 11745239183)) (node (lf 11363716799950966136882) (lf 6715326497336932417564) (lf 945864780781600838) (lf 11363716799950966136882)) (node (lf 52232104534031) (lf 9371864822732938641460) (lf 52232104534031) (lf 52232104534031)) (node (lf 8855504637150434525356) (lf 17248583748) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10330573028833030774806) (lf 3178869) (lf 8707754997987748134934) (lf 10330573028833030774806)) (node (lf 12416622745) (lf 9372080982320913285148) (lf 12416622745) (lf 12416622745)) (node (lf 16443482325) (lf 9298122895628379537484) (lf 16443482325) (lf 16443482325)) (node (lf 69826975031351) (lf 1157560357721391178) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 855771900802187414) (lf 8855220860888101011472) (lf 9224263839749136498724) (lf 855771900802187414)) (node (lf 17114325167) (lf 9150566932148176764958) (lf 17114325167) (lf 17114325167)) (node (lf 121510733439131) (lf 88519813742600) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658419772) (lf 7748371176069194350600) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 79791760605869320014209028) (lf 3162395) (lf 134149814779916) (lf 79791760605869320014209028)) (node (lf 11142328850567662002214) (lf 6715425574329711493144) (lf 137452510462026) (lf 11142328850567662002214)) (node (lf 14027399305) (lf 9150404811357684154414) (lf 14027399305) (lf 14027399305)) (node (lf 909351) (lf 1157536165243994138) (lf 909351) (lf 909351))) (node (node (lf 82209907429036952849072140) (lf 3490121) (lf 7453367389375915655182) (lf 82209907429036952849072140)) (node (lf 31339772698647) (lf 6862963500321660567580) (lf 9224471026222716846154) (lf 31339772698647)) (node (lf 7583965261) (lf 9371846809433940754486) (lf 7583965261) (lf 7583965261)) (node (lf 13577380161132323012656) (lf 2105454) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 1270064576834273307) (lf 3277179) (lf 7231871359099246788634) (lf 1270064576834273307)) (node (lf 138001528610995) (lf 8043555122140730982430) (lf 138001528610995) (lf 138001528610995)) (node (lf 135804250415303) (lf 9372062995410194464846) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528440393785) (lf 141303619682414) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1315079681447624741) (lf 9371927853336512643088) (lf 111061815083046) (lf 1315079681447624741)) (node (lf 1564833) (lf 7600869298665473605672) (lf 1564833) (lf 1564833)) (node (lf 6241820749) (lf 9395511308) (lf 6241820749) (lf 6241820749)) (node (lf 69826975227999) (lf 108860778528776) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 111061010333836) (lf 3178789) (lf 1098955282677874700) (lf 111061010333836)) (node (lf 3288670225) (lf 7896044216647034552344) (lf 7305793456577180106802) (lf 3288670225)) (node (lf 15772377291) (lf 8855355985369596788782) (lf 15772377291) (lf 15772377291)) (node (lf 136355549610152) (lf 1157536165915082788) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 12080873624) (lf 3227987) (lf 1098956382189502478) (lf 12080873624)) (node (lf 101717107859607) (lf 7896026204447548293148) (lf 101717107859607) (lf 101717107859607)) (node (lf 1522266157846528083) (lf 9298059835337991585850) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 9224480056519836713138) (lf 1157560356110778418) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 51131384569883) (lf 5829855753602429288464) (lf 9076680874462378754074) (lf 51131384569883)) (node (lf 4094009373) (lf 8043600158137004769310) (lf 4094009373) (lf 4094009373)) (node (lf 5973385241) (lf 9372081016405773746266) (lf 5973385241) (lf 5973385241)) (node (lf 69827243499579) (lf 6567671468958578475016) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 3691372583) (lf 6198817661073102192664) (lf 8707755006783841157158) (lf 3691372583)) (node (lf 46734412128261) (lf 8043681228427855724584) (lf 46734412128261) (lf 46734412128261)) (node (lf 6376087639) (lf 1157560353560641548) (lf 6376087639) (lf 6376087639)) (node (lf 2105593) (lf 9002893888271801679880) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 4630585349) (lf 3178761) (lf 6125012663782550487052) (lf 4630585349)) (node (lf 12416524455) (lf 6862945483724127797272) (lf 108863597101106) (lf 12416524455)) (node (lf 47834057990151) (lf 9371783753541599313964) (lf 47834057990151) (lf 47834057990151)) (node (lf 1056849) (lf 1157515274254319638) (lf 1056849) (lf 1056849))) (node (node (lf 112711552966797) (lf 3195187) (lf 738668411596603406) (lf 112711552966797)) (node (lf 133602945179827) (lf 8043744270026546003992) (lf 9076707919149887209540) (lf 133602945179827)) (node (lf 114912724033677) (lf 9150666020136072118318) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307900154029) (lf 141298385141798) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 100615985504407) (lf 3178861) (lf 10067230742) (lf 100615985504407)) (node (lf 3825655833) (lf 9298077833243826683932) (lf 3825655833) (lf 3825655833)) (node (lf 14564368595) (lf 9371873840927309676616) (lf 14564368595) (lf 14564368595)) (node (lf 9298276040563618513076) (lf 1157559257941311558) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 34636696838159) (lf 9150296708473952649232) (lf 7453286336677250744356) (lf 34636696838159)) (node (lf 8523341879) (lf 8043699237328807100446) (lf 8523341879) (lf 8523341879)) (node (lf 67626341195859) (lf 747686057956655112) (lf 67626341195859) (lf 67626341195859)) (node (lf 9372081034555501002938) (lf 675614718278418440) (lf 9372081034555501002938) (lf 9372081034555501002938)))) (node (node (node (lf 22541129293831) (lf 3490065) (lf 7305658327697637818380) (lf 22541129293831)) (node (lf 130304007577741) (lf 6641611576436974796824) (lf 111063962566726) (lf 130304007577741)) (node (lf 119310502125765) (lf 9372026947921477763116) (lf 119310502125765) (lf 119310502125765)) (node (lf 1941733) (lf 1157562553255018518) (lf 1941733) (lf 1941733))) (node (node (lf 11745353871) (lf 3506497) (lf 115458251046926) (lf 11745353871)) (node (lf 134702859460787) (lf 7600770212876601507868) (lf 1098987168515080262) (lf 134702859460787)) (node (lf 100949364644900102929465414) (lf 9371927873127721943092) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8523751535) (lf 17248600134) (lf 8523751535) (lf 8523751535))) (node (node (lf 12416393353) (lf 3252619) (lf 9076707893861119770646) (lf 12416393353)) (node (lf 16711622809) (lf 6715371534432717832222) (lf 16711622809) (lf 16711622809)) (node (lf 48934106587159) (lf 9150666036628746534988) (lf 48934106587159) (lf 48934106587159)) (node (lf 140204444672215) (lf 115459526344786) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 270367) (lf 9371765723749927010320) (lf 9224281854147646013476) (lf 270367)) (node (lf 516153) (lf 9298239963929923944478) (lf 516153) (lf 516153)) (node (lf 138003407790235) (lf 1107974028146950152) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067245805) (lf 9224110701968642834440) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 110512261243017) (lf 3293467) (lf 801717706868277260) (lf 110512261243017)) (node (lf 855780697969049742) (lf 6863008534118911098904) (lf 135254024044626) (lf 855780697969049742)) (node (lf 1486237360290627659) (lf 8043618181331607306286) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1612353545167224870) (lf 141297579835418) (lf 1612353545167224870) (lf 1612353545167224870))) (node (node (lf 97316511015049) (lf 3260747) (lf 9224254820455253835790) (lf 97316511015049)) (node (lf 30239992635415) (lf 8043555121041219354652) (lf 9224480037820018114642) (lf 30239992635415)) (node (lf 7583965201) (lf 9371873831031705026614) (lf 7583965201) (lf 7583965201)) (node (lf 16174948529) (lf 16509837430) (lf 16174948529) (lf 16174948529))) (node (node (lf 120407194837147) (lf 3391869) (lf 107762474844186) (lf 120407194837147)) (node (lf 9224227824150620029082) (lf 7379481342685233922078) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 135804116164759) (lf 9298239993616737894484) (lf 135804116164759) (lf 135804116164759)) (node (lf 13872528070710259286072) (lf 141304022384750) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 99517413531813) (lf 9372080975723843518480) (lf 134151559610406) (lf 99517413531813)) (node (lf 1548449) (lf 7822239234749645635624) (lf 1548449) (lf 1548449)) (node (lf 6241755165) (lf 1157522970164740108) (lf 6241755165) (lf 6241755165)) (node (lf 140204578889919) (lf 9127706632) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 42333143965709) (lf 3309861) (lf 6124994650483552600078) (lf 42333143965709)) (node (lf 11879702697) (lf 7822320290746845429784) (lf 9076680887656518287410) (lf 11879702697)) (node (lf 59928820162635) (lf 8043708253324154880046) (lf 59928820162635) (lf 59928820162635)) (node (lf 16846250187) (lf 1157559255659610148) (lf 16846250187) (lf 16846250187))) (node (node (lf 14228553884) (lf 3391829) (lf 6567779563046216957974) (lf 14228553884)) (node (lf 105015642841239) (lf 7527109337371195686940) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410953392339) (lf 9371864826031473524794) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528305913909) (lf 1157536168062566468) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 85837127663781805736280076) (lf 7822104113566684741648) (lf 7231871364596804927524) (lf 85837127663781805736280076)) (node (lf 12685107373) (lf 7600896314765679738910) (lf 12685107373) (lf 12685107373)) (node (lf 103972048106303450790821912) (lf 9372081032898448162936) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1702428837122097210) (lf 6051171642093026263048) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 100067236446375) (lf 6715326495137909162008) (lf 9224263840848648126502) (lf 100067236446375)) (node (lf 1459212463588810756) (lf 7822347321140702724136) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 6376054863) (lf 1157516373229092878) (lf 6376054863) (lf 6376054863)) (node (lf 3195139) (lf 891787500392595464) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1006706695) (lf 3326217) (lf 6125057699778824273932) (lf 1006706695)) (node (lf 11879653513) (lf 7822176175558769311768) (lf 11946278962) (lf 11879653513)) (node (lf 117661570236615) (lf 7600977387255553949740) (lf 117661570236615) (lf 117661570236615)) (node (lf 2105565) (lf 17248206870) (lf 2105565) (lf 2105565))) (node (node (lf 25840603766799) (lf 3326259) (lf 6567788565847425204238) (lf 25840603766799)) (node (lf 133053122248883) (lf 9372026936926361485336) (lf 9224317900536851087428) (lf 133053122248883)) (node (lf 8707854109071898132676) (lf 9372062977818008420398) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091565) (lf 1125991177113255974) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 100066162573463) (lf 3285391) (lf 7231925400095752077334) (lf 100066162573463)) (node (lf 3825541145) (lf 8043744272225569259548) (lf 3825541145) (lf 3825541145)) (node (lf 134704470319301) (lf 9372062992111659581512) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298276040562678857908) (lf 1157562556476244038) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 86441664234464075638292494) (lf 6420223621556246741008) (lf 7453367401470543560740) (lf 86441664234464075638292494)) (node (lf 12819325111) (lf 7896134291938117009438) (lf 12819325111) (lf 12819325111)) (node (lf 67626072694859) (lf 17248092168) (lf 67626072694859) (lf 67626072694859)) (node (lf 2072701) (lf 6125012661583527231496) (lf 2072701) (lf 2072701)))) (node (node (node (lf 40133315338245) (lf 3227927) (lf 9224119711366920847372) (lf 40133315338245)) (node (lf 130304812884109) (lf 7527055291976643887128) (lf 134153707094086) (lf 130304812884109)) (node (lf 114912455614601) (lf 7379508373079091216430) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443613413) (lf 1157516374034399258) (lf 16443613413) (lf 16443613413))) (node (node (lf 927837191354318991) (lf 3195205) (lf 135249460641806) (lf 927837191354318991)) (node (lf 12416622757) (lf 8855148809891132719132) (lf 945866979804856394) (lf 12416622757)) (node (lf 114363102478534) (lf 9372080995515052818484) (lf 114363102478534) (lf 114363102478534)) (node (lf 62129856700463) (lf 14093533217) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 32437673631771) (lf 3473785) (lf 90170288537626) (lf 32437673631771)) (node (lf 34638576115739) (lf 7822176178857304195102) (lf 34638576115739) (lf 34638576115739)) (node (lf 65426781003799) (lf 9372062994310682837068) (lf 65426781003799) (lf 65426781003799)) (node (lf 135805995245751) (lf 1157560358258262098) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1319071) (lf 9371864802941729341456) (lf 9224317882944665042980) (lf 1319071)) (node (lf 1056829) (lf 9372080983420424912926) (lf 1056829) (lf 1056829)) (node (lf 1126020867820175514) (lf 1157507577001721868) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 9445872513900345131196) (lf 7305658325498614562824) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 109962438312073) (lf 3440925) (lf 7748515293456293724172) (lf 109962438312073)) (node (lf 855780697969049742) (lf 7822239225953552613400) (lf 135255768875116) (lf 855780697969049742)) (node (lf 181425459019851) (lf 7527172397661583638574) (lf 181425459019851) (lf 181425459019851)) (node (lf 16712081609) (lf 1157516374705487908) (lf 16712081609) (lf 16712081609))) (node (node (lf 7674566190327676371080) (lf 3391821) (lf 9002902898769591320590) (lf 7674566190327676371080)) (node (lf 65425170161703) (lf 7527055294175667142684) (lf 1126034055449444462) (lf 65425170161703)) (node (lf 14027448465) (lf 9371927874227233570870) (lf 14027448465) (lf 14027448465)) (node (lf 16443662547) (lf 17249026170) (lf 16443662547) (lf 16443662547))) (node (node (lf 12550660251) (lf 3506557) (lf 129752707727386) (lf 12550660251)) (node (lf 1548349) (lf 8855220868584682405918) (lf 1548349) (lf 1548349)) (node (lf 1108004270019068054) (lf 9298239994716249522262) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16712130745) (lf 1157562559563251828) (lf 16712130745) (lf 16712130745))) (node (node (lf 98967590600869) (lf 6420169582758764707864) (lf 7453286337776762372134) (lf 98967590600869)) (node (lf 2105529) (lf 7379535391378320605224) (lf 2105529) (lf 2105529)) (node (lf 16980353243) (lf 909815644810723340) (lf 16980353243) (lf 16980353243)) (node (lf 140754603131070) (lf 7231925392399170682888) (lf 140754603131070) (lf 140754603131070)))) (node (node (node (lf 9887797112474236461060) (lf 3309863) (lf 7305586271203111387150) (lf 9887797112474236461060)) (node (lf 11879686289) (lf 9150485864056349065240) (lf 909824988646293554) (lf 11879686289)) (node (lf 59929625469003) (lf 9371873826633658515502) (lf 59929625469003) (lf 59929625469003)) (node (lf 68727060930605) (lf 17248337958) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 30238650343447) (lf 3178841) (lf 738672809643114518) (lf 30238650343447)) (node (lf 105015642742935) (lf 8043618171436002656284) (lf 105015642742935) (lf 105015642742935)) (node (lf 133055269994707) (lf 9371873833230728282170) (lf 133055269994707) (lf 133055269994707)) (node (lf 1675407238955171892) (lf 141300398407748) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 14832345243) (lf 6420169578360718196752) (lf 9002758795676143108132) (lf 14832345243)) (node (lf 12685058205) (lf 8855274911780210950174) (lf 12685058205) (lf 12685058205)) (node (lf 14564384921) (lf 141303082745889) (lf 14564384921) (lf 14564384921)) (node (lf 140204713140411) (lf 7231763262812585050120) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1384489) (lf 7600770210677578252312) (lf 9076707902657212792870) (lf 1384489)) (node (lf 125908377215173) (lf 9150548923247225389096) (lf 125908377215173) (lf 125908377215173)) (node (lf 6375989279) (lf 1157522970298957838) (lf 6375989279) (lf 6375989279)) (node (lf 3260675) (lf 909801898902110216) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1543626759) (lf 3326221) (lf 7453223273088327909388) (lf 1543626759)) (node (lf 59927477723173) (lf 9150341748868272947224) (lf 108864805060676) (lf 59927477723173)) (node (lf 1646665) (lf 7896134299634698403884) (lf 1646665) (lf 1646665)) (node (lf 1777825) (lf 1157540563022135318) (lf 1777825) (lf 1777825))) (node (node (lf 9961593097067841052678) (lf 3408183) (lf 7748380186566983991310) (lf 9961593097067841052678)) (node (lf 31339638579237) (lf 6198817663272125448220) (lf 9224480030123436720196) (lf 31339638579237)) (node (lf 1695823) (lf 8043618184630142189620) (lf 1695823) (lf 1695823)) (node (lf 130307497500845) (lf 11946434610) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 117659959279767) (lf 3457393) (lf 882787997719232534) (lf 117659959279767)) (node (lf 12416639145) (lf 9371927859933582409756) (lf 12416639145) (lf 12416639145)) (node (lf 14564368581) (lf 9371873843126332932172) (lf 14564368581) (lf 14564368581)) (node (lf 69827109511223) (lf 111061479833674) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 87421577519247) (lf 9371720687753653223440) (lf 9076680879959936892964) (lf 87421577519247)) (node (lf 12819292335) (lf 9371873817837565493278) (lf 12819292335) (lf 12819292335)) (node (lf 104576584825608357357961290) (lf 891801246032773128) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68727329366109) (lf 6125057697579801018376) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 79790579942186610048679940) (lf 3424537) (lf 111060070252556) (lf 79790579942186610048679940)) (node (lf 8707709976289488437388) (lf 8043564126041450856472) (lf 129755928952906) (lf 8707709976289488437388)) (node (lf 114912455598217) (lf 6863008546213539004462) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547813) (lf 1157522971104264218) (lf 16443547813) (lf 16443547813))) (node (node (lf 44531361898509) (lf 3342661) (lf 7453286324582622838798) (lf 44531361898509)) (node (lf 16443154597) (lf 6420223628153316507676) (lf 1098989367538335818) (lf 16443154597)) (node (lf 114363102445710) (lf 7822320307239519846454) (lf 114363102445710) (lf 114363102445710)) (node (lf 1974385) (lf 15838576673) (lf 1974385) (lf 1974385))) (node (node (lf 1270046982769180699) (lf 3187075) (lf 7748371185964799000602) (lf 1270046982769180699)) (node (lf 94905178124558541550665754) (lf 6862963501421172195358) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103366625961301253300994070) (lf 9371927887421373104206) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1117028513516011702) (lf 1157559260491448428) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1351717) (lf 9150512881256066826256) (lf 9224480012531250675748) (lf 1351717)) (node (lf 96718788214909369626001440) (lf 7600842277067709333544) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241869909) (lf 738678858970333196) (lf 6241869909) (lf 6241869909)) (node (lf 2089087) (lf 9076545756577952743432) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1663117) (lf 3359007) (lf 7748524300655548481548) (lf 1663117)) (node (lf 7583703087) (lf 9297978751853001097240) (lf 16778215534) (lf 7583703087)) (node (lf 129207314784459) (lf 8043681231726390607918) (lf 129207314784459) (lf 129207314784459)) (node (lf 136355549839560) (lf 1157522971775352868) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 12147990681) (lf 3408207) (lf 9076707889463073259534) (lf 12147990681)) (node (lf 93696104730989123407757334) (lf 9371729701549977747484) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14027399313) (lf 7822320309438543102010) (lf 14027399313) (lf 14027399313)) (node (lf 16577880243) (lf 1157540564901183538) (lf 16577880243) (lf 16577880243))) (node (node (lf 981886983952629915) (lf 3473791) (lf 7231925402294775332890) (lf 981886983952629915)) (node (lf 8389107771) (lf 7379508364282998194206) (lf 8389107771) (lf 8389107771)) (node (lf 8120901719) (lf 9150666044325327929434) (lf 8120901719) (lf 8120901719)) (node (lf 2056315) (lf 5534653800828964536328) (lf 2056315) (lf 2056315))) (node (node (lf 1368103) (lf 7600761203478323494936) (lf 9076680881059448520742) (lf 1368103)) (node (lf 9445588753034933305504) (lf 7527172394363048755240) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832803997) (lf 88520082178060) (lf 14832803997) (lf 14832803997)) (node (lf 1056889) (lf 7305793433487435923464) (lf 1056889) (lf 1056889)))) (node (node (node (lf 11611021453) (lf 3506473) (lf 6125012664882062114830) (lf 11611021453)) (node (lf 16174686353) (lf 9371864807339775852568) (lf 9076743938051301589042) (lf 16174686353)) (node (lf 100344237589254090412032012) (lf 9371900848231422787630) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1639371844329504812) (lf 891803996489564198) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 47830836371463) (lf 3375457) (lf 7453232285785140805654) (lf 47830836371463)) (node (lf 7010591510958326464662) (lf 9371783744745506291740) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48933972369477) (lf 9298140900131284402234) (lf 48933972369477) (lf 48933972369477)) (node (lf 139104933028069) (lf 1157562556342026308) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 8117414157133615939724) (lf 9371648630159615164432) (lf 108862657576996) (lf 8117414157133615939724)) (node (lf 16980091037) (lf 7527172388865490616350) (lf 16980091037) (lf 16980091037)) (node (lf 16711885001) (lf 137449759055994) (lf 16711885001) (lf 16711885001)) (node (lf 139105067032763) (lf 639585921259388936) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 10920724719606218129416) (lf 8855148807692109463576) (lf 9076743931454231822374) (lf 10920724719606218129416)) (node (lf 125358017413317) (lf 7600842279266732589100) (lf 125358017413317) (lf 125358017413317)) (node (lf 778321) (lf 945844441963970574) (lf 778321) (lf 778321)) (node (lf 3326211) (lf 9224470989938833129480) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 17314136068) (lf 3514795) (lf 82472767504396) (lf 17314136068)) (node (lf 97318121824393) (lf 6420223625954293252120) (lf 9224434977634488516646) (lf 97318121824393)) (node (lf 5302198343) (lf 7379535393577343860780) (lf 5302198343) (lf 5302198343)) (node (lf 729169) (lf 1157559254183215118) (lf 729169) (lf 729169))) (node (node (lf 95118293082253) (lf 3506477) (lf 7231862345302922264590) (lf 95118293082253)) (node (lf 168229171789875) (lf 9298086838244058185752) (lf 7748542345840383574084) (lf 168229171789875)) (node (lf 130305886871749) (lf 9150566940944269787182) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057873069) (lf 1157540564095877158) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10256777044239291973655) (lf 3514795) (lf 111060741341206) (lf 10256777044239291973655)) (node (lf 9076653868811560468630) (lf 7600977378459460927516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12544308438262509879364) (lf 9372080998813587701818) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 139104664461493) (lf 108862456578118) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 34636696870927) (lf 7895918111459421437968) (lf 134151425392676) (lf 34636696870927)) (node (lf 8523341883) (lf 9150485867354883948574) (lf 8523341883) (lf 8523341883)) (node (lf 51133398278171) (lf 1157507576733286408) (lf 51133398278171) (lf 51133398278171)) (node (lf 138004481663163) (lf 82472499068936) (lf 138004481663163) (lf 138004481663163)))) (node (node (node (lf 4765048839) (lf 3408145) (lf 91268860657676) (lf 4765048839)) (node (lf 90673421238059478307602444) (lf 7527046284777389129752) (lf 134153572876356) (lf 90673421238059478307602444)) (node (lf 12101460473106039095304) (lf 9298140892434703007788) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1990885) (lf 1157559254720086038) (lf 1990885) (lf 1990885))) (node (node (lf 13892722831) (lf 3408193) (lf 107761669537806) (lf 13892722831)) (node (lf 11363716799950966136868) (lf 6862900449926877265948) (lf 1062958371093446726) (lf 11363716799950966136868)) (node (lf 61028197556239) (lf 9298113875234985246772) (lf 61028197556239) (lf 61028197556239)) (node (lf 9298240007368015970476) (lf 13288128545) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 84628054252200188107210760) (lf 3228021) (lf 891795196973989910) (lf 84628054252200188107210760)) (node (lf 16711622837) (lf 6346436652957855711262) (lf 16711622837) (lf 16711622837)) (node (lf 16443416773) (lf 8855419052257054507084) (lf 16443416773) (lf 16443416773)) (node (lf 140204444672243) (lf 1126010968322555978) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 855771900802187406) (lf 9150368766067990708240) (lf 7748542328248197529636) (lf 855771900802187406)) (node (lf 17114325151) (lf 9298140884738121613342) (lf 17114325151) (lf 17114325151)) (node (lf 138003407855819) (lf 141296371875848) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658288700) (lf 738665113061720072) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 92919001391241) (lf 3195163) (lf 135249326424076) (lf 92919001391241)) (node (lf 11142328850567662002190) (lf 7379508360984463310872) (lf 129756465823826) (lf 11142328850567662002190)) (node (lf 7969930299079227113608) (lf 9297978763947629002798) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 974919) (lf 945844442769276954) (lf 974919) (lf 974919))) (node (node (lf 82209907429036952849072136) (lf 3162443) (lf 7748515294555805351950) (lf 82209907429036952849072136)) (node (lf 65424767508519) (lf 7379472334386467536924) (lf 9224480033421971603530) (lf 65424767508519)) (node (lf 5436448785) (lf 9371864823832450269238) (lf 5436448785) (lf 5436448785)) (node (lf 13577380161132188794928) (lf 16375513121) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 1270064576834289691) (lf 3309947) (lf 747682207921127450) (lf 1270064576834289691)) (node (lf 138001260109979) (lf 9371720695450234617886) (lf 138001260109979) (lf 138001260109979)) (node (lf 119311441649815) (lf 9372081009808703979598) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528305946681) (lf 135250735710318) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1315075283132653572) (lf 9372026932528314974224) (lf 115459861659686) (lf 1315075283132653572)) (node (lf 2105535) (lf 7896017203845363302440) (lf 2105535) (lf 2105535)) (node (lf 8389369941) (lf 10805673996) (lf 8389369941) (lf 8389369941)) (node (lf 115457138711704186634616894) (lf 111059801817096) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1155085) (lf 3195173) (lf 1107962482066833420) (lf 1155085)) (node (lf 7583703081) (lf 8043618169236979400728) (lf 7453367409167124955186) (lf 7583703081)) (node (lf 1053962173398221003) (lf 9298077843139431333934) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1117024664285675688) (lf 1157554857613033508) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 14228357272) (lf 3277139) (lf 9076897040647423164430) (lf 14228357272)) (node (lf 135802102669479) (lf 8043600157037493141532) (lf 135802102669479) (lf 135802102669479)) (node (lf 185823237144659) (lf 8043699252721969889338) (lf 185823237144659) (lf 185823237144659)) (node (lf 2007157) (lf 1157562555134066738) (lf 2007157) (lf 2007157))) (node (node (lf 10478020867438799962124) (lf 6346364587667236257808) (lf 1098962979259269146) (lf 10478020867438799962124)) (node (lf 8389107757) (lf 9371765731446508404766) (lf 8389107757) (lf 8389107757)) (node (lf 8120901705) (lf 9298276037806919712880) (lf 8120901705) (lf 8120901705)) (node (lf 1702429936701104218) (lf 7231754255613330292744) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 10846928735012546469894) (lf 6346391613663047041048) (lf 891803993067012134) (lf 10846928735012546469894)) (node (lf 1459212463857270853) (lf 9150485872852442087464) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376087631) (lf 1157507577135939598) (lf 6376087631) (lf 6376087631)) (node (lf 2105585) (lf 9076680864566774104072) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 2483134469) (lf 3211529) (lf 84671790792716) (lf 2483134469)) (node (lf 11342766217) (lf 7379454317788934766616) (lf 111062620389426) (lf 11342766217)) (node (lf 12027664488512367419398) (lf 7822320301741961707564) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 106390194915959185433296928) (lf 1157516373765963798) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 918828892453732493) (lf 3227955) (lf 9076536752677232869390) (lf 918828892453732493)) (node (lf 133603213615283) (lf 9150548914451132366872) (lf 9224281871739832057924) (lf 133603213615283)) (node (lf 130306960629957) (lf 9298239972726016966702) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091621) (lf 1157559255793827878) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 118208171548823) (lf 3244397) (lf 134150485868566) (lf 118208171548823)) (node (lf 8120639543) (lf 9371864809538799108124) (lf 8120639543) (lf 8120639543)) (node (lf 121510330785989) (lf 9150539933640156676168) (lf 121510330785989) (lf 121510330785989)) (node (lf 9298276040563618382004) (lf 1107994370789785670) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 52228882882575) (lf 9297870661063897497616) (lf 7748434241857140441124) (lf 52228882882575)) (node (lf 4228243487) (lf 8855355976573503766558) (lf 4228243487) (lf 4228243487)) (node (lf 52232909905947) (lf 1157516372826439688) (lf 52232909905947) (lf 52232909905947)) (node (lf 9372081034554964132026) (lf 9002686722688942260232) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 40134925950983) (lf 3522833) (lf 8707610877302113878028) (lf 40134925950983)) (node (lf 103915460010125) (lf 6715398552731947221016) (lf 115462009143366) (lf 103915460010125)) (node (lf 13490512069) (lf 9298276000423524368428) (lf 13490512069) (lf 13490512069)) (node (lf 2007269) (lf 738678859909857306) (lf 2007269) (lf 2007269))) (node (node (lf 13892837519) (lf 3522881) (lf 129751902421006) (lf 13892837519)) (node (lf 12148170917) (lf 7822131141761518780444) (lf 1107994367904038982) (lf 12148170917)) (node (lf 114912858300615) (lf 9298239976024551850036) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584210991) (lf 13556596769) (lf 7584210991) (lf 7584210991))) (node (node (lf 14563877001) (lf 3408249) (lf 1098960780236013590) (lf 14563877001)) (node (lf 1531963) (lf 6862945487022662680606) (lf 1531963) (lf 1531963)) (node (lf 52232641470487) (lf 9298239989218691383372) (lf 52232641470487) (lf 52232641470487)) (node (lf 140204444672183) (lf 141301337931858) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 270365) (lf 8043618164838932889616) (lf 8707809048879858073636) (lf 270365)) (node (lf 516145) (lf 9372026940224896368670) (lf 516145) (lf 516145)) (node (lf 1126020867820241098) (lf 1157560353292206088) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 139105067245789) (lf 91268592222216) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 92369178460297) (lf 3326235) (lf 9076599801972504543244) (lf 92369178460297)) (node (lf 104465417232550) (lf 7379517368183718068248) (lf 137453047332946) (lf 104465417232550)) (node (lf 1486237360290627659) (lf 8855274920576303972398) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 16711983305) (lf 1157559254988521498) (lf 16711983305) (lf 16711983305))) (node (node (lf 97316510998665) (lf 3293515) (lf 7453376396575170412558) (lf 97316510998665)) (node (lf 65424633258023) (lf 9297933718055750565916) (lf 1099008059236008044) (lf 65424633258023)) (node (lf 14027448525) (lf 9371900852629469298742) (lf 14027448525) (lf 14027448525)) (node (lf 1153054011597390000) (lf 17248993398) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 12550643867) (lf 3416479) (lf 108861986488346) (lf 12550643867)) (node (lf 1126004373065261210) (lf 7527055295275178770462) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 135804116066455) (lf 9372026969911710318676) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872528070710125068344) (lf 1157560360539963508) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 125905692598437) (lf 5829873772398985314328) (lf 135251071254566) (lf 125905692598437)) (node (lf 2105533) (lf 8043600163634562908200) (lf 2105533) (lf 2105533)) (node (lf 8389369885) (lf 882794047046451212) (lf 8389369885) (lf 8389369885)) (node (lf 140754603163894) (lf 134149546344456) (lf 140754603163894) (lf 140754603163894)))) (node (node (node (lf 42334217707533) (lf 3326245) (lf 82472901722126) (lf 42334217707533)) (node (lf 11879702673) (lf 7896107267041817853976) (lf 9224254840246463135794) (lf 11879702673)) (node (lf 51132458688581) (lf 8855364992568851546158) (lf 51132458688581) (lf 51132458688581)) (node (lf 137454793089226) (lf 1157562554194542628) (lf 137454793089226) (lf 137454793089226))) (node (node (lf 116560313417880) (lf 3424597) (lf 7231862349700968775702) (lf 116560313417880)) (node (lf 100617327796375) (lf 7600896313666168111132) (lf 100617327796375) (lf 100617327796375)) (node (lf 133605092925651) (lf 8043708259921224646714) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727329169461) (lf 945863684692525124) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10478164998020239958028) (lf 7895891089861657165840) (lf 7305658340891777351716) (lf 10478164998020239958028)) (node (lf 12685107357) (lf 7822257243650597011486) (lf 12685107357) (lf 12685107357)) (node (lf 14564384981) (lf 88520082333708) (lf 14564384981) (lf 14564384981)) (node (lf 1702429936633724986) (lf 6124958618387998687240) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 11678318759) (lf 6862900447727854010392) (lf 7748542329347709157414) (lf 11678318759)) (node (lf 1459212463857246212) (lf 9150512894450206359592) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 8523604055) (lf 9529729038) (lf 8523604055) (lf 8523604055)) (node (lf 3219847) (lf 9002902895471056437256) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1543577607) (lf 3178765) (lf 90169349013516) (lf 1543577607)) (node (lf 12416524425) (lf 7895963151853741735960) (lf 134152364916786) (lf 12416524425)) (node (lf 13826064583) (lf 8043699245025388494892) (lf 13826064583) (lf 13826064583)) (node (lf 1810593) (lf 1157522970835828758) (lf 1810593) (lf 1810593))) (node (node (lf 43432789811215) (lf 3391797) (lf 7231871352502177021966) (lf 43432789811215)) (node (lf 133053390684339) (lf 9298275989428408090648) (lf 1098986069003452484) (lf 133053390684339)) (node (lf 8117504253868195217548) (lf 9372080992216517935150) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507057627309) (lf 1157562554328760358) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117658348617879) (lf 3375473) (lf 7748434234160559046678) (lf 117658348617879)) (node (lf 8120639529) (lf 8855419025868775440412) (lf 8120639529) (lf 8120639529)) (node (lf 14295916741) (lf 9372081006510169096264) (lf 14295916741) (lf 14295916741)) (node (lf 2023543) (lf 945866983227408458) (lf 2023543) (lf 2023543))) (node (node (lf 86441664369572614550798358) (lf 8043537100045640073232) (lf 7748515306650433257508) (lf 86441664369572614550798358)) (node (lf 12819325103) (lf 8043708244528061857822) (lf 12819325103) (lf 12819325103)) (node (lf 50033349713947) (lf 801729253485199368) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727732084845) (lf 84671522357256) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 22541666230281) (lf 3277079) (lf 97865930522636) (lf 22541666230281)) (node (lf 846773498580074636) (lf 7600842268271616311320) (lf 135253218738246) (lf 846773498580074636)) (node (lf 14564270279) (lf 7822230230848925761582) (lf 14564270279) (lf 14564270279)) (node (lf 15906676933) (lf 10335035418) (lf 15906676933) (lf 15906676933))) (node (node (lf 1187857) (lf 3227973) (lf 137448483930126) (lf 1187857)) (node (lf 16443187381) (lf 9150296715071022415900) (lf 9076743951245441122378) (lf 16443187381)) (node (lf 936862535504150670) (lf 7379535399074901999670) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8523735119) (lf 14094180434) (lf 8523735119) (lf 8523735119))) (node (node (lf 50029859676187) (lf 3506553) (lf 7231862351899992031258) (lf 50029859676187)) (node (lf 67624193450011) (lf 8043537107742221467678) (lf 67624193450011) (lf 67624193450011)) (node (lf 65427317907479) (lf 9372081008709192351820) (lf 65427317907479) (lf 65427317907479)) (node (lf 140204310192311) (lf 1126015366369067090) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1319069) (lf 7896134284241535614992) (lf 9224434976534976888868) (lf 1319069)) (node (lf 466993) (lf 7379472340983537303592) (lf 466993) (lf 466993)) (node (lf 9224362949183415074970) (lf 725164211797442572) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9445872513900345000124) (lf 8707610875103090622472) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 900812294652559497) (lf 3473693) (lf 882782500161093644) (lf 900812294652559497)) (node (lf 104465350049934) (lf 7896026202248525037592) (lf 137454792163436) (lf 104465350049934)) (node (lf 120410416455883) (lf 7600959373956556062766) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712081577) (lf 11006148641) (lf 16712081577) (lf 16712081577))) (node (node (lf 7674638256168252850316) (lf 3457357) (lf 7748542316153569624078) (lf 7674638256168252850316)) (node (lf 65425170161687) (lf 7600842270470639566876) (lf 1126035154961088622) (lf 65425170161687)) (node (lf 14027432137) (lf 9372026953419035902006) (lf 14027432137) (lf 14027432137)) (node (lf 16443662515) (lf 1157532868319674418) (lf 16443662515) (lf 16443662515))) (node (node (lf 14698143899) (lf 3539325) (lf 10335666202) (lf 14698143899)) (node (lf 4094124085) (lf 9150368773764572102686) (lf 4094124085) (lf 4094124085)) (node (lf 1108004270018969750) (lf 9372026971011221946454) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16712114393) (lf 1126035157578367094) (lf 16712114393) (lf 16712114393))) (node (node (lf 125355869667493) (lf 6862891440528599253016) (lf 7748434242956652068902) (lf 125355869667493)) (node (lf 1450145) (lf 7527109343968265453608) (lf 1450145) (lf 1450145)) (node (lf 14832853149) (lf 945844441829752844) (lf 14832853149) (lf 14832853149)) (node (lf 2105473) (lf 801715507845021704) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9887797121270329483268) (lf 3408169) (lf 7748308128972945932302) (lf 9887797121270329483268)) (node (lf 16174686381) (lf 9298059816646293913624) (lf 9076707909254282559538) (lf 16174686381)) (node (lf 59928551710733) (lf 8855392014166615818286) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722466349) (lf 1157522971909570598) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 47830836387863) (lf 3359067) (lf 9076536757075279380502) (lf 47830836387863)) (node (lf 135802505322663) (lf 8855274910680699322396) (lf 135802505322663) (lf 135802505322663)) (node (lf 133055538430163) (lf 8043735281518988918842) (lf 133055538430163) (lf 133055538430163)) (node (lf 139104664576213) (lf 1157559257807093828) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12684861581) (lf 6862891436130552741904) (lf 9224119724561060380708) (lf 12684861581)) (node (lf 16980091061) (lf 9150422816960100646942) (lf 16980091061) (lf 16980091061)) (node (lf 14564368585) (lf 17247879201) (lf 14564368585) (lf 14564368585)) (node (lf 139105067229371) (lf 7305550239107557474312) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 22542605918217) (lf 7822131139562495524888) (lf 9224281855247157641254) (lf 22542605918217)) (node (lf 125908377247941) (lf 9372026945722454507560) (lf 125908377247941) (lf 125908377247941)) (node (lf 8523603999) (lf 1157532865903755278) (lf 8523603999) (lf 8523603999)) (node (lf 3285391) (lf 1062924286232985608) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 2617368583) (lf 3162383) (lf 738667312084975628) (lf 2617368583)) (node (lf 59926403915789) (lf 9297915701458217795608) (lf 111063828348996) (lf 59926403915789)) (node (lf 40136939708425) (lf 8855364991469339918380) (lf 40136939708425) (lf 40136939708425)) (node (lf 2105553) (lf 1062938032812687382) (lf 2105553) (lf 2105553))) (node (node (lf 81605370723245044590043142) (lf 3506487) (lf 8707610878401625505806) (lf 81605370723245044590043142)) (node (lf 33538661834789) (lf 6346391615862070296604) (lf 909835983762571334) (lf 33538661834789)) (node (lf 44535523139599) (lf 7822320306140008218676) (lf 44535523139599) (lf 44535523139599)) (node (lf 139104127393965) (lf 17248436274) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1253401) (lf 3482023) (lf 9076680872263355498518) (lf 1253401)) (node (lf 12416639129) (lf 9150666010240467468316) (lf 12416639129) (lf 12416639129)) (node (lf 16443449557) (lf 8043735291414593568844) (lf 16443449557) (lf 16443449557)) (node (lf 8121147447) (lf 141300801060938) (lf 8121147447) (lf 8121147447))) (node (node (lf 105014032031895) (lf 7527055287578597376016) (lf 9224254832549881741348) (lf 105014032031895)) (node (lf 12819292319) (lf 8043735266125826129950) (lf 12819292319) (lf 12819292319)) (node (lf 104576584825608357357895706) (lf 945844441561317384) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329366077) (lf 90169080578056) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 79791760533807327459983364) (lf 3473689) (lf 115458116829196) (lf 79791760533807327459983364)) (node (lf 1433647) (lf 9150368770466037219352) (lf 13556891722) (lf 1433647)) (node (lf 14564270277) (lf 7600878309163263246382) (lf 14564270277) (lf 14564270277)) (node (lf 15369543845) (lf 882794047985975322) (lf 15369543845) (lf 15369543845))) (node (node (lf 26939175854089) (lf 3342663) (lf 7748434229762512535566) (lf 26939175854089)) (node (lf 9002857885867424759972) (lf 6862945485923151052828) (lf 1107996566927294538) (lf 9002857885867424759972)) (node (lf 5436465225) (lf 7896107283534492270646) (lf 5436465225) (lf 5436465225)) (node (lf 62129856946257) (lf 17248911468) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1270064574955225115) (lf 3195259) (lf 9076536759274302636058) (lf 1270064574955225115)) (node (lf 103916399648923) (lf 7379472335485979164702) (lf 103916399648923) (lf 103916399648923)) (node (lf 103367511432038939215052822) (lf 9150666037728258162766) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1144050661371592886) (lf 1157560360003092588) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 29140078370853) (lf 9371873810140984098832) (lf 97867675353126) (lf 29140078370853)) (node (lf 1564861) (lf 9150368779262130241576) (lf 1564861) (lf 1564861)) (node (lf 6241869901) (lf 1157515273583230988) (lf 6241869901) (lf 6241869901)) (node (lf 69827243729007) (lf 9224119709167897591816) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 1269903) (lf 3408159) (lf 9224263826554996965388) (lf 1269903)) (node (lf 3288703017) (lf 9371765728147973521432) (lf 135256305746036) (lf 3288703017)) (node (lf 14698520779) (lf 9150485876150976970798) (lf 14698520779) (lf 14698520779)) (node (lf 136355549839528) (lf 882795697723179044) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 14295474329) (lf 3457359) (lf 9076743918260092289038) (lf 14295474329)) (node (lf 101717107957927) (lf 8043591149838238384156) (lf 101717107957927) (lf 101717107957927)) (node (lf 16174948497) (lf 7896107285733515526202) (lf 16174948497) (lf 16174948497)) (node (lf 16846315731) (lf 1157554858552557618) (lf 16846315731) (lf 16846315731))) (node (node (lf 1286173) (lf 3506559) (lf 801725403449671706) (lf 1286173)) (node (lf 4094074925) (lf 8043591150937750011934) (lf 4094074925) (lf 4094074925)) (node (lf 5973401625) (lf 9298239996915272777818) (lf 5973401625) (lf 5973401625)) (node (lf 69827377979483) (lf 6051162634893771505672) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 30239724216359) (lf 7895909108658213191704) (lf 9224254833649393369126) (lf 30239724216359)) (node (lf 1613893) (lf 7600959370658021179432) (lf 1613893) (lf 1613893)) (node (lf 16980353229) (lf 141296640311308) (lf 16980353229) (lf 16980353229)) (node (lf 1056881) (lf 7453367386077380771848) (lf 1056881) (lf 1056881)))) (node (node (node (lf 13758505101) (lf 3522857) (lf 84671925010446) (lf 13758505101)) (node (lf 1466419) (lf 7822347312344609701912) (lf 9224317890641246437426) (lf 1466419)) (node (lf 100344827939109294114947084) (lf 9150548926545760272430) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429788193594314162220) (lf 891803994342080550) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 47832447049751) (lf 3408225) (lf 7748380190965030502422) (lf 47832447049751)) (node (lf 9076653869361651925158) (lf 7896107269240841109532) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51132995625029) (lf 9371927876426256826426) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104933028053) (lf 909835987185123398) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1302559) (lf 6198817656675055681552) (lf 111061680865316) (lf 1302559)) (node (lf 1564735) (lf 7600959365160463040542) (lf 1564735) (lf 1564735)) (node (lf 14564270233) (lf 725156514947497992) (lf 14564270233) (lf 14564270233)) (node (lf 140204578857179) (lf 9002650693891923230728) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 97318121824421) (lf 9150296712871999160344) (lf 9224317884044176670758) (lf 97318121824421)) (node (lf 125358554284229) (lf 8855220876281263800364) (lf 125358554284229) (lf 125358554284229)) (node (lf 1056863) (lf 1157540562485264398) (lf 1056863) (lf 1056863)) (node (lf 3350935) (lf 9224479997138087886856) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 872488965) (lf 3547567) (lf 7231799293808627335180) (lf 872488965)) (node (lf 11879653543) (lf 6641584554839210524696) (lf 9224471006431507546150) (lf 11879653543)) (node (lf 5839069255) (lf 7527109346167288709164) (lf 5839069255) (lf 5839069255)) (node (lf 1056857) (lf 1157560353694859278) (lf 1056857) (lf 1056857))) (node (node (lf 112710479126669) (lf 3359023) (lf 7453223274187839537166) (lf 112710479126669)) (node (lf 168229171806259) (lf 9371873814539030609944) (lf 909834884250943556) (lf 168229171806259)) (node (lf 112713566560397) (lf 9298140893534214635566) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127639757) (lf 1157554857747251238) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10256777044238889312262) (lf 3539297) (lf 115458787917846) (lf 10256777044238889312262)) (node (lf 1515577) (lf 8043699236229295472668) (lf 1515577) (lf 1515577)) (node (lf 12544308438262711230532) (lf 9371864833728054919240) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 139104664330421) (lf 141300532625478) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 52228882915343) (lf 8043492064049366286352) (lf 135250937036836) (lf 52228882915343)) (node (lf 4228309039) (lf 9298059819944828796958) (lf 4228309039) (lf 4228309039)) (node (lf 67626206978123) (lf 1157509775756574728) (lf 67626206978123) (lf 67626206978123)) (node (lf 9372081034555501134042) (lf 6567716504954852261896) (lf 9372081034555501134042) (lf 9372081034555501134042)))) (node (node (node (lf 1122313) (lf 3440913) (lf 6567788564747913576460) (lf 1122313)) (node (lf 97318390243469) (lf 7600833261072361553944) (lf 135253084520516) (lf 97318390243469)) (node (lf 12101460473106039078920) (lf 9371927868729675431980) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1990891) (lf 1157560354231730198) (lf 1990891) (lf 1990891))) (node (node (lf 113810124972175) (lf 3440961) (lf 108861181181966) (lf 113810124972175)) (node (lf 12416622771) (lf 7379409283991684235292) (lf 9003074066341757288518) (lf 12416622771)) (node (lf 61028197523471) (lf 9150566944242804670516) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298226494919463764140) (lf 13288874054) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10330573028833030774792) (lf 3277173) (lf 9076689879462610255894) (lf 10330573028833030774792)) (node (lf 12416524441) (lf 6420223629252828135454) (lf 12416524441) (lf 12416524441)) (node (lf 9003002018649834406084) (lf 9298140910026889052236) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905775538391) (lf 1157562556744679498) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 855771900802154638) (lf 9371729694952907980816) (lf 909817292064899108) (lf 855771900802154638)) (node (lf 9371806279240076607646) (lf 9371927861033094037534) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 120410684874907) (lf 1098966828892192776) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672121417788) (lf 9002749773083725561864) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 110511187435657) (lf 3244315) (lf 137448349712396) (lf 110511187435657)) (node (lf 97318524477583) (lf 7600869289869380583448) (lf 14093762642) (lf 97318524477583)) (node (lf 1663051) (lf 9371765740242601426990) (lf 1663051) (lf 1663051)) (node (lf 974887) (lf 1157540563290570778) (lf 974887) (lf 974887))) (node (node (lf 82209907429036952849055752) (lf 3195211) (lf 882783599672721422) (lf 82209907429036952849055752)) (node (lf 34638307680295) (lf 7527046286976412385308) (lf 1098993765584846930) (lf 34638307680295)) (node (lf 7583965257) (lf 7896134305132256542774) (lf 7583965257) (lf 7583965257)) (node (lf 16175177937) (lf 17248977012) (lf 16175177937) (lf 16175177937))) (node (node (lf 10671595675) (lf 3342715) (lf 9076545766473557393434) (lf 10671595675)) (node (lf 855787295844221082) (lf 6715398556030482104350) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 135804116164807) (lf 9298140914424935563348) (lf 135804116164807) (lf 135804116164807)) (node (lf 13872528070710259515480) (lf 141303753916526) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 1315079681179164676) (lf 9298275985030361579536) (lf 129753513033766) (lf 1315079681179164676)) (node (lf 1548473) (lf 7379517376979811090472) (lf 1548473) (lf 1548473)) (node (lf 6241820701) (lf 17248124940) (lf 6241820701) (lf 6241820701)) (node (lf 115457138711704186097745982) (lf 115457848393736) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 15944059559941) (lf 3227941) (lf 9076897039547911536652) (lf 15944059559941)) (node (lf 7583703057) (lf 7527172385566955733016) (lf 7748515314347014651954) (lf 7583703057)) (node (lf 1679437) (lf 9371864819434403758126) (lf 1679437) (lf 1679437)) (node (lf 16846266603) (lf 141298250924068) (lf 16846266603) (lf 16846266603))) (node (node (lf 116560313417880) (lf 3293523) (lf 84672461881366) (lf 116560313417880)) (node (lf 135802102669463) (lf 9371765730346996776988) (lf 135802102669463) (lf 135802102669463)) (node (lf 185823505580115) (lf 8855355991966666555450) (lf 185823505580115) (lf 185823505580115)) (node (lf 68727597867093) (lf 1157533969039278148) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10478164982626875817996) (lf 6641512492847125954576) (lf 1107970178648227866) (lf 10478164982626875817996)) (node (lf 8389107741) (lf 7379535385880762466334) (lf 8389107741) (lf 8389107741)) (node (lf 5973286937) (lf 9372063014101892137072) (lf 5973286937) (lf 5973286937)) (node (lf 1702429936701104186) (lf 7305541231908302716936) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 100617059377319) (lf 6420178589958019465240) (lf 9002902911963730853926) (lf 100617059377319)) (node (lf 11953868503918762827780) (lf 9298059825442386935848) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 8523604059) (lf 1157509776159227918) (lf 8523604059) (lf 8523604059)) (node (lf 3162371) (lf 9224254817156718952456) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 4630618117) (lf 3227913) (lf 6567734521552385032204) (lf 4630618117)) (node (lf 11879653541) (lf 7527028270378879615000) (lf 115460666966066) (lf 11879653541)) (node (lf 118211393167559) (lf 7896107278036934131756) (lf 118211393167559) (lf 118211393167559)) (node (lf 1810649) (lf 10066599958) (lf 1810649) (lf 1810649))) (node (node (lf 1171471) (lf 3277107) (lf 9224110705267177717774) (lf 1171471)) (node (lf 133603213631667) (lf 9371909843336049639448) (lf 945863681269973060) (lf 133603213631667)) (node (lf 121509793800333) (lf 9372026949020989390894) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057823917) (lf 1107976778603741222) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 118209782161559) (lf 3309933) (lf 135249997512726) (lf 118209782161559)) (node (lf 3825639449) (lf 7896134290838605381660) (lf 3825639449) (lf 3825639449)) (node (lf 134705007206611) (lf 9150548940839411433544) (lf 134705007206611) (lf 134705007206611)) (node (lf 9150688575524852891828) (lf 1157560357452955718) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 52231030431767) (lf 9371657637358869921808) (lf 801730901007810596) (lf 52231030431767)) (node (lf 8523341871) (lf 9298077834343338311710) (lf 8523341871) (lf 8523341871)) (node (lf 52232909840411) (lf 9127075848) (lf 52232909840411) (lf 52232909840411)) (node (lf 9298289549712696230074) (lf 9076473698983914684424) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 13745036271621) (lf 3162391) (lf 747674511339733004) (lf 13745036271621)) (node (lf 130304812884133) (lf 6862972505321892069400) (lf 129755660517446) (lf 130304812884133)) (node (lf 110514274869385) (lf 9372062976718496792620) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876165) (lf 1157515274522755098) (lf 1876165) (lf 1876165))) (node (node (lf 13892968591) (lf 3547567) (lf 9530359822) (lf 13892968591)) (node (lf 134702322573477) (lf 7895918118056491204636) (lf 9076897071433748742214) (lf 134702322573477)) (node (lf 114912858267791) (lf 9372026952319524274228) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826572574799) (lf 13557309514) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7969822190145161576584) (lf 3424633) (lf 1107967979624972310) (lf 7969822190145161576584)) (node (lf 33539064487963) (lf 7379454321087469649950) (lf 33539064487963) (lf 33539064487963)) (node (lf 65426781003847) (lf 9372026965513663807564) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775308983) (lf 1157559258746617938) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 270361) (lf 8043681215233716191248) (lf 945846089083928612) (lf 270361)) (node (lf 499769) (lf 9298275992726942973982) (lf 499769) (lf 499769)) (node (lf 990912328639266970) (lf 1125988426656464904) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 139105067245757) (lf 6567788562548890320904) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 109961364504713) (lf 3375389) (lf 7305793435686459179020) (lf 109961364504713)) (node (lf 96768768655502) (lf 7527091320773662916632) (lf 15838593132) (lf 96768768655502)) (node (lf 181424653697099) (lf 9150422825756193669166) (lf 181424653697099) (lf 181424653697099)) (node (lf 16711983273) (lf 1157560354500165658) (lf 16711983273) (lf 16711983273))) (node (node (lf 114908697043081) (lf 3342667) (lf 8707754993589701623822) (lf 114908697043081)) (node (lf 65424633258007) (lf 9371720694350722990108) (lf 1108015258624966764) (lf 65424633258007)) (node (lf 14027448521) (lf 9371909859828724056118) (lf 14027448521) (lf 14027448521)) (node (lf 16577896691) (lf 16778215457) (lf 16577896691) (lf 16577896691))) (node (node (lf 14698127515) (lf 3441021) (lf 111061009776666) (lf 14698127515)) (node (lf 1126003273486450842) (lf 7600842271570151194654) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1108004270019068102) (lf 9372081013107238862932) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16712130805) (lf 1126034055449444385) (lf 16712130805) (lf 16712130805))) (node (node (lf 125906229469349) (lf 6198808653873847435288) (lf 137450094542886) (lf 125906229469349)) (node (lf 1515697) (lf 9150404808059149271080) (lf 1515697) (lf 1515697)) (node (lf 14832853205) (lf 1157532865769537548) (lf 14832853205) (lf 14832853205)) (node (lf 1153061709118619838) (lf 135249057988616) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 42334217805837) (lf 3211559) (lf 6567716508253387145230) (lf 42334217805837)) (node (lf 16174686383) (lf 8043681219631762702360) (lf 7748542335944778924082) (lf 16174686383)) (node (lf 59928551710789) (lf 9150512897748741242926) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941613) (lf 11140382753) (lf 1941613) (lf 1941613))) (node (node (lf 1237015) (lf 3539285) (lf 7453223278585886048278) (lf 1237015)) (node (lf 135801968418983) (lf 7822257242551085383708) (lf 135801968418983) (lf 135801968418983)) (node (lf 133605361377491) (lf 8855364999165921312826) (lf 133605361377491) (lf 133605361377491)) (node (lf 1675407239156768820) (lf 1157540566109143108) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 10537361549) (lf 5829873768000938803216) (lf 7453232293481722200100) (lf 10537361549)) (node (lf 16980091067) (lf 7896044219945569435678) (lf 16980091067) (lf 16980091067)) (node (lf 14564384969) (lf 88521021857818) (lf 14564384969) (lf 14564384969)) (node (lf 140204713140467) (lf 78074452492296) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 12215189671) (lf 7379409281792660979736) (lf 909818391576526886) (lf 12215189671)) (node (lf 117111747322053) (lf 7896161319033439420456) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376054815) (lf 10805690382) (lf 6376054815) (lf 6376054815)) (node (lf 3227907) (lf 9076689871766028861448) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 2617319431) (lf 3244301) (lf 6567779557548658819084) (lf 2617319431)) (node (lf 6789194545579406164104) (lf 8043537104443686584344) (lf 135251876560946) (lf 6789194545579406164104)) (node (lf 14362935495) (lf 8855355984270085161004) (lf 14362935495) (lf 14362935495)) (node (lf 1777873) (lf 1157532866440626198) (lf 1777873) (lf 1777873))) (node (node (lf 43433863553039) (lf 3424565) (lf 7305658328797149446158) (lf 43433863553039)) (node (lf 133053390700723) (lf 9372062965723380514840) (lf 1107993268392411204) (lf 133053390700723)) (node (lf 8707854109071898132620) (lf 7379517383576880857140) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127590605) (lf 11945787425) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 117659959230615) (lf 3408241) (lf 801723204426416150) (lf 117659959230615)) (node (lf 8120639513) (lf 9150566931048665137180) (lf 8120639513) (lf 8120639513)) (node (lf 16443416787) (lf 8855365009061525962828) (lf 16443416787) (lf 16443416787)) (node (lf 8523817079) (lf 1157540566511796298) (lf 8523817079) (lf 8523817079))) (node (node (lf 86441664369572614550798350) (lf 6420241635954756255760) (lf 882795694300626980) (lf 86441664369572614550798350)) (node (lf 12819325087) (lf 8855364983772758523934) (lf 12819325087) (lf 12819325087)) (node (lf 67626072694811) (lf 882794046778015752) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727732084797) (lf 7231817306008113594376) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 40133852274697) (lf 3375385) (lf 107761535320076) (lf 40133852274697)) (node (lf 1062952877965025444) (lf 7822203197156533583896) (lf 137452242026566) (lf 1062952877965025444)) (node (lf 13490512009) (lf 9150395804158429397038) (lf 13490512009) (lf 13490512009)) (node (lf 15906676901) (lf 10805788698) (lf 15906676901) (lf 15906676901))) (node (node (lf 9346855575561) (lf 3260741) (lf 7231925395697705566222) (lf 9346855575561)) (node (lf 12685058213) (lf 9297870667660967264284) (lf 9224317903835385970762) (lf 12685058213)) (node (lf 936862535504150670) (lf 8043618185729653817398) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8523735087) (lf 14093918290) (lf 8523735087) (lf 8523735087))) (node (node (lf 50031738724379) (lf 3539321) (lf 7305649328194964455450) (lf 50031738724379)) (node (lf 67623924949019) (lf 9150341752166807830558) (lf 67623924949019) (lf 67623924949019)) (node (lf 65426780905495) (lf 8855392031758801862734) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144050661371822294) (lf 1157562557281550418) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 1319065) (lf 8043708236831480463376) (lf 1098968476817408036) (lf 1319065)) (node (lf 1056825) (lf 7600833269868454576168) (lf 1056825) (lf 1056825)) (node (lf 1126020317460381850) (lf 693631317086257164) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 9445872513899808129212) (lf 747672312316477448) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1171597) (lf 3490077) (lf 9076680866765797359628) (lf 1171597)) (node (lf 3288719405) (lf 8043600154838469885976) (lf 16375513198) (lf 3288719405)) (node (lf 129206509478091) (lf 7822320302841473335342) (lf 129206509478091) (lf 129206509478091)) (node (lf 16174882985) (lf 11007172644) (lf 16174882985) (lf 16174882985))) (node (node (lf 7674638256168252850312) (lf 3490125) (lf 909805197436993550) (lf 7674638256168252850312)) (node (lf 65424633159703) (lf 8043564128240474112028) (lf 65424633159703) (lf 65424633159703)) (node (lf 14027432081) (lf 9372062982216054931510) (lf 14027432081) (lf 14027432081)) (node (lf 16846348531) (lf 891810593559330866) (lf 16846348531) (lf 16846348531))) (node (node (lf 120409073901723) (lf 3359103) (lf 134150754304026) (lf 120409073901723)) (node (lf 4094124077) (lf 9297942726354516951070) (lf 4094124077) (lf 4094124077)) (node (lf 1777753) (lf 9372062999808240975958) (lf 1777753) (lf 1777753)) (node (lf 16712114361) (lf 1157562559697469558) (lf 16712114361) (lf 16712114361))) (node (node (lf 125356406538405) (lf 7379400274593406222360) (lf 7453367402570055188518) (lf 125356406538405)) (node (lf 2105521) (lf 7600896320263237877800) (lf 2105521) (lf 2105521)) (node (lf 14832804045) (lf 1157540562351046668) (lf 14832804045) (lf 14832804045)) (node (lf 1056895) (lf 9076599799773481287688) (lf 1056895) (lf 1056895)))) (node (node (node (lf 9887797121271134789636) (lf 3424553) (lf 9002686725987477143566) (lf 9887797121271134789636)) (node (lf 11879653521) (lf 9371846792941266337816) (lf 9224281861844227407922) (lf 11879653521)) (node (lf 44535388872717) (lf 9150539919346505515054) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792233005) (lf 1157532867514368038) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 47832447000599) (lf 3391835) (lf 91269531746326) (lf 47832447000599)) (node (lf 135802505322647) (lf 9150422815860589019164) (lf 135802505322647) (lf 135802505322647)) (node (lf 133055538446547) (lf 8855419042361449857082) (lf 133055538446547) (lf 133055538446547)) (node (lf 139104664576181) (lf 1157560357318737988) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14832345229) (lf 7600761199080276983824) (lf 97867541135396) (lf 14832345229)) (node (lf 12684992669) (lf 9297996769550045495326) (lf 12684992669) (lf 12684992669)) (node (lf 16711885013) (lf 141303619682337) (lf 16711885013) (lf 16711885013)) (node (lf 139105067163867) (lf 7453124191697502322696) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 89462576903014139050622984) (lf 7895918115857467949080) (lf 8707809049979369701414) (lf 89462576903014139050622984)) (node (lf 1026937276964864197) (lf 9372080988917983051816) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 778333) (lf 891801246435426318) (lf 778333) (lf 778333)) (node (lf 3293443) (lf 9003074032256896827400) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 4764852231) (lf 3211535) (lf 9002749775282748817420) (lf 4764852231)) (node (lf 59927477723149) (lf 9371702677753190219800) (lf 115461874925636) (lf 59927477723149)) (node (lf 44535120437257) (lf 9371873825534146887724) (lf 44535120437257) (lf 44535120437257)) (node (lf 1712289) (lf 1157554856673509398) (lf 1712289) (lf 1712289))) (node (node (lf 9961593105864873598982) (lf 3359035) (lf 9002758783581515202574) (lf 9961593105864873598982)) (node (lf 64324987412517) (lf 6420178592157042720796) (lf 9076707920249398837318) (lf 64324987412517)) (node (lf 61028197556295) (lf 7896107282434980642868) (lf 61028197556295) (lf 61028197556295)) (node (lf 9298240007368016167116) (lf 13153894433) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 48929945346057) (lf 3506545) (lf 9224254824853300346902) (lf 48929945346057)) (node (lf 16711622839) (lf 9372026939125384740892) (lf 16711622839) (lf 16711622839)) (node (lf 134705007206597) (lf 9371900864724097204300) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528440148023) (lf 1157559258209747018) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 7010483411371519295630) (lf 7600842263873569800208) (lf 8707755005684329529380) (lf 7010483411371519295630)) (node (lf 17114325175) (lf 8043744273325080887326) (lf 17114325175) (lf 17114325175)) (node (lf 121510733439179) (lf 1157540562082611208) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329235005) (lf 7231862342004387381256) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 79791760605864921497911300) (lf 3490073) (lf 129751768203276) (lf 79791760605864921497911300)) (node (lf 34637770711055) (lf 9297942723055982067736) (lf 134153975529546) (lf 34637770711055)) (node (lf 119310502109321) (lf 7896026214343152943150) (lf 119310502109321) (lf 119310502109321)) (node (lf 974959) (lf 1157532866709061658) (lf 974959) (lf 974959))) (node (node (lf 44531361898505) (lf 3408201) (lf 801718806379905038) (lf 44531361898505)) (node (lf 1499191) (lf 7379454319987958022172) (lf 1126010965705211978) (lf 1499191)) (node (lf 7583965263) (lf 8043681236124437119030) (lf 7583965263) (lf 7583965263)) (node (lf 13577380161132323242032) (lf 901153) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 10404369013426501156891) (lf 3219847) (lf 9224110711864247484442) (lf 10404369013426501156891)) (node (lf 138001394393267) (lf 7527046288075924013086) (lf 138001394393267) (lf 138001394393267)) (node (lf 119311441748167) (lf 9298239990318203011150) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144050111280234678) (lf 1126029660020228204) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 24741763391493) (lf 9150566924451595370512) (lf 107763280150566) (lf 24741763391493)) (node (lf 1564857) (lf 6715425583125804515368) (lf 1564857) (lf 1564857)) (node (lf 8389369947) (lf 747686058225090572) (lf 8389369947) (lf 8389369947)) (node (lf 69827243663455) (lf 97865662087176) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 1663119) (lf 3490079) (lf 1062926485256241164) (lf 1663119)) (node (lf 3288702993) (lf 7379535382582227583000) (lf 137455329034356) (lf 3288702993)) (node (lf 15772262603) (lf 7600977388355065577518) (lf 15772262603) (lf 15772262603)) (node (lf 131956697792680) (lf 1157532867380150308) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 14295670937) (lf 3162451) (lf 9224317870850037137422) (lf 14295670937)) (node (lf 101717107957911) (lf 6863008536317934354460) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728595) (lf 8043681238323460374586) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 141299190448178) (lf 16846315699) (lf 16846315699))) (node (node (lf 33537051025421) (lf 3539327) (lf 7305793443383040573466) (lf 33537051025421)) (node (lf 4094074909) (lf 6863008537417445982238) (lf 4094074909) (lf 4094074909)) (node (lf 5973385289) (lf 9372026973210245202010) (lf 5973385289) (lf 5973385289)) (node (lf 69827377979451) (lf 6124949611188743929864) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 3691323431) (lf 8043483061248158040088) (lf 7453376409769309945894) (lf 3691323431)) (node (lf 46734412161093) (lf 7822320299542938452008) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832738461) (lf 1157559254048997388) (lf 14832738461) (lf 14832738461)) (node (lf 2105599) (lf 7748515291257270468616) (lf 2105599) (lf 2105599)))) (node (node (node (lf 11611119757) (lf 3391789) (lf 7748326143371455447054) (lf 11611119757)) (node (lf 32439284441139) (lf 7896134288639582126104) (lf 1098976173398802482) (lf 32439284441139)) (node (lf 100344827939109294114897932) (lf 9298122879135705120814) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1639378441399271468) (lf 909818394999078950) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 47832446984199) (lf 3440993) (lf 97866601611286) (lf 47832446984199)) (node (lf 9076653869361651925142) (lf 8043681221830785957916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327135158341) (lf 9298239979323086733370) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028021) (lf 1157536168196784198) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 17044242358287) (lf 6346391609265000529936) (lf 115459727441956) (lf 17044242358287)) (node (lf 4228341815) (lf 7822320294045380313118) (lf 4228341815) (lf 4228341815)) (node (lf 16711884953) (lf 1157502079175065608) (lf 16711884953) (lf 16711884953)) (node (lf 140204578791643) (lf 9076437670186895654920) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 101716168335525) (lf 9297870665461944008728) (lf 1062940778907402278) (lf 101716168335525)) (node (lf 125358554316997) (lf 9297942734051098345516) (lf 125358554316997) (lf 125358554316997)) (node (lf 761945) (lf 1157554856136638478) (lf 761945) (lf 761945)) (node (lf 3416479) (lf 6051171644292049518604) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 2483101701) (lf 3383707) (lf 6051225687487578062860) (lf 2483101701)) (node (lf 101716168335497) (lf 6715371531134182948888) (lf 107764085456946) (lf 101716168335497)) (node (lf 5839118407) (lf 8043618180232095678508) (lf 5839118407) (lf 5839118407)) (node (lf 729121) (lf 1157562552718147598) (lf 729121) (lf 729121))) (node (node (lf 112711552868493) (lf 3162419) (lf 7748371179367729233934) (lf 112711552868493)) (node (lf 102816619602099) (lf 7896161310237346398232) (lf 9002920942854914785348) (lf 102816619602099)) (node (lf 130305886871693) (lf 9371927869829187059758) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127639725) (lf 91270270533670) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10256777044239291965446) (lf 3424615) (lf 129752439291926) (lf 10256777044239291965446)) (node (lf 3825655861) (lf 8855355975473992138780) (lf 3825655861) (lf 3825655861)) (node (lf 119311307530437) (lf 7896134315027861192776) (lf 119311307530437) (lf 119311307530437)) (node (lf 9298276040563618513108) (lf 1098987171535028294) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 52231030431771) (lf 8855148803294062952464) (lf 137449960325156) (lf 52231030431771)) (node (lf 4228309023) (lf 7600977379558972555294) (lf 4228309023) (lf 4228309023)) (node (lf 67626206978075) (lf 738678858701897736) (lf 67626206978075) (lf 67626206978075)) (node (lf 9372081034555501134010) (lf 7231799291609604079624) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 13745036271623) (lf 3457297) (lf 7231871351402665394188) (lf 13745036271623)) (node (lf 130304007577765) (lf 7895981166252251250712) (lf 137452107808836) (lf 130304007577765)) (node (lf 114912455614661) (lf 9150666019036560490540) (lf 114912455614661) (lf 114912455614661)) (node (lf 16242262244) (lf 1125988427595989014) (lf 16242262244) (lf 16242262244))) (node (node (lf 113811198713999) (lf 3473729) (lf 111060204470286) (lf 113811198713999)) (node (lf 12685058227) (lf 7526983236581629083676) (lf 9224434995226674561094) (lf 12685058227)) (node (lf 61029271330831) (lf 9298140896832749518900) (lf 61029271330831) (lf 61029271330831)) (node (lf 9298240007367613317292) (lf 13288611910) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10268893321) (lf 3309941) (lf 909809595483504662) (lf 10268893321)) (node (lf 16711622825) (lf 6641584558137745408030) (lf 16711622825) (lf 16711622825)) (node (lf 1761367) (lf 9371927886321861476428) (lf 1761367) (lf 1761367)) (node (lf 136905775538359) (lf 1157554860700041298) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1318945) (lf 7896026197850478526480) (lf 9076707901557701165092) (lf 1318945)) (node (lf 516157) (lf 9150666011339979096094) (lf 516157) (lf 516157)) (node (lf 138003407855771) (lf 1157559253780561928) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792886373586534460) (lf 9076536749378697986056) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 110512261177481) (lf 3277083) (lf 7231925394598193938444) (lf 110512261177481)) (node (lf 105015105872015) (lf 7896017195049270280216) (lf 134154512400466) (lf 105015105872015)) (node (lf 50033081294923) (lf 7600896323561772761134) (lf 50033081294923) (lf 50033081294923)) (node (lf 581671) (lf 1157554856941944858) (lf 581671) (lf 581671))) (node (node (lf 79724190736521) (lf 3244363) (lf 9076680867865308987406) (lf 79724190736521)) (node (lf 34638307680279) (lf 7600833263271384809500) (lf 1108000964973805650) (lf 34638307680279)) (node (lf 5436416017) (lf 8855364996966898057270) (lf 5436416017) (lf 5436416017)) (node (lf 16175177905) (lf 16509747233) (lf 16175177905) (lf 16175177905))) (node (node (lf 102815008792731) (lf 3375485) (lf 97866870046746) (lf 102815008792731)) (node (lf 1126004373065261234) (lf 6862972508620426952734) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 118211661586583) (lf 9371927890719907987540) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445950812216) (lf 137449758998638) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1315079681447600132) (lf 9372062961325334003728) (lf 11140972582) (lf 1315079681447600132)) (node (lf 1548465) (lf 7600878305864728363048) (lf 1548465) (lf 1548465)) (node (lf 8389369933) (lf 801729253753634828) (lf 8389369933) (lf 8389369933)) (node (lf 115457138711701987074490430) (lf 129751499767816) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 24740957921293) (lf 3260709) (lf 6051207674188580175886) (lf 24740957921293)) (node (lf 11879702701) (lf 7600959361861928157208) (lf 882803390882021426) (lf 11879702701)) (node (lf 44535388921925) (lf 7822347324439237607470) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906726091) (lf 1098968479837356068) (lf 15906726091) (lf 15906726091))) (node (node (lf 14228553880) (lf 3342675) (lf 90170020102166) (lf 14228553880)) (node (lf 105015642841255) (lf 7379535384781250838556) (lf 105015642841255) (lf 105015642841255)) (node (lf 185823505596499) (lf 9298077849736501100602) (lf 185823505596499) (lf 185823505596499)) (node (lf 68727597867061) (lf 909834887673495620) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10478164998020239958042) (lf 7526956208386795044880) (lf 91270471270436) (lf 10478164998020239958042)) (node (lf 12685107381) (lf 7527109338470707314718) (lf 12685107381) (lf 12685107381)) (node (lf 8120901657) (lf 9372081028500401651824) (lf 8120901657) (lf 8120901657)) (node (lf 13946306041455445753914) (lf 5534662808028219293704) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 100067236446375) (lf 6641539518842936737816) (lf 9076689888258703278118) (lf 100067236446375)) (node (lf 1459208065542299652) (lf 9371864816135868874792) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 6376087583) (lf 747686058359308302) (lf 6376087583) (lf 6376087583)) (node (lf 3187075) (lf 8707754990291166740488) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 4630814725) (lf 3260681) (lf 7231817308207136849932) (lf 4630814725)) (node (lf 11342749833) (lf 7600815246673852039192) (lf 129754318340146) (lf 11342749833)) (node (lf 117661570236615) (lf 9150485875051465343020) (lf 117661570236615) (lf 117661570236615)) (node (lf 1810641) (lf 10805755926) (lf 1810641) (lf 1810641))) (node (node (lf 17043571204103) (lf 3309875) (lf 91268994875406) (lf 17043571204103)) (node (lf 102266796671155) (lf 9150666008041444212760) (lf 9076743947946906239044) (lf 102266796671155)) (node (lf 130305886822541) (lf 9298276001523035996206) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091597) (lf 1157560355305472038) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 118209782210711) (lf 3342701) (lf 137449020801046) (lf 118209782210711)) (node (lf 8120639541) (lf 8043735265026314502172) (lf 8120639541) (lf 8120639541)) (node (lf 14832804051) (lf 9372026963314640552008) (lf 14832804051) (lf 14832804051)) (node (lf 9298262528114529304756) (lf 1126008769299300422) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 52231030431759) (lf 6346436645261274316816) (lf 9076599815166644076580) (lf 52231030431759)) (node (lf 8523341855) (lf 9371864810638310735902) (lf 8523341855) (lf 8523341855)) (node (lf 67626341195803) (lf 10805641224) (lf 67626341195803) (lf 67626341195803)) (node (lf 9372076526007534436538) (lf 9224047651573859532808) (lf 9372076526007534436538) (lf 9372076526007534436538)))) (node (node (node (lf 22541129293829) (lf 3211543) (lf 9002758782482003574796) (lf 22541129293829)) (node (lf 130303739076749) (lf 7379481339386699038744) (lf 13288456262) (lf 130303739076749)) (node (lf 14027399367) (lf 9372080991117006307372) (lf 14027399367) (lf 14027399367)) (node (lf 1876133) (lf 747686059164614682) (lf 1876133) (lf 1876133))) (node (node (lf 113811198828687) (lf 3178821) (lf 134149948997646) (lf 113811198828687)) (node (lf 16443154611) (lf 8043492070646436053020) (lf 9224471024023693590598) (lf 16443154611)) (node (lf 113813078204559) (lf 9372062981116543303732) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826572574767) (lf 17248632906) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1269787) (lf 3449251) (lf 9076897045045469675542) (lf 1269787)) (node (lf 67624059232283) (lf 7527028273677414498334) (lf 67624059232283) (lf 67624059232283)) (node (lf 47834326425623) (lf 9298276018015710412876) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204310421719) (lf 1108000967859552338) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 270353) (lf 7600977371862391160848) (lf 9076743930354720194596) (lf 270353)) (node (lf 499761) (lf 9372062969021915398174) (lf 499761) (lf 499761)) (node (lf 1126020867820241050) (lf 1157503178955145228) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 139104664527069) (lf 7231871349203642138632) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 109962438246537) (lf 3391773) (lf 7453367388276404027404) (lf 109962438246537)) (node (lf 104465417232526) (lf 7600878297068635340824) (lf 134156257230956) (lf 104465417232526)) (node (lf 181425459003467) (lf 9371783754641110941742) (lf 181425459003467) (lf 181425459003467)) (node (lf 15369576617) (lf 1157562553523453978) (lf 15369576617) (lf 15369576617))) (node (node (lf 114910844559497) (lf 3375437) (lf 891790798927478798) (lf 114910844559497)) (node (lf 34638307581975) (lf 6862972507520915324956) (lf 1108019656671527022) (lf 34638307581975)) (node (lf 16174948559) (lf 9298140897932261146678) (lf 16174948559) (lf 16174948559)) (node (lf 16846332147) (lf 16778535034) (lf 16846332147) (lf 16846332147))) (node (node (lf 120409073885339) (lf 3473789) (lf 115459056353306) (lf 120409073885339)) (node (lf 1126004372998078618) (lf 8043564129339985739806) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 972895731106496662) (lf 9298140915524447191126) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 16712130777) (lf 1126034055919255668) (lf 16712130777) (lf 16712130777))) (node (node (lf 125906229502117) (lf 6346382606463792283672) (lf 7231925408891845099558) (lf 125906229502117)) (node (lf 1515681) (lf 9371765736944066543656) (lf 1515681) (lf 1515681)) (node (lf 14832853197) (lf 891801246301208588) (lf 14832853197) (lf 14832853197)) (node (lf 140754603163838) (lf 137448081276936) (lf 140754603163838) (lf 140754603163838)))) (node (node (node (lf 9887652997286160605188) (lf 3260711) (lf 7231799294908138962958) (lf 9887652997286160605188)) (node (lf 11879686313) (lf 8855337958876459368472) (lf 8707773027779420438578) (lf 11879686313)) (node (lf 42336231399437) (lf 9298086850338686091310) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930637) (lf 11141390374) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 17044108140551) (lf 3359063) (lf 7748371183765775745046) (lf 17044108140551)) (node (lf 135801968418967) (lf 7896044218846057807900) (lf 135801968418967) (lf 135801968418967)) (node (lf 119861130461395) (lf 9298086856935755857978) (lf 119861130461395) (lf 119861130461395)) (node (lf 1675405039931916340) (lf 1157554859760517188) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 12684861595) (lf 6198808649475800924176) (lf 7748380198661611896868) (lf 12684861595)) (node (lf 12685058221) (lf 8043618172535514284062) (lf 12685058221) (lf 12685058221)) (node (lf 16711885015) (lf 141301337702433) (lf 16711885015) (lf 16711885015)) (node (lf 140204713140459) (lf 6567680476157833232392) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 12215238823) (lf 7526983234382605828120) (lf 9002920926362240368678) (lf 12215238823)) (node (lf 125907840344261) (lf 8043744278822639026216) (lf 125907840344261) (lf 125907840344261)) (node (lf 8523604047) (lf 17248141326) (lf 8523604047) (lf 8523604047)) (node (lf 3252619) (lf 9224263824355973709832) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 4764803079) (lf 3293453) (lf 7231862344203410636812) (lf 4764803079)) (node (lf 1417261) (lf 8855193843688383250456) (lf 137450899849266) (lf 1417261)) (node (lf 14362984647) (lf 9371864818334892130348) (lf 14362984647) (lf 14362984647)) (node (lf 2105561) (lf 909815645481811990) (lf 2105561) (lf 2105561))) (node (node (lf 43433863667727) (lf 3359031) (lf 7453232281387094294542) (lf 43433863667727)) (node (lf 1482805) (lf 9372080980121890029592) (lf 1126007667170328644) (lf 1482805)) (node (lf 8707854109071898083468) (lf 9371765743541136310324) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127590573) (lf 11946696754) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 963870386419859607) (lf 3441009) (lf 7748515298953851863062) (lf 963870386419859607)) (node (lf 12416639157) (lf 9298140883638609985564) (lf 12416639157) (lf 12416639157)) (node (lf 134704738771141) (lf 9298086866831360507980) (lf 134704738771141) (lf 134704738771141)) (node (lf 69827109511255) (lf 1157554860163170378) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 86441664369572614550765582) (lf 7600833256674315042832) (lf 9002893903664964468772) (lf 86441664369572614550765582)) (node (lf 17114325179) (lf 9298086841542593069086) (lf 17114325179) (lf 17114325179)) (node (lf 67626072629275) (lf 1157532865501102088) (lf 67626072629275) (lf 67626072629275)) (node (lf 68727731888189) (lf 693629116787933192) (lf 68727731888189) (lf 68727731888189)))) (node (node (node (lf 40134926082057) (lf 3408153) (lf 108861046964236) (lf 40134926082057)) (node (lf 1062952877965025420) (lf 7895990173451506008088) (lf 115462277578826) (lf 1062952877965025420)) (node (lf 14027399365) (lf 9371756733043346669614) (lf 14027399365) (lf 14027399365)) (node (lf 16443547845) (lf 17248239642) (lf 16443547845) (lf 16443547845))) (node (node (lf 26939175854093) (lf 3293509) (lf 7305712371992677990414) (lf 26939175854093)) (node (lf 16443220149) (lf 9371657643955939688476) (lf 9224434997425697816650) (lf 16443220149)) (node (lf 114363102478478) (lf 9371783759039157452854) (lf 114363102478478) (lf 114363102478478)) (node (lf 69826438094895) (lf 17248698450) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 50031738740763) (lf 3162491) (lf 7453223280784909303834) (lf 50031738740763)) (node (lf 11585104751533025091634) (lf 9297915704756752678942) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 103367511432038939215151174) (lf 9298140911126400680014) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1144050661371822262) (lf 141303082762348) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 1319057) (lf 8855364976076177129488) (lf 1107975676206366756) (lf 1319057)) (node (lf 1056817) (lf 6641611585233067819048) (lf 1056817) (lf 1056817)) (node (lf 1810525) (lf 1157509776025010188) (lf 1810525) (lf 1810525)) (node (lf 9445872510601273245884) (lf 9002758780282980319240) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1269901) (lf 3522845) (lf 7453376395475658784780) (lf 1269901)) (node (lf 3288719377) (lf 9150404799263056248856) (lf 16509747310) (lf 3288719377)) (node (lf 13893214411) (lf 7896107279136445759534) (lf 13893214411) (lf 13893214411)) (node (lf 16711753897) (lf 17248321572) (lf 16711753897) (lf 16711753897))) (node (node (lf 7674638256168252833928) (lf 3359055) (lf 9002920913168100835342) (lf 7674638256168252833928)) (node (lf 93694038668630720082395158) (lf 8855220867485170778140) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16174948553) (lf 9372080996614564446262) (lf 16174948553) (lf 16174948553)) (node (lf 16577880275) (lf 1157536166854606898) (lf 16577880275) (lf 16577880275))) (node (node (lf 14698373275) (lf 3383707) (lf 135250265948186) (lf 14698373275)) (node (lf 4094124061) (lf 6862999530218191224862) (lf 4094124061) (lf 4094124061)) (node (lf 5973401685) (lf 9372081014206750490710) (lf 5973401685) (lf 5973401685)) (node (lf 9445854497302812229816) (lf 5239505895649074839560) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 125356406571173) (lf 7526974227183351070744) (lf 7748515307749944885286) (lf 125356406571173)) (node (lf 2105505) (lf 8043618178033072422952) (lf 2105505) (lf 2105505)) (node (lf 16980353237) (lf 1157554856002420748) (lf 16980353237) (lf 16980353237)) (node (lf 1056893) (lf 9224173752363426136072) (lf 1056893) (lf 1056893)))) (node (node (node (lf 10537279629) (lf 3457321) (lf 9076473702282449567758) (lf 10537279629)) (node (lf 16174686377) (lf 7600977376260437671960) (lf 945853785665323058) (lf 16174686377)) (node (lf 59928551661581) (lf 9298113871936450363438) (lf 59928551661581) (lf 59928551661581)) (node (lf 1639378441600868396) (lf 891803990382395425) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 30238650327047) (lf 3318163) (lf 7231871356900223533078) (lf 30238650327047)) (node (lf 135801968320663) (lf 9297996768450533867548) (lf 135801968320663) (lf 135801968320663)) (node (lf 1744981) (lf 9150566947541339553850) (lf 1744981) (lf 1744981)) (node (lf 134706483601589) (lf 1126007669787672644) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14832607389) (lf 8043483056850111528976) (lf 107763145932836) (lf 14832607389)) (node (lf 16980091053) (lf 9371783745845017919518) (lf 16980091053) (lf 16980091053)) (node (lf 14564368537) (lf 134151224172660) (lf 14564368537) (lf 14564368537)) (node (lf 139105067163835) (lf 8707502788712033533960) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 10920724719606218145800) (lf 8043492068447412797464) (lf 945847188595556390) (lf 10920724719606218145800)) (node (lf 116561924391109) (lf 7527055302971760164908) (lf 116561924391109) (lf 116561924391109)) (node (lf 778329) (lf 1157536164438687758) (lf 778329) (lf 778329)) (node (lf 3318163) (lf 9076861008551869251592) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 2617434119) (lf 3244303) (lf 9076536751577721241612) (lf 2617434119)) (node (lf 11068316686594672459788) (lf 6420241640352802766872) (lf 129755526299716) (lf 11068316686594672459788)) (node (lf 48933166948361) (lf 9371900847131911159852) (lf 48933166948361) (lf 48933166948361)) (node (lf 1153042465383121056) (lf 141297311399958) (lf 1153042465383121056) (lf 1153042465383121056))) (node (node (lf 10671497359) (lf 3350935) (lf 9224119712466432475150) (lf 10671497359)) (node (lf 11363464596172608782372) (lf 6641539521041959993372) (lf 9224281872839343685702) (lf 11363464596172608782372)) (node (lf 43435743043599) (lf 8043681235024925491252) (lf 43435743043599) (lf 43435743043599)) (node (lf 9298240007368016167084) (lf 13154656324) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10330428900450345598984) (lf 3539313) (lf 7453376400973216923670) (lf 10330428900450345598984)) (node (lf 12416622761) (lf 9372062967922403770396) (lf 12416622761) (lf 12416622761)) (node (lf 14832804037) (lf 8855401037858544992332) (lf 14832804037) (lf 14832804037)) (node (lf 8523800631) (lf 1107996569813041226) (lf 8523800631) (lf 8523800631))) (node (node (lf 720663361889681550) (lf 8043564121643404345360) (lf 9002902910864219226148) (lf 720663361889681550)) (node (lf 12819226783) (lf 8855419026968287068190) (lf 12819226783) (lf 12819226783)) (node (lf 138003542139091) (lf 1157554855733985288) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672658419804) (lf 7305649318299359805448) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 79791760605869319544422404) (lf 3522841) (lf 9396142092) (lf 79791760605869319544422404)) (node (lf 61026049777679) (lf 9371729699350954491928) (lf 135253487173706) (lf 61026049777679)) (node (lf 13490495625) (lf 8855256906177794457646) (lf 13490495625) (lf 13490495625)) (node (lf 909383) (lf 1157533966220705818) (lf 909383) (lf 909383))) (node (node (lf 44531361882121) (lf 3457353) (lf 7305793436785970806798) (lf 44531361882121)) (node (lf 31339772796951) (lf 8043537106642709839900) (lf 9076897073632771997770) (lf 31339772796951)) (node (lf 5436465169) (lf 9150485880549023481910) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991998988336) (lf 1319022) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10404369013426501156891) (lf 3244411) (lf 91269800181786) (lf 10404369013426501156891)) (node (lf 105015911276699) (lf 7600833264370896437278) (lf 105015911276699) (lf 105015911276699)) (node (lf 119311441748119) (lf 9372026966613175435342) (lf 119311441748119) (lf 119311441748119)) (node (lf 2039929) (lf 1157562559026380908) (lf 2039929) (lf 2039929))) (node (node (lf 10773132750418941878276) (lf 9298140877041540218896) (lf 108862791794726) (lf 10773132750418941878276)) (node (lf 1564849) (lf 7379508369780556333096) (lf 1564849) (lf 1564849)) (node (lf 6241869853) (lf 1157516373094875148) (lf 6241869853) (lf 6241869853)) (node (lf 69827243663423) (lf 107761266884616) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 1663131) (lf 3522847) (lf 9076861010750892507148) (lf 1663131)) (node (lf 7583703085) (lf 7600896311467144855576) (lf 137455463252086) (lf 7583703085)) (node (lf 14698537163) (lf 8043699246124900122670) (lf 14698537163) (lf 14698537163)) (node (lf 136354744303784) (lf 909817295487451172) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 14295670941) (lf 3195219) (lf 1062927584767868942) (lf 14295670941)) (node (lf 135802102669491) (lf 7379517370382741323804) (lf 135802102669491) (lf 135802102669491)) (node (lf 50033618231379) (lf 9150485882748046737466) (lf 50033618231379) (lf 50033618231379)) (node (lf 16309182643) (lf 1157559256599134258) (lf 16309182643) (lf 16309182643))) (node (node (lf 51129237069837) (lf 5756068777307456864272) (lf 7748515301152875118618) (lf 51129237069837)) (node (lf 8389107765) (lf 7379517371482252951582) (lf 8389107765) (lf 8389107765)) (node (lf 8120901717) (lf 9372063002007264231514) (lf 8120901717) (lf 8120901717)) (node (lf 68727731871803) (lf 76974940848136) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 30239724199943) (lf 9297861658262689251352) (lf 7748524314949199642662) (lf 30239724199943)) (node (lf 42336097181701) (lf 7896107275837910876200) (lf 42336097181701) (lf 42336097181701)) (node (lf 16980353181) (lf 1107974028415385612) (lf 16980353181) (lf 16980353181)) (node (lf 2105597) (lf 882780301137838088) (lf 2105597) (lf 2105597)))) (node (node (node (lf 13758603405) (lf 3440941) (lf 90169483231246) (lf 13758603405)) (node (lf 1378133375436881971) (lf 8043708241229526974488) (lf 1125997771565678642) (lf 1378133375436881971)) (node (lf 114912724082885) (lf 9371909855430677545006) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104396091627) (lf 1157536166049300518) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10256632915856673923078) (lf 3473761) (lf 107762206408726) (lf 10256632915856673923078)) (node (lf 9076626847213796245654) (lf 9150485866255372320796) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12544200349672429731908) (lf 9372026955618059157562) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 136905641074869) (lf 945864784204152902) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 34636696870935) (lf 6862900443329807499280) (lf 129753378816036) (lf 34636696870935)) (node (lf 4228341807) (lf 7896107270340352737310) (lf 4228341807) (lf 4228341807)) (node (lf 1794139) (lf 725157614459142152) (lf 1794139) (lf 1794139)) (node (lf 140204578791611) (lf 6051207670890045292552) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 92919941079177) (lf 9371657641756916432920) (lf 9003074048749571244070) (lf 92919941079177)) (node (lf 1630279) (lf 9371729710346070769708) (lf 1630279) (lf 1630279)) (node (lf 761937) (lf 88520216395790) (lf 761937) (lf 761937)) (node (lf 3449251) (lf 78074720927756) (lf 3449251) (lf 3449251)))))))
set_option maxRecDepth 524288 in
private def p40872 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbc016886f05aa02cc0048007127612a40458677082610ac2cc44a9895217ec90c4677a2f208bc91645fb895216669128545243912a62479243269e4942167c5e90bc6126429b836506ba0ec42df81350afe00bc016817d10de0b3c16a8161017a06bc00085fb1212242c3f387ef105a24dc49181010a4e190432386ed0952164c20b86770da648c2254c5e30952235c46c88db100e1ff440088f911ea256430587c70a521d942cc45fb8a6e0d941d885e9000e00140d780bb005e00b40be886f1d3217ec223867c8cf719dc36986dd24b919de27a92448bf7001c00281af017600bc016886f1d3202f40048641127d14de2f485bf000e00140d780bb005e00b40be886f1d320b3c160816126b2112c0b58807109e214c46b88ef0ffa200445188d3268e1f6c30285fb005e00b40be886f05aa002400380010cf6027440d881f0fce1fbc48488310202191c33b85370b264d4a33dc7db0c0a17ec017802d02fa21bc16a80bd001200140038499103a4cfc3f389090cf64d4c24f8593094624ec7648eb50a8a3a9a99fc86f05aa000441681010c82191c29b85930951207622384788bd3001c00281af017600bc016817d10de3a640b080bd001200042f4809d103620743f387eb1212210c462814308a20d5c320933f26a701649a9935b855645ea2f4c499005a05f400085e906ae050c42187eb105e040429386410c8e24ee20b922e8bd3001c00281af017600bc016817d10de3a6416782c102c202f4004800126b2112c403889d11ae25549af893b0286210c42387eb0fe620bc46481010bd2190432384a9089e172423e816b11a6246c429493b800a06bc05d802f005a21bc225880712aa227416082cf26b209ec19583370c82126443782cf05aa0af400093610ec624ec3f5882f0202149c323935aa6c7119422753618faa17bc3e3535f90de0b3c160935f028621043f389090c824d5433b535f90de0b3c13d83370c8221bc16782c105aa00049aa867712121f9c416893702021d8c2f4935d8faa1f1a225c84d1142112a9adc417052a1b6491953598fae172c1dc816b11464d5e4a5884ea6ab1f6c36093318772246448d88a69d330d8410f887d11021ff440088a310a6112e998934682c305f401680bb017a06bc0048005000e00042258161047e025474c82c901fe20b441787e70fd6242444488c5050a0a041968135052e114499f935380b245ec90d92390c764d4611781d6a67f4cfc99ac7d70fb619da74cc02d035e02cc0048e9906ae4cd49a5857f0b2619149039215241a4d3e36b934d8a2613ca9a5c143108e1fcc4648450a66b01649054e99800e00240ad93351d32001400081e101fe20b441787e70fd624244628647267e1134232920722ea482431d934988560fe299fc93f0b9605ac42788530ffa200448a88d30d8211e433c493f8cfa19dc2e484790d822344467c94b1229231e4708601925224fa0b0c17d0896056c016802f01660024003886f05923a64300835706ba0d940b088c70286233c99ad3350116481c247920ea66b45d4117920e919f001c017802d10de0b2474c82d5017a06bc00480010c82191c467809d1036207c3f387ef12122484418867702021ae42f086ed240e45d431d9334919f002400280010932178c9a48527020220b43f389090cfa111c23c84a9267e233a9a4d207241210ac2075335a40e485490492130e9a4c4a463c02f005a21bc164800110861fac40e882f013a040424c84070a4e105c9044601805e00b40be886f05aa0b2405d81af000a00049a388a11146201c3fe88ef109e05ac2fa85fd0b7e17142e4864700b2482c22788c5118e1fac3f7882f11c24cd4080444b82b600b401780bb035e02cc0048005000e000410b83610116087c232805910fa22043fe88011146214c0b586010b7e4d1c07f886f105e02543f58889118a112c8bd921b241618ec140829703ad4d1e16082cf07714d1631c8626a6871b6431346ed8dda1bc42ac84df0c1614dc47c934192ae23ba99fc95711ad239647286f10fee249a99ec93912114cde3179336a67718ec99cc2ab03ad4cde15c81d6a66b139429b5333912622543fe87ff114621441dc93318c0205aa437c00103c603fc4378833922220ca997c23f1bdd4cb63f187df0fba324c646866f18c94cae1ea83c304954ca630d83d707aa021c06952f9a5f211423f6c7ed00051fd600187f70fe94c9e0be8143013a210c49e881ca64b151c08c5323927a237a435c929118d1fee3fd886aa6231f8c3ef9310a64312141fe531fa5d6237296fc00325be071a663c6b70d5e331a98ec6e70dca4c6e1419319a61a139298bc8f711c94c5648888e2a62710ac32c531189061a72987c4e7050a4c3647288f7111d4c2e7a584fd1de94c261659304a60f24f44444f0d9e8a1274786530585923892981c887260324e443052ff853a0a0a409c93910254bf63f087df0a2a1c1a446c91111194bee22792f98006231c97bc9290fd94bd63908c90a5cb1f843ef82ad0e112ff63f187df25ca2ff2979d2ed07cd4bc647b88caa5df11b422752ed91864bae49c88aea5d31f843ee85450e694b9e1f68490a5cb1f8c3ef86730cea322a5fecbfd0cde2fea971c1c525c3000c96fc86112721f9296ec6411d814b6e31292d98a8e13d296bc6450c823d1296ac6730cea356a436c93d10d9) (ReplayFast.packedGroup 6 0xaec31887070d0e189a5afcee711b6038c07089e106de09bc15d82350c52148c31386652335236e0da89230c2e15dc2bd80e9165a0ac61b7826f07b1079e160816102b605f409780ed006200b401780b3011a002401281e70116016446d8e5f056218d40eb48db82b602cc02c808b02b605f409780ed011a17a45af813511b63a6449f80e313da0fb48de820113c124fe06e89230ae213c4306857b0b5a2e0246dc12f1dce236c2f4812f127e038c4f683ed040246f249fc1cd056a06d44918eb50c2e24fa773c1b103392d7e07685e9056a05f4097808d0bf63a6446d80ed0bd20ad40e682011dcd23661df80ed01ba248c2b884f10c1a15ec2d683fb16fe2d945be8b810722137c46c8b5f24ca0b349474ee79d6a038c4f589ed0baa0d3426983ed09223b2633286269d6b0374491857109e218342bd85ad07f62dfc5be8b8109be475a74cc3c1011a067a516ca5f012a28b22fdc3450bf606744f5893716c92f4e595832513d52d2e42a83b9100622a22fdc1b1036a27aa0f3c1e7088a089411582c102c2056c0be8031005a00bc0468009004a02042fd82b101c20c9418d81d50c7607b48de45fb81da04bc0ad85fb026a17a40e481cf17a63a648de8b4b03d93a661fe851f01ba144c2d68a149cbf0ef41e782b1033a038407483250baa0754596863b09a612425f2ca1b126e2f925e9cbd3033a0f644f0861712452f4e0d881b513c1242674d8e9707b120767378e7107b1079e112822b02c2056c0be80ed006200b4017802500b2470440e81e703fa07b20f3c81d0bd224240e481e7073e236a40ec81d0bd224240e48b4b8736236a484cead1d5e0f6246cc73d03de0e8412745fb91b217ec1de83cf056206740708325165523661a288d9077a17a40e488db965a24dc4f0481d85620c6c07047f387220d1222ac4550c4d17ee2f481c9141224dc5e845e981c217a40744337969224dc4f242c1866e056c0be80ed005a001c01280010582188c36c86dd0dbe17ec8dc91b10a62040427387c7a64620ba2fdc2ab01c203a40ea83250bd10b0619b816102b605f4016808d0002236c16087c7012a17ea3e3c12f01da00b401780b3000e00043f982bd01fe20bc3f58843118a050c1958293103a0c5c1b791671caa395c173819d0f8e0f623f9c12f005e02cc14a8291065623640a188470fe6232440e8367000e1f1c8c38e551cae0d0415283d8903b4d8c04547c784ce09bc59242c1866e05f4016800105820af407f882f0fd6210c0a1832b0a6f0aac149433782c2056c0768007004a0cdc2c985370c461b7436f91b123f60aac0ea80e101d207f42f4c577124514de19b85930a6e08ec09a857f02c2056c0be812f01da00b40468009000e00943e385e91cb645a48c984f30a1207bc16d82e712460674070828713d517a600385e88f8f05f40ad81610afe14dc04a83370b2603b401680b30012001c012800105820af407f882f0fd623143e3881d01161194226481d8c76009404083fd07f215cc40e82db12461d9615580e0866f14dc11d816102b603b4003802511b61b7402c91f31e4646a43b291f31e4607a415581fd066d236e0b0815b01da0024003802500b2236c8bd82c1267218ec77391d50ecb0aac3b2433781c20cdc07448db800e242446d493b8c66189a47ac6dd0c4d14de0ad80ed000e009447a85931276188c36e86df1e6614dc8d8493b91ea164c09a857f02c2056c0be812f01da00b4017808d0012001c012800112760af407f88310fde207c04e84470f8e20742f4863b267202045a5828703922f4a5a5c29303aa23640f28b4a927723d42c9857f02c2056c0768009000e0094160893a927f07ec1ec493b8bd21f1a49bc1b50af604b2491c1b5025923d602c8161025e001c49188f50c461b748f991a903de0aac0eb828f04560e4c1a54923800e24248bd80092676486a484d1c11d5a45ec75782db05ce08ac11283d891eb0164003935b0521236e14a829106ce0b048b691a91cc2397c1a082a507b2099c13781e691b306c41ca819c91af24f4462481da69a470a3e3ce9f237a489c8bb86dd05560a443b2c0e901c20b6c19b476389ca1bb6227867b90d6238233bc1430ed22124225c8f712850586225816102fa00bc016800520660b24437823f207d112e0b0864502b603b40028007004a112a2fdc4512696231419587eb052a20bc15e80fe8a6f0aac07480e103aa15dc192812c89530d949ac444b9b86410c80986d905560a4407480e105be0cde2bb812c859f24a440f42c185560a420b0c02d02fa191405d81af02c20b3c11f823d012a12a429b8337000a00049a5845106ae231446487eb0fe620bc4a0810101fe0b042259359100e1d8c4aa87d50bd61f1a19bc27b005a06bc19b84508a5314ac294860a866f001400088c511921fac3f9882f108e0cda29bc57f0b26165c29b45e9a69a45f229bc6450c8e002429b9227244a486490e86dd0b33151427a45378a6e492c9a7925e8a6f1b749a69244866f050c07f8357066e112c4ab889c8953016491d42cf8a6e0d941ae83b10bd216fc2bf8007000a06bc05d802f005a05f44378e9905aa058405e800900020b3c04e881b103e1f9c3f78909124220c408085270bc2190432386ed0952164c2cb867a895324fc9a942cf8bd215fc0be816102b600240038499059e4d4c251849f0b26)) (q (ReplayFast.packedGroup 6 0x1ff445183b907060e2409c80ff26eb210c9b9c93d105d4d4e3e987dd0fbe1f844ff89fd13f60e349a7c35f061e466e3738532970b04bc076808d16f306c40cf4b3b945e02545334a3f83de08524ecc7190e422a2a14fd1b10b2646a213ec07f07f9079e1a9830704fa0ee40f3829e93a3252c449493f947e025454248d994560254527474593a202544ec45b381da02340da89230aaa183430b85770af615f42b8819f165a2dfc5be8b83154a1f6406c8b590dd20c3c0b0819d0b82170c5bc8b8506f20f640bc837b01122cec1ad853385460ee40f3c8931296228a0cec7d90a0a23a43fe88fb1256182c299874682c309bc59d835b054622543ff887f043d03ae0be812f01da00b401780bb035e0234002800703ce1d640758305077a0f14773816113c20c7c18c89e713d223641a58bd282c30f141de8325127e0d2c59540eb83ce05840be80ed006200b401780bd035e00240028007004a06743a289e10b6603aa80ac33513d503ae4f6875902b600240028007202a03ac80b919b01c503ae075875902b60aac071919b208e409c19a89eb1cbf0e441c981ee81d70f0c1dd875902b603ac72f919b26a54056002800726ce4d3c1538367056a27ac19a9014a6e3139459bc14311c2211649488448b67009401680ed033a05f40188007000a00240d780bd005e079c3a289ed13c216cc9b383bb07862cdc3ac815b01c645dc8cdc3c30776147c291919b0f660d944fe4b378eb2056c09781c90556278c1a6836113d6038c8cd88da8b670094016819d006200bc0ad80b3011a002400380e1166e16cc153836713d60cd48ba45b38eb2056c07185b322ed465e72e8e5b07b116ce09785130a3e01641a585b313d604d44fb4b3793da27840ad81c9011604bc15a82ab01c617ec1f688db866a481a3a2c75902b603b449185550c1a185c2bb857b0afa15c446d80e9165a2dfc5be8b83077617143ec8b372042465c371850511d21ff447d892b0c1614cc3a251978f66465c3728b84a04318b41fd4b3796fa1d640e682b907f61ecc5c286e52445079e0be812f01da00c4016802f017606bc0468009000a001c0f39021077a3b9c59b4e5f93ce0d740ad9027233603aa59bc15b1cbe0f441e683c502b60c841928329165a2cd4593835d01d24dbc0e88b23202e147c1f68523165e40742e486e702d62cdc42987b7100219b44408222a6df08cc0ea936d8c6a08da9b4c55f0a094d4e1009016a337147c1f6852313de17240b588531002234c23e866d0f6e27f4337902b8caa27e2810c025000e001400481af017a00bc016803102c2079c076819d26a60eec0ad817d233627844f6936901c24084815536b8cca1a92815c15b01c2038c8159017268f148c15d502b839a0804815503186c2147c1f689ef0b9205ac42988011102088c33686750f6e27f2815c9e3204e40c41f6865513de27e4339934720554086155902126ca40429b4c02d004a03b40ce817d005e001c0028009035e02f401881e702c24d4c8cd89e102b64da40e490172042404407193650a464cea9b4c025005a03b40ce817d000e001400481af017a00bc01881e702c24d4c8cd936782b6038246bc8d7105d4d961a082e70dba0a528cdc15b01da248c2aa85770af615f42b880e9165a2dfc5be8b830b8a1f649b18b3b06c2466a9b1c3bf0776072480b823907f61a641fb535382fa4d4a9afc65713f54d6e4fe86e713f54d4e0ad88db13c24d4c07053598402409a9a9d34f056a404a9a7cdc52046370c1ec81fb20254d1e33286a0a67f09bc1b781c91b7636e41ec533384de0dbc0e4823291b7056c076892311b615542bb857b0afa15c459d8b7f16fa2e0c1b085c50fb2466e0b5884f10a21ff43ff88fb11d614a427f48d986ba236275ac3ed0a493a660da89230c2e0f62275c16b05462144497889485831b54313419d825e02340d88e990339079e160817d025e03b4016802f017606bc0468005000e079c18283bd078a3b9c1a28bd306ae24fc4f0831f0632279c46c89e883cf079c160816102b605f409780ed006200b401780bb035e02cc0468009000a001c01284eb07760f0475a8e9913c2466c4f6477b8ef616c28cdc0e301c21bdc2b9933b0576022c2ea83ed0a4a080436d91da9d3304bc74c4eb58c46056c491860d0c2a15dc2bd819f01d22cb45be83fb0b8a466c0458b3b00b20d8475a519b83924cec367919a89d7056c09780ed1dce4ccc4f089ed01c6038437b85732676022c2ea83ed0a4a1b5c36d84eb0cae0bf494c89f513f61c744f4533b83920dbc15d53338c46056c49188db0c1a18542bb857b01162cec5be83fb00b20d842e28eb5892205ac33688550446200c44141e78582056c0be812f01da00b401780bb035e0234002800703ce0ef41e28ee7068a2f4c49f8e5f93c22d7e18f80e0927f0d5c1828321064a0c6c5938b2911b309f41be9333053d079e0f382c102b605f40768031005a00bc059808d0012001c0128b5f0116016472f83bb1d6a0f041df83bb02b604bc07689230aee15ec0cf80e9165a24fc15d8215026a18ac46c4e5f82b604bc7738e5f01c627b42ea83ed09a6466c99cc491264719948dcc6290c4d397e0978ee702b6248c2bb857b01d224fc09a85fb06ce2d925afc12f011a2d7c1dd83bf046a397c75ac0e301c20aec29191769cbf248c2bb857d01d2) (q (ReplayFast.packedGroup 6 0x103439d493f899a0024002805700be12cc21581ef20aa191481348d9835e236459d893f145a1d143ea835702c6213c3fe88a307720c2c32b8a81012a28ea57fcaff14e9327e21484b2993706c4076808d0349303e1028300981b0c04605c6d90525300e0e683fc970b4df44264a258daa1cd250fca1f012a28925a5c7d50fb22a52597c80512092c060a480e095ff1f5456f4afb83ca0be256fca4b14861c8452e4149836203ac0768031005e02ec05e81af011a00240028007004a05241de81a4958707b4124482fa60e20ba3b9c7ff12590a2e0b2821f8c16213c4a588fa829306c407689230aaa183430b85770af615f42b8819f034a0dec1ca839b073e0e8c10f814901b21dcc3bc828b0faa1f64688428b958616e41458c9d03ce32ea561cc9f03ce32f23bccd0b193632e43ec81e68ee7337c3ec8cd919b6337423cc5b90515087e1bd821f17a22f8c5e28abd06ae1f6418583b19696058a10fc0e906f60ec456f8b0115f62bfc573871d0faa0c2c23c81c915860d541dc821f11461dc64a5887c88f3408439d919887630efc1d88163109e214442987fd0ffe200447d88eb110228fc0e484790b8a13fc10f8c0d181e1f642944479843e302a1d8c3bf07760eb41ab836506c2336466d8cdf19c2300c2e2819d03921b8c10a82bb26ca1eca145c5e1271903ae0d780bd017600bc016817d01d60a2c04680ed025e0ef477383b113c20c9c4fd8001000e0c7c4f3831913d21f64390813910861fac41781010ab22f4c4e583d1078a0c1423c82d30dc61ba437389f313fa17643d9877305220d12390c37d03cd11e60d780bd017600bc016817d01d60a2c04680ed025e0ef477383b113c20c7c4f389cb079e0f141ad835f13c627f42ef938087630f14182812f0012001c0008321064a0c6c1948a9916522c9c59a80db16621ba42af82d306b60d4c59181390a06210c59787eb0b8220bc0ce810085a71f6415188930ffa228c49583b905a61d1a145c47905160eec0be802d004a001c0028009035e02f405d802f006204bc07585b3170a272c0d989ed13c2037c4f9872113c61dc44f7877906c60ec44fe85df02f11de62fd902a87631dc40128007000a00240168031035e02f405d802f025e05f407585b3170a272c4f0828b077611e4390805902ea037c4f989ef0b82278c00083b106aa0d8c4f5813913fa0e5c42189ff0fd620bc08085eb271a27dc3bc85b08ee305f40168025000e001400481af017a02ec0178031025e03ac2d98b8513960a2c1dd81b30ee11c8606f817d13da04bc0e4864f0a060ff403e90168a0706cc2ee808902f111e60128007000a00240d780bd017600bc0168031025e05f407585b3170a27b4076828b13ce407419b809513e20f0c1dd89cb0366278423c89e306b619544fc937b02f217642ee89f30bf627ba23cc28b077605f40168025000e001400481af017a02ec0178031025e03ac2d98b85139606cc9c189f3270e05e42db85d30bba177c4fb89ef13fa1c843eb86eb270a1d7c3d1894d129e1ffc40088eb11a6140c2c98478a70f05f40168b85004a001c0028009035e02f405d802f006204bc07585b3270627cc4f680ed0516407419b809513e213341e189cb036600040ba808913de1704390938506564e1c4ff83a50faa0af407f882f0fd6210c09d85e5271a27d42b6861ea71b155c26f860b09fe4e2e47d9389929623a29c3c4cd07860dec1ce89e90c3e079c2bc87d913f54e161bd800113d604e41c88397108627a44ff87eb060e1f5441783b9020222a42ab85eb1203200c480860aa03b0e4c80e89ea8e431704145837b170a00940038005001206bc05e80bb005e00b4018812f02fa03ac2d980ed00020ec41a989eb02720e441cb8393108627a44ff83370fd6025441781010aae17ac390860b11f223ec40387fd12aa23443e184790b2e4d2a9c1c28b077605f40168025000e001400481af017a02ec0178031025e03ac2d98b85139606cc2ec938180fa05e280ec37b07320e844f489ff11071f540f3428b82fa00b40128007000a00240d780bd017600bc018812f01d616cc5c289cb203a0dc40d989ed13c2023406f89f3232e278c43f83d904ee27e414585fb13de1dc62ee807f02f117ee2e0867311050a2e012802d006203b401789e113960dc40d983d904d20cdc13b89f9000e001400489ed01be465c4f189f3025e00041aa836313d604e44fe88430bbe1fac41781010a4e17ec15782ab05161ecc27887790ee227dc4ff84df0d5e46b243fc7df0fc21f8c4fe89fb13f2170c1b186e50abe19c4282822311d624bc43f519786e209bc99f81c90112465c9bbc64f07f940760be802d004a001c0028009035e02f405d802f006204bc07585b3170a279c4f689e113964ddc1a8837506f205cc4f189fd26fe27bc9c083ed07de27cc0eb86eb203a195c3885381a02e193c0eb537f8b8e19d4441c22308fa220c46ac90311a94dde0d780bb005a05f40758025000e001400480bd005e00c409785b3170a279c9bb89cb036627b44f080ed07b209bc13b826913c627e419b835b0fb602544f8937b02f216dc2ec85dd0bbe27cc4f789fd0dd619d411187a71102246c4a7537b836605d49bd48a191424df64ab8954a6f7133430f93798ae6039a9bbc00700021f4c3ee87df0fc227fc4fe89fb06be1b9c18782a31126) (ReplayFast.packedGroup 6 0x1f641d842b5812a024c4f2428b841a0c945af420d829203ac0768031005a00bc05e81af000a009410682b514162cb455e8923031615542bb857d17ba2f8c2e287d905150ad6106814901d603b4016802f017602f40d780b3011a00240028007004a24dc4f080910312062c0498a03056a283a1f8c39307b10ad626680ed126e27344f084b50a520384071805f197628342e4816510a62004469847d0cda0fc480b82b50c5e1d0c0e943f181c603844e683f10a3e148c3a283c9079633823a2c7431402074c1b0937f1b761edc50d474384ce08da294cdb31b6e401c8078db50c7607540e98aff056a0aac1338a1507b240342df83a107260e640b28a1d1412281c4268761059a201c4aa87c2896b03b449b852900ae12d2294c4cd07820f0c1cc8a0701f6284c2b6840d0c3e110c259862d0a3e4c8225ac0ed126e273407084b514120d5c0b1884f10a61ff440088a311f622040768937139a038425a8a0906ae1334071805910de099c3a280810a52148c50687d30fc2392c2e483b914321d0c305486f9402022c11183ed0baa19b4248452980b21334133874506de02041ec8513141a12cc7218d6d0b9210342948a12896b0d9c0718345055638ac716913307b20fb4133808a88230fb4221420d829203ac018802d017606bc0468005082208344f68091031228bc0708a2b07760f0c1d08393073228b2106ccdf07860f041068411029200c40168009000a0094071857300ae017c25a839302b217344378b7b899a187a437c411041a038c0a48cdf004a0014004802d0062015c02f84b5072605642e6857307860f04003886f1a0e405a437c411041a038c0a48cdf004a0014004802d00622dec02b805f096a0e4c0ac839904760f0c1e0802f0556342c823886f26b1342e2e685731a0f10dc30f44b58ae60f0c1e080ed1806133425a81590b9a187a25ac3bf011a0cfc1c882b1147e080425a90470592409a25ac4cd0969300e60188d899c30d9c0ac8aff899a2bfc450861f08a615cc1fe4cdf841a10440a48031005a02340128a2b01da023460188d900be32f266cc2cd05aa4092662cdcb1b9a0f6265ec4cd096d32ee1f685d5092532e62668c9f88a612da601c09501260cda57fc5cd0b9e0ff250fc3a107260e6457f48d993e20244519477b91460ee23a2ce3d2266403c71d877a841b10440a480eb006200b405d81af000a001c106837b07760f0c3a289ed012228bc1d08393073228b457f486f859221bc0498a4e8e8b2dec10683c30782104407580b300120014003802501c615cc3a284cd11b2403c28f861e91b3038c1df808d143e0e4c1cc8cb911b244ca50fcc0301c51d1620880e316f608341df814901d600b405d808d001200140038025193e401c80781c905721d1446cc20104991d161e183bb035e1d1450f90310122236264fc0e30ae60f0c1e080b3193e0e4c1cc8cb92266072404584d30baa187a65cc3bf07860eec1f8851f0a460fb404581c92676085411a829526ca195431287b30d39327e0598c03a2920efc29183ed0116072499d821505ce28fa5bdc41101c112d621584b4969303ec527420d88220524018802d011a08344f68091145e28ae134824e841b10440a480eb005a00240028007041a0382450c4cd193e187a106c0ed0166038c1068db31b6e401c15a82ab07b2403413481fb20120be416482b193d20244515420d841a2284716420d8562083404548d9812628ca450ce3d03920fb4045420d87da44cc71d82b5041a0f62158c1c91c560ac23bdc22b07b110460a480eb01da00c40468009000a001c01289230c1a18542bb857b0afa15c43bd88d91142314c0748b0107321cec02b805f08222d240e682ab07f6411c82a904f209a0b3429a849f19892286046893f01d222840e682ab00b20fec8ac8c9b22be2dec6014c9b89de13c436d85b098072c04208839922ba1cec2979161059a32ea46cc02501da248c2b8857b0c2a05240758031011a0024002800711b2015c601826918a62c02601c9230aee03a42bd8e99056a2d2246cc9230af615dc0468c0301d22364580477b81da02343bd89230ae215ec30a8c0318a7017c5bd4c03924615c42bd85770c2a03a4450805916f71054259477b81da248c2bd8577160209a41d08e990ef603a415a80571693408480b4b01960202540498b4896032dec0488c5291b309a4580477b81da248c2b8857b0aee183407488a100b2104446c84ef0ef613c2580c9230af615dc74c82b5127f408489948d991b244dc89a9139093e14bc68348d9839a0fec8a448a1a00e403c0e683fa913b1f0c19cc8a1077109f64aa880712261b020cfd1612276073413e4149829206c4076808d028a067a15fc0df02da4154601901e8293326c1d1839f07360e541e1837b029206c40758031005a00bc05d81af000a236450589cd143a28245038a030faa0d5c04a8163141e213442784cd100e1ff444e88a307720c2c15f8a19067215e43b0875d0c3e28542e88a1a91b3326c1d1839f07360e541e183bb06f605240d880eb01da00c401680bb035e02340028b01145a236449f819e91b30e8c1cf839b072a0dec46c4a2d93aa29d452e8a4b0faa0d5c0b1884d109e201c3fe889d11460ee418582bf14e20ce43ac87610eba29b453986fd0ba21eca49fca2d127d2cee3668736945b133402f84b30cae)))) (q (q (ReplayFast.packedGroup 6 0x27bc536814d0ad6185449f81cd07f645842a084b8860f1f4c3ef87e114e629c406f853314d10afe1b8826903660f641c98399149629741b881b307b2037c53482bf02e2187c26784cb14de29941838a2102da4d8a183c3550bf50afe49f81cd07f60aac8ac82010592450213ec2690366290c50f827d07b21f4c3ef87e114e64d3c538427d943e09a41b5837914e61f5c1d88ade833f00940038005001202f405d802f005a00c40a4820d02c206cc07580ed035e0234183837104fa06240c58093033e155430686170ada15e42b9837b04d2220c1ec83a107260e6439d89e906a2294c5468a6113b227bc5448cb9057d0d461d083990e762d2c1b880fb0bde296c52b8cb90e2e0afe15f835086f7024407681af180628dc51d8a350fb211e43f78a38833f024c0c58189035e02341bd89d50fa61f7c3f080df033e0ce45408a8314f614ce2af8532833f16dc3f087dd0e76067c5298a8d13b2285a0cfc7e10fba184407d8a5b14ae1c5c504819e93d3294407d8a8693ab09a41b881b307b20e841c983990cae2d2c4ea8339150a297c5278a810e320c2c06f8a7b0abe27bc53f85d30c3e134c53b85c10ef3182c3bc88fc93ab0dc40d9826907b20e841c983990cae2d2c44184cd066e037c2f78a5315162a345308a871512157c4ec89ee8bdf03ec528847914a90dee0c5809101da06bc0468c03067228dc06f8a350aae0dec3e987df0fc228f451d85338dca170c1f8c60b271614121bdc4cd066e28e423c87d90cae28ea13ec371035e0234299827d0c1a15b42bc857313ea27ec4f987d908f227dc0a68351836605e4145c059051509f62db89e904fa27c419c89f50cae27ec38e83f106a227d213ec5b713d20dec3e987dd0fc21f8c4ff89fb13f217bc1c487190d5a09f49ae437b8b6e27a4134837103660f641bd83a1072627fc4f585ef0cae27ec38c80df13e6157c4ea89ef140627da4f7c7d50b721d8443fc60b10fe1f0a0cfc3710366067c0bc49d58bde1f5426984d713de27e42e086ad1143182c9ae887fa6fa23e2299c1af011a300c299860d0ada15e42b989f513f627cc3ec847913ee1fbe0a6845f051514ce266833913ea195c4fd87d901be27cc23c89f7066e0f0c43f919713c50fc63ee873b142d0d464fd87d9099a0cdc4fb847901be27ca19bc1b314050c1e0128007000a002405e80bb005e00b40188149041a058407581af011a0cdc0c4818b01261fbc29985550c2e15b42bc85731142220c2db8269036627545298a8b150e0c1c3ec86e90e420b4c530835107e1275607d8a5714a21f6418786e908f2067452a85c119722932441ca7d0b6e2d22299c26913aa220c2668657067216dc0d9853314a62a2c3ec872114c20dac1c983d90fba1cec5468719142d14ce07d8a57140214cc3ee8a5b0e761c5c50bce4d141305b46f0453383660f641d0839314b6292438b853314aa280e2e9861e94030c3c3ec835106f20ee452c88a30dce1ff44e6c8930545220e13481b30b6e293c18388830cae2a043ec872114be0dac1ec87df139a2a0a441c3a107262a144418a5e93ab291419c88a1948e03ec52085b7873216da3f7c091036603b40d7808d180628a426687ef0aaa183430b856d0af215cc51b8a3b146a1f6418786e908f2067451c85c11462227622988a100fe124a3f7c4cd012206240d7808d0cae28ec3ec830f067228dc3f7889d0fbe28f44e6c35f233522760d9861e8fdf174c2ec8a3908f228d23bcc7ff125a1d22299c30f0fb214ca19cc4cd081a12e219bc025000e001400480bd017600bc0168031029208340b081af011a279c19b823b04d240742db89e926be08340d98149005a02ec0d7800700021f641878721067227ac04e836b103e0f643f787df106227f4080835f0dce156416945b784d20ec60f2825086730c3c3ec81b30e4227ac1b583d90fba1f7c3f189ff13fa27e41c4871906be1ab419c9360866f03b40d78c03066e4de41d845b38a0627ba1d8c9e726a612d41d8453386a61d8444e452983660dac1c883d8896b13340d9840d0c3e110c2ec85dd26ed0ec64f381b326a6195c4fd830f099a27d42ac838513e61ba40ce85b70c3d0e1626681b30bb2187a0f3c07d03ad058607681af124624dc06c80db0aaa183430a857d0ae205840488189070a09a429484b50762079c183830f197d12d61cc81e5181a2bea0f3c3b1096a079c3ec8d0d01f632fa294c36b07263a620f3c1e70ef20d4c65f86e90a6512d665980fb19b50ec664a80fb19390e160d78b0118aa315c6188c5b0dd20c3c3ec819d08f2170462c8c5108a60a2c0b68495092618cc1fd428b993616b20b0c0ed124615c42be80db01b224dc0ad8b7f16fa16cc5ac8b830dd205bc18787d902c211e474c8b8106f6053c5b283530a6508360a480eb006200b401780bb035e0014106830505160e145058b2d157a0c841948189177e12d45f14385860a0c7c1928327148627b44ea852914e10a2e10683cd077a0c140a480eb005a00bc05d81af011a0014145838513c227340488189140625541d8835d140a0c5c56149558fb21f6c50c8651142d0e16182808d06420c6c1948385079a0ef4561486f8c5e07523a2c3c5077a0d141a585778dba0a421c2c1af070a02440c48bb7157212d45dd438595322c9c59a8b29164a0d743ec8385076114a60c484b586ba) (q (ReplayFast.packedGroup 6 0x14d61a88d9f086a10fc3ee87e319a6220c47189170ffe24b441c8d710fc233543ef8cd70fa61d2c3a486e70a6a325c09180dd14b5238e1a887dd0fc6334c3e9861b0c221b0c26084bd0992330c66489a9092e031c25c488384c609945e78047135114d6076871306a21f7430b84351e02154c29a8ccc8a670d443ee87e319a61f7c66b83ed198619bc21f8d9e8843132406243518c520d4433687dd0fc233543f18cd30fbe335c3e986170c221a7c34e8533084217f430185590abe158c2b38ccd1996330452d83ed0a4a1b8c06d80dd15ca1c241b286cd0f4e15444a481270ffa1fbc48a89a904ca1b0a210c5330fc61f7c1a8869d0cda1f743f08cd519ae1f4c30b861111061b8c37286e71996325c29280dd01be0f6c24183ed14b62b9466081ad0b960d9421087fd109e25240b387a5025e16b46688595117b165c78a44218fba1f8c66984c50fc2335418a81ad0fa6185c41b88bd12560484210874901da14d438985511999220e33687dd0fc233543f18cd30fbe335c3e9861b07ae0f544418ae50356172c1b288810f4e0ecc1898315129225445e78a5b0ffa200c48a88550d8605ac26284c900c633044d4804901ad220e3f187df06a21a7434f866d0fba1f8466a8cd30fa6220c3a5892b125a24cc3fe87ff1006252448b883d11c6296c0d68125004a1fbc4d4893f84ca132436148e38fbe1f7466b87d301b603646658c970b8622761af87a691070c541878a5b01b2325a440c3650b961d2c3d3883f925620264a589488fdf186c1eb83d5010e035a3a2c6e50abe170c3a587218a024e2449545338a6617ba2fdc00f0b6e0faa2f7c7e10fc6196a2e0c3e3001e16de45c87fb038d16ce434857b91ee22da299c7e30fbe0d4434f87dd0fc2335466b83d10a66189c36f933b192e15563738ec48a671b4431343f1925e25321adc805107d0d46310866d0fba1f8466a87df19ae1f4c1a881b906b6325c0eb86e706be0c3c34482a3198622542e387ff129a1e9a1adc35106b60fc433386210fba1f8466a87e30fbe335c30d8ec50dca332c1bd8cbb0d4e12d60e4865a86f71f843f1865886b7189431087e10fbe0ae438443518fba1f8466a87df19ae0d6c1a88c970dce188431287090e6e0dea1adc6670c4a18843f187e10fbe186c30883d5079608cc353849306b6148c383435b86b63b121a8c6670c4a18843f087df096a1c1c1ad8f4100aa0d4225ac6650cce1f7c3ee8cd70c220f2c1e180df15ca015c1a585b1196e3344208c1350ebe393a1adc6650c4a18843ee87e119aa1f7c66b83d107960f0c3738c9705760a541a5805706b50fc631080630cda1f743f08cd50fc6334c3ef8cd7037208bc60081d704be0d8c11188811002214c76286e51996037406f8a5b15ca06b41c2c5cb02d50dee7a5863d1e810d6e3ee87e119aa1f7c66b87e30c3618441ea83cb04661a7c35386250cce196424983ed0e0e332c3728ec486a31f743f18cd30c360f541e1824f096e31143588cc886731b741a18294866f188c14a43058c721b4c97242d389ce0afe00188e312221fc2158c939101109f678086471d0908362a38416833f1644272419d8ba605340bc416184de072410a414f829e0d641aa8aca829f2b041b18af68293134c20840eb843e05aa018c3c3034500be018802d005e02ec05e81af011a00240038025029208340d980eb060a0f440b0814f13c2282c0498a0f12aa13340cf8a11057e1554306856d0af2284c50c80fb08f2281c50a8317140a1ba40ce85c1113a28320a7c08d029e0f341de824e829f0c640b0808d056a0ac446c814f012203ec5178339146d053e0b082b511b20c641588327063e0f441e28305035e27b44f389fb0fb21c845e9827d13e6157c37482d306b6278c19b856d13ea11e40ce89f70b82053c2d94337899a12d419b89f508f227da13ec2b511b2067e26683d1036617642b9861e82c30f341e28305035e0c84192831b0652067c0c5809304fa2efc5e28be30fb21c845e880db17ba157c37482d306b605845d9427d86520c6c192832107a20c142bd80db06a2133419b837b04fa2f0c5f88bed17de1f642af86e90b720fc21bdc0fb17962ef45e48bcd0b72157c374819c86a30f341e2830517d62f045e38be90fb2157c374872105a62f541ad81611769067e194831b064a0c841e683c5060a2c9c5948b350fb21c8406d8bd31662157c37482d306b62c8c0b0c74502da4dba075c20d029203b4018802d005e02ec05e81af011a0024003802501d605844f08a0b0312062c0498a0f033e0d443e987df0fc22f9450c80df0a6628421a8c95501be284415f860d0ada284c23c87ef14290c1e31781d2833f03b4502819f0fa61f7c3f08be5269e28620cfca05141613344aa819f14220afc2aa856d0af2284c50c8479061e1ba450a819d0b82327c50642bf9422133419b827d142a11e4509419f941615cc0cf427d899a06cc206861f088617740e6c62d07f9067e1c28a0a82c303b40d7808d124624dc06c80db0aaa18542be8571165a2efc5ee8be317be024c37487d9061e11e45ed819d17c2170464f8bd881d708340d9814901d600c4016802f017602f40d7808d00120014003802502c2067c4f680910312062c0498a2f14ce09a413e8371060e0f6415f83a107260e642aa8a7514ba292c07d8a6b0ad615bc5348a710e32) (ReplayFast.packedGroup 6 0x1f7c69987e31a5a186c1eb83d50392083c60b80d70e2226c2500c62f0fc61f84100865a8e37281474242c58fc21f74698830f0fbe34cc1af82970c5e1f8c696861b07ae0f541e883c314020c1438486cd0cb6083c10080d705f626c40c681af04ca132438d8ee11d1e1904162935494031f743ef8d330fc234c43738a00940b0bec501c2cb0319280631787e30fc2196c1008e8b0c823d022aac6e71941020e2aa80830fbe1f8c35187e113f207244ffc1cf0cb515563ef87dd0fc234c46998ca113c215524fcc7df0fc6238e47186a293df0f9c2d981c293c31f8c3f087df0c621c24312869c93b31f843ee8d310fbe34cc37386e51942347406f80dd161629e40d585cb06ca05ac2b38315024a26a6427894b106d020e3f087dd1a621f7c69980830dce26a465040838fbe1f8c35180630cda1f7469687d30c360f541e186290d3a199433389d91616020c4d881af04ca1324361891d100620a4060808d049e12dc63280951a3127663ee87df1a661f4c30883cb078606ac2e583650f4e2544401885502d204bc1a585b119d204d469349cd900224624d4c7dd0fbe34cc3f08d310dca34743f180df16160d9433685cb0fa606ac031816b10aa200c4a887a50c521a7433380570d4f1d643ee87df1a6618441e583c3069616c4674875f1a4d1a8e35386210d45238e1ea83cb0465220e1ea83cb04691c460ad82170ce2019c0458dd68e171f8c3f0865b00921962331c7e10fba1cda29ac7110c461c2a210c6d90e6d0d463148658831b1f8c3f087df0fba1f4c66b8cd319aa108466084c50ac6238c52d81ad062a198c600825f0ce21b0c48b87ff107204940c680630fba238c52d84211982186c1eb83d5004a00d406b89a8831b1f743f18cd30842330426287e119aa1f7c66b8663180219c43e9825f0d86246440088ff114e245c3ff8839122a1ff4427888306a23ce43738c9711c6296c18a81ad0a6a158c06f8121031a2b92331c7dd0fc2335421083510fbe335c1ea83cb139a1b9c64b82350fc61f840e781c90cc527363ee87e119aa238c52d831511061f8c66984211982158c26283510fbe335c3e9861b0c223ce43a5866f1262330c40088bf139a10944ec83db092d27363ee88e314b610846608025006a1fbc4d448e38a6a1f743f08cd5084233042b183510fbe335c3e983d5079627bc4f080dd01b6325c572835f061e1d2c471892b04721ff40dc89cc93c314d43ee87e119aa1f7c4f08cd693df220c29a87dd0fc6334c3f08cd506a21f7c66b8c010ce23ce44f0c6e701ba325a441c7e30fc2108444149d980c61f743f18cd30fc233542108cc10ac613143e983150e9624b43ff88e3035a209457280831352099406248e380c61f743f18cd30fc233542108cc10ac61f7c66b87d31102238c33789a9010e330a29ac42120421f7c3ee8cd719961f8c669842119820d4430d86110a6a276466148d18fc61f84441c62b0cb114d633783dd1ddd11f631b83fc8843186c210802513c20f6c3ee87e319a6220c66184c10fbe335c33785c70fa60f5c1ea853500c611f446887fd122a1b0c13289a913d3015406a45358fba220c6618421004a186c1eb83d50a6927863ee888319861084012861b07ae0f544f0853581ae14d44d449e18842009430b861b08861f743f18cd30fbe335c4418cc30cde108401283510c360f5c1ea805700aa00c472380d51bfa2d8c4d4817d01263874664840d0231220e1a8861b0c2227843ee87e119aa220c5e7831306a21f7c66b87d30c36184466586e50abe170c3a5892b0ffa23a428283db13b1220e441835113d23ce4232861b0c22193c4fc83ed13de125a4fcc42108320d443ee87e10fbe185c3888707052e1b3436886d31e763c9c76d8281110e1f9c45789f11dde10ac780854d0a5a33324f8c00907cd27be1a8861b0c220fb402c849093d30d443ee87e119aa1f7c66b861b0c221b9466589e187da2762441c3510c36184444189d98922255602c849691c71f7c3ee8cd706ca172c3f18cd3099209940d787e119aa1f4c1eb874b125624b43fe87ff109e209447e81690182182c0978185011a00c45b148838fba1f7c66b88e30fc233543e983db07da332c372855f0b861d2c49587fd11d2141229ac7dd0fc6334c3ef8cd70cde0d441ea83cb1bae01ac11b8c008a67017c0bc418d81da1f7c3ee8cd70fa60f5c1e185cb06ca182c0b483b9031a04bc0d08b6288430d443ee87e319a61f7c66b861b0c2214d4338866f1802330c47188830a66125c0318087011226a457281af04ca172c1b2842110461ff4427816a91c71f743f18cd30fbe335c3378cc30ce230041a887e119aa0f541e58313061e2f3c64b81c9010208e2441c7dd0fc23354665855f0fbe335c37287e319a614d43378cc30ce230041a887d307aa0f2c3a5892d0ffe209444187ef1b4e26a431582650e22108425a823891071f743f08cd51996157c3ef8cd70dca1f4c3a5892d0ffe20943f18cd30a6a19bc661867118020d4430d86111106108421f84968843018c04389a9035e108229ac3510fba1f8466a87e319a61f7c66b87d31b3e10d421f888311c6245c3ff892d12aa14d466586e513ab157c3a545358fba1f8466a83511b3e255421a843f0fc6334c44188e3122e1ffc43a8f010a6a159c52d8049179e191c0fb495586260c545e7804914b5))) (q (ReplayFast.packedGroup 6 0xa022d9c61b07ae0f54209804d00ee028c06941bf837e18ac46741bf837e14540c481e701061f8c3ef861107ae0f2c13e818d0b66188c31286cd0dee1a7438d847d1232049c08880e100fa05140bc49198c2e154448c85548b6706fc13e818d0a2a020c3f187df0c36185c4f086630b6615442aa89190e3618c434e866713f2015425b841693c31f843ef82b90c721c222d9c1bf04fa06240f381270222020c1eb85b313f222be02a8057006116ce45b871a84fb1f843ee83d107860be417d86cd0a961cd20dfc4f70312079c04187e30fc21f7c46884190c560e140df86cd0e12196c14b82b903e216cc441847d04f916ce3f187df0d46085c2d941bf8c56233c0c481e7070a145427b80830fc61f843ef861707a20f0c2a682fb031a26c42aa88af12321c6c35189e1042e0a5c15c865b03e206fc72c93091ca126c6093811492331f8c3f087dd140d22be76988af1de91fde7808f270a5a3cea275c6170c36110c46841e781061f8c3f087df07a20f0c315865b0cb210642758a13119e285c0f387f70e121b3477a891914020bec5018e7492333bbc45bc88308f922be1668e148fef020c31587e30fc2196c32c8419142613ac0f38eef142211f63f187df0fba11f44d88d6683cf0f540f8862b01061f843ef87dd0c360f5c0f387090e0e276414b82b909ee220c44980d70fee398c6eb81bf00da01ac4bc41e78106079c15c8ebb08da1fdc02c8eae8fef0f541e5823908fa24620f3c6d10d9e18ac0f887e10fbe14d427b81e71b3e3c9c79f800907d222bc3f388dd09ca16542c88e4700be3c5a0f3c0830fc61f7c3ee847708da079c00783e9116e1fdc4348a190385079e1ea83cb03ce36ec11b81d683cf016407081e71cc1285e46780831db6285c76948cf8fc21f7c4674a198ce619d46b34a1788ee11b46e480591dad284e0f887e30fc21f7c35189e10d3a085c14b82b90c4a1c1c27b85b39d42395c0dfc00f037e16cc1f444eb8c561f8c3f087df09d6278434e80dd141f189438344eb810613ac75d471b9db63cec1e883c30e3513ae1ea8a090dc61f8c3f087df0fba186c1eb8a131ace359458e85c708fa0d945088cad061e283c0dc84eb00c601a450ac0d71385284e1ea8a090dc61f843ef87dd0c360f5c33786731ad22c8461785c9142232c4187835d110606e4275806300d2035c4e44a118572220a507c7e30fbe1f746b3888308f9283631c81d494173bd42368f2094131f843ef80db01b214d2503c9e90cde35944ffc71d1aa527a63f087df0fba35a438e8d5693b31f843ef870901be1c1a4d8c673185d24663ef87dd0fc6359c30d83d707aa0f2c06b8239139230bc03586731bad11f63f187dd08f91a9e3f187e10cc1155677093051d1d11f633786751851072e3f187e10c36185c22186588313148c23e40838fba1f7c69981cb01061f8c69681890ce2220c60b41898396020c3f087dd1a621f7c69983d10796062435382bb0aaa3ce2353c91903e21a9a496c62b0cb5246604181cb1cc61f743f08d310fbe34cc48c8d1d0dca3ce429a847d11a20a5c7778419001e1e741f349198106062476d81cb1cc61f743f08d310fbe34cc27b89191dde003c1f5882b115e0a5c37387e71e72221c46e862b0e12145436686cf1e4e3cec79f84e309ca1c743af82849233020c0c481cb0fc21f7469887df1a66245c65086e70a463ce248bc3d107964d1a0c4c083058a018c3f087df031200944ec8f390c56233e36982af0e1121f621f83f890570fac3cec5b303891a9e31585ee870b1f8c3f0820b0cb5062616281cb01060f5c1c2818905d6220c02c805700aa224c35380311e7e044436e80d905210626162805503110e160418d9f0396398c3ee83d507a20e120c4c7e30fba34b430d83d507ae03544d882650fa613243618919100223fc45389170ffe24b40418dfd1ae21f8469887df1a660f441e583c31c3a3a640d28a79171e159c18a818b03121d2c305879d07710e1610a8e8503e62f9a183c80510550b161ea81cb0fba020c3ef8d330fc634b41e58239182e19c475d41cb83960c1c16281cb0fc21f8c4ff42c590de072e162806303721f743f087df1a661f8c69687d3070a34142628223182e072c32c422384be19c41b182230d86233c43e4385858a018c0dc87dd0fbe34cc3f18d2d070a009402389b1035e099426480c510461ff443e89e91942072460b867106c6088a4f4c7dd070a012453c804713621f8469887df1a661b9c5034385858a1f743f08d310fbe34cc1c286e70dca328468e81c901be224e30d83d707aa27a40454385858a1f7430d83d707aa0e144f489b089d706ac275438581061f743ef8d330fc634b41c281c9182e19c415c8f38870b1f8c3ee8d2d099209940d782c500c606e43f08d310fbe34cc3e98ca106be0c3c5038a790546224c44a87fd0ffe208c451885101820ee450483851615282604687e10fbe1f741eb816d01b600c429a8b8f0306392a503c7e10fba34c42b3830f0fbe34cc1af87e31a5a132413281af058a018c0dc87d307ae0f0c15188930ffa208c41b88a3018204841dc808d01da06240d28b8e8e23186c1eb83d5008e035a162c0830fc21f7469887df1a661f8c69682c51942281c50481c90e22305c58586711e72037c3728d1c941318bc2f74a078fba0b1415c8ca08e231f741628ca10106) (q (ReplayFast.packedGroup 6 0x21ce06f884f0aae2c72242c62f0cb1063e3ee87e30c360f541eb80d51386185c25f84c7098634fc687808309661214221416980c6063c07687e30fba1f7c6b387e11aca1f4c30d861107ae015402b805910e600c458e8bab0356172c1b2855710a221543ff880311d6254442c816914361e9c0c681bf0cda04342488d5307b6148c2ac85051a9521663ef87dd0fc6359c3f08d650dca1b9c6a580dd195905a63ef87dd0fc6359c1b285cb03561f4c3088387143a05a44268855100e200c42c895103261e8c2f387590b62357250ec3870fba1f843f18d6506161f7c6b383650b961f4c30883cb078604cc0988d5d19fe16c41a2875925ba09ec3d182d7128e255c44b4a1b8fbe1f743f18d6706ca172c1eb8031175603b43f08d650fa618441e583c31c96380c09981310306357467f85b1068a1d6496e827b0f463a2c4a382eb100e063444b830b05ad063e1ea83d107960f0c0c78e9890e71f7c3ee87e31ace1f844398d64943316bc3ac87a2831f0f5c3ef87dd0fc6359c3f08d65078601540d28bab031e2c74439c0db141201fc03e8d4b01061a8c61486e503eb19d479c418f8352015c02a802500c61f7c3ee87e31ace1f846b287d307aa0f2c1e185cb06ca155c42787fd10e6228c50c8c29031e2fcc189825b07720e2c1c38381191a063467f82490fe6076414381f5037632b20c7c7dd0fc21f8c6b280490086343c4e1825d031d28663ef87dd0fc6359c2e581a900c6155c42787fd1046015401283d5078601e404089c30106130c0628257049e32320c7c7e30fba1f7c6b385cb098e1f4c2b181ab11f6182c2f68d531146208c1b2861707a203140608025006a063c54883b912460c2c086818c942f06ac09985e7043f087c0b44a138fc61f7430d861107ae0f541e5849308b6017402f84571aba034c0bc80311a7e270c58e8bab012604cc6f24a078fa6186c308884f1292155c3d38063138f19b424b489d920620f2413c10d1245155e1b2816a87e31b9c44e43ad875a155c1f8855f0dca13dc01287e10fbe1f743e9861707a20f0c3148385104e233c38386cd0da21c2c17d854d031a26c418585550e961c744998a8d100606b441e8124904f18a45038f088a071f8c3f087df0c621c1c312869e86a31f8c3f0835087e30eb41f88a130a0613dc30d8611092614ce30883d7079614cc07148018c16157641c892f11f9155e31481ca8a07284c03f84ff89ee038a1f8c3f10fc21f741d68a130b86186c30883d709fe2c7c1b28503175e15742ab88af0925157630d861107ae0f0c01281271002068402f84928a071f843ee861b0c220f5c1ea855d004a2004249805f0a06115c02e8de51a82034c04989c690031f743f087e31aca018c040807b02d630b44e3885304be132406285f99002209a2aec7dd0fc21f8c6b287d30c36185c30884431a22157426285570926018c02a80eb096617c46a045578fc21f7430b861b0886344402f85031c7a38fc20d8d848a0704bc3f087dd07ae116c02e8d5f006204cc5d744ff8c3618441eb83cb00fe14cc24943f18fc21f740d581ad163e2a5450480d91aea1bac65743ad942613dc3f087dd0c360f5c1ea8633091e0fec1d683f1035a06bc54a89c7008a035a1f8c7e10fba0eb427b863307f6284c24784830b86186c30b83d707a20f2c1f885f70c06155c2b08d55152a140c09784ff0aa6153c49186d7008a13cc4e38153033a055c02d8baf163e3404259838106ca059c6a0884d0126201c42c819489ff1f743f087e31aca1f4c30d83d707aa03b4093810d0216035c0c68baf138e0e1c27f45038fba0eb43f083f10aae35542b08a950c0617dc27b86331426123c241861107ae0f2c0bc8b1f0a0616b42d884ed1d91140e3f087dd0c2e357c28185530a9e1b5c27945038fba1f843f18d650fa6186c1eb83d501da049c086810b01ae06345d789c7070e04cc27fc2650d86064c48984bd92ae21621f8c7e10fba0eb43f18d651426120c1ed85c30fa6186c2818a1707e212f430543f194260f6c24183ad0a06123c30883d7079617e427f817907e113fe3f087dd0c3613fc6af8153175e17c46a0805b096513fe3f087dd0c36178c2f38d41175e02ac25943f18b861f843ee87d30c2228646af85ad0b6213743ac84ff0f4a0fc44754a1989ee1f843ee87d307ae0f0c23c85e71aaa2ebc0d0810b01c512f625e84b11a81285e2e187e10fba1f4c30b861111f223ec47e88070ffa1ffc42c884f11d2252441c850509fe1e9437584dd0eb232bc2d58d5f0ebe16542c884df0b1234040b38e411aaa2c7c0a3854f01b22ebc0768a9503260ea409045038fc21f741e5836506b20d8c58f8d01185a052c28143ad87b6170c3e986e50abe141447488eb0ffa1ffc495894d0f4e0eb43a54a1389ee22dc31481bf0fbe1f8c351808309ee1f843ee869d0cce284c37286eb195e1f8c3f0861b0c2e196c32c933308861c2c03e80e29427186c25887dd0c2e3c247798f411e3a0f7424e8d090886281e1c286471d1522de31983fc837f18ac0df41e7824a26a40b541bf837e1f7c3f08535055e06240f387e30e0e1894366869d116e0e1438d48b78fc61f7c0df87e10e0e189434e8535057222dc04141bf8312079c50381be942307fc5064a078c560e124fcc7e10fbe1f7436687350e6e1c2429382bd052e246627186f7a61a) (ReplayFast.packedGroup 6 0x23a43ef87dd0fc6359c2e581690fc2359430d861110b6125c1ed83ed1a961b949b4485b8106216c05b87fd109e064242dc1690fc61f741ea83cb00da08dc614482b8c760fea353c66d0c3618441ea83cb00be08dc2f8c49508fa020a151c7df0fba1f8c6b383650b9605a43e9861b0c220f2c1e1805b00ba1254336869f0f4a19942d8834b145902ee05d820f0d4d07d6373830f054502ee05b87fd109e1f7c3ee87e31ace172c0d581690fc2359430d83d707aa035c4e185f10dce32b42ab80671852072435387dd0fc602dc3fe81f50176352a2f8c7e30fba02dc3fe81f51a96252442787df1ace0d942e587d30f461e9c33687590fba1f8c30d83d507ae05a406b89c30fbe359c1b285cb035618442ab816700d204bc16284970a46144c2d78f2d0b2a35720fac7dd0fc6186c1ea83d702d2035c4e1894911d2213c3ef8d6706ca172c0d587e11aca1f4c30886e50abe1e9c33685570a0a01a41ed8497058906463ee87e30fbe359c0c7c365017b172c05c40bb94021f743f1861b07aa0f5c0b480d7138602ec1f6808300d24b746df40bb8c5e1f743f1861b07aa0f5c0b480d7138602dc3fe8949109e1f7c6b383650b961f846b287d30c22196c05c806700d230a416281c9092e32b433683f0817306ac0b540b78fba1f8c0d587e11aca20dc05b8a910ace0c5409040b78fba1f8c05b8cad12561f846b283d507a20f2c1e180b91d32216406e8e231a96157c0c7831317e6012446840b982d21f743f087e30c360f5c1ea80b91386035c02180450cc102e63ee87e10fc6359405d8d530ab223ec42d87df1ace172c0d581690fa606441d4830b031a04240938bab0bda182c0cb80bd017235f20c8c92b0fba1f8c05b8cad0fc2359405d8d530ab217c447d88a310b61f7c6b383650b9606ac0b487d307960f0c1dc8859024e1d1c38e818d02122eac2f683810c1633fc1438345025e07d40c880bd1af917c61d9818f8fba1f843f18d650fa621643a540bb8fba1f8c05b8cad12561f846b287d3021a0634185885901ba27546a540b79146216c41b87df0fba1f8c6b38365035605a43f08d650fa6186c1eb83d50dce0c3c0c78a910be217dc2ac855f0ac6354c6a58d0f1056042c0868bab031a0e1c1dc8197011a034c4e180b7017520ae0b48e23037e1f9e2918a12816f1f8c3ee861707a20eac13080b717e6065c0248bab0216248a05dc7dd0fc61f846b285f10ac6343c2ac8d530bee20dc0c78a91061e228c42d87df1ace0d940d581690fa636c4085810d175606341c383b9032e098405d8bf3009235f22f8c7dd0fc61f846b2830f0fbe359c373892b0fa61d2a0fac8fb10b61f7c3ee87e31ace172c0d581690fc235943e9861b07ae0f5438e818d02122eac2f6860b0322023405c80d31385063e18781ab0ace04820b4c7df0fba1f8c6b387e11aca018c0b48a91035a159c18a818f03ea28da0c7c7df0fba1f8c6b387e11aca063c65686e7115e2eac0b48a91062a159c03187d307a20f0c07680f1031a17c417e87130e8e24ac3fe884f0e8a07d458e4745835a172c2ab41f58fbe1f743f18d670fc235940c78cad0dce01f403f8c290d46020c0df81f48be31f8c3ee8169152222bc5d580f31aa603b43ef8d670fc235940c78cad0dce28bc30b84210aa21b7c02c9367163a01f403f8c290d46286c0fa808288431f843ee82ed0841063e51787dd0fc21f8c6b2816915220c542b380630fbe359c30d861114021f9c415805700b217c46a580df031e2c74314862d06ca220c24881e7004a224a2f8c7df0fba1f8c6b387e11aca1f4c30886e50e8a392c78e84dd0b2616b46ae418f8fc21f8c5178659070a063c21587dd0c360f541eb87e700aa03544e1882b115e2eac6b2816915220c542b381ad00c61f7c6b387d30c2e184406f8525163a0d942ab884f0ffa20dc09080f31aa610342748d3f1aba12fc50b418f8fba1f8c30d83d507ae1f9c02a80d51386016441588af17561f846b281691522159c0d680630fbe359c3e9818f096634fc2f880930c16380c47d86e50ffa21cc6a547e7855e28bc3f187e107a20f2c3f38a01125a0aea430c91b10ed079e0d681e690571f7c3ee87e31ace172c2e18b1d01be352a3f3c3d10fce28bc1e58a0105751f9e0f882970fba1f8c4578bab0fc235940b48a91062a159c0d687df1ace1f4c1e883c30dc60ae40df84651482290c3f380f1031a0bf438986cd0e8e24ac3fe862b13b22c742e58365140d1f9e3ee87e10fc6359418a8567035a1f7c6b387d30242384c7048e15106e20f4007882b0ffa200c0e285c311d224cc43085010e8e1f9c26e8713110e27fc1404a438fba1f8c4578bab02d22a443f087df07a20f0c31b891714761c1c36682fd031a03c44ff4a41837e1b8c3ee87e10fc635940b48a91062a159c0d687df1ace03b4090883700fe1ff458e80e30b960d942918a06947b1f843ee8b3a93ff1f743f087e31aca185c712855113fd28ee3f087df0a221b443834a39925e20e251bcb1d0b96155c4d48120946b22941dc48af87ae22ba517c7e30fbe1f741eb83d50786015402b8a2f049200c46468bab0122270c03d807901061a8c518c47d1d7528be02a92dd1bd128b667f8a2b8ebe3572514c62d0cb128860d68125018a287e41c892f104928766a580df1959286e30d8611037e4bf431886370921))))) (q (q (q (ReplayFast.packedGroup 6 0x8dc33386310d3a116c3ee878b049e104413e818d03be076c73841df87960f54119830504fa063416283c3068a1f7411b80610cce1f8c3ef86310d3a116c3c58457049e371430883d702f2104423293110fc212fc29a81d509ee03842098049023610640ef44118fba104456c41df9d4200341f288b10fd6202c738932f03be00fc6d144bf87aa0f2c05d44118fbe1f746498c870822313a23ac1351c9d0b1602f816883eb1f741ea83cb1bae08dc0fa897900da26620fac06900d62b320b4c7e10fbe186c30883d5079606fc24a84930a4614d428180bb857208ca05bc7e30fba186c30883d707aa0f2c0b480b7163a05e405d81f5141206fc162805b1426034c1d6c42d00990b161e581690c220f5c3ee87e3016e2c740fa81bf02f21f7c6b3861b0d4e017c50984950a460eb46a541f5879605a430883d70fba1f8c05b8b1d03ea05e43ef8d6702961a9c0ce8cff1e7235743af8f510cca1e2a05dc1f502d202ec1628ddc817702ec0b487df0fc211d43f3853488eb1f743f180b7163a0f2c0b48611141202ec30d83d501be0ae429984950466140a162c7dd0fc6186c1ea83d702d2035c4e181f51b4e02d470187dd0fc60f5c0b48611079602dc58e82a380b605e205dc7dd0fc6186c1ea83d702d2035c4e181f50c220f2c05b8b1d02f206fc05d41f58fba1f8c05b8b1d0fbe359c3f08d650dca1b9c50e40bb9b4e377405a805b1c0502de0b487df0fba1f8c6b387e11aca186c1eb83d507a20f2c1e180b701da07d406b8e9913862a4405d808300d235f40198bf3037e37743738cad266602fe351847d1bad02ee3ee87e10fc635941ea83c307960f4405b80ed03ea3a6454883150ace186c1eb816901ae270c05d87df1ace0d942e582a30dca352c23a8cbb1a1e00d405f42a38c3605a405d8611092a19b43ee87e10fc635941ea83c307960f4405b80ed03ea3a6454883150ace1f7c6b387d3110107d63ee87e3004a0b146a581f515221f7c6b385cb06ca11d43f08d650ace0a8a25dce4108e636da05fc1ab017d07d623a80bb0fbe1f743f18d6706ca172c0d581690fc235943e9861b0c220f541e5885901ba32b40b3885110aa1ffc401889512a207d43d381b90cda08e42f84475817602dc07681690fc61f7430d861107ae0f0c09781a1175604c40998cff1aba16c42d687830f0211d454888591436144c6ee8ef31e3a124c2378082858b02ec05b80ed0fbe1f743f18d6706ca172c3f08d650fa618441eb83c30dca157c162812f03422eac0998d5d0b6216b43ac84dd0f4625343ff84ba858b1f743f087e31aca157c3ef8d670dca02ec1b285cb035605a43e9861b0c22059c42888550ffe200c47589510a0a1e9c1ed8493010606fc23b8ddc854706ac18a80bf824a26a40b340bb80be111405b80ed02d21f8c3ee83d7078606845d580bb1aba04cc2f38db705462a443ee87e10fc6359418a85670fbe359c1b285cb035605a43e9861b07ae0f540b3884f0ffa20dc47d81250c16009405f8a1485471f743f183c3016e03b41eb81a11756179c09987df1ace0d942e581ab02d21f4c30d8611079621640b38e4b109a21540df8807100623cc4a8859b0f4e1d643af866d19fe125c1a48637119d02ee3ef87dd0fc6359c1b285cb035605a43e9861b0c220a8c1628a9110b2059c7258855037e200c4a887a70176271a162c2a30fba1f8c1e180b701da0f5c0d08bab0fbe359c3f08d650c2e184407980f11aa6063425f82c51a9613a42d785510cd21cc43c342c5862a159c1b285cb03561f843ef87d307a20f0c27b86e51c96059c29a82af109e0b1417e44bf816e1f743f183c301da0f5c0d08bab01e203cc3f08d650ace0a8c2bf87df1ace0d942e581ab0656064423a8d4b0dca392c0b38535055e214471c87ff261e12ee475850085471f743f183c3016e03b41eb81a117560f2c0c0813119fe12ec6a582a30eb20d2a25dc7dd0fc60f0c05b80ed07ae06845d5813119fe064423a8a9102fa216402e845b037e380a23ac7dd0fc60f0c05b80ed07ae06845d587df1ace1f846b287d30c2e18442b3831501e603c46a9818d09d215442d787130e621d6431384750dc61b9c2928cad0c760a1c48b447586ca172c3d1883f0e8d0b163fe871312561d1a151c7df0fba1f8c6b383650b9606ac0b487e11aca1f4c30d83d707aa1b942af87a3129225344a887fd0ffe200c41b88fb11d6215430585050aae11d416284531a7e12fc25d89c31a1e035c3888045004a2fcc5488313024906461e583c30cd20d2a05dc3650b961f4c30886e30c6e28ec50c40b78fba1f8c0b483d5079602ec05b8233185102de3ef87dd0fc6359c2e581ab016e1ff442787d30fc235944a481910cda0d943d385570dca352c42d81690c360f5c1ea821700ce270c06982a307e6284a0c8c0b70ffa213c0c88ebb0fba1f8c0b483cb07aa02ec11c8c290436395a42dc0bb02d21f8c3ee83d50796020c42d8239185211f40368dd690b702ec3ef87e302d2238a05dc0b70ffa252442787df0fba1f8c6b383650b961f846b287d310b619b431a83f10f4a32b405d869d0cce1d643ef87dd0fc6359c1b285cb035618441e583c30556059c1a3812f19fe16c451540bb8fc61f743ef8d670fc235941b280b70ffa25242e587d310b619b43d386e51a9602ec0b483ed1425216e05d80b70ffa) (ReplayFast.packedGroup 6 0x104c32c85470c5a14946a683b11b9a377427e8dd48763186c131c059096d0596131816502360ec4299808501761f7c3ee87e11ad21f8c20c8a010c5e10ac32d81f1090a380c6f48df3002a002401f8811113e22e41f383e908ca1ba427e8cb11bf60aac0e4854703b611f4351871a890b1f8c31787e1010a196c2158a010832059408d87df0fba14cc30d83d507ae121406a89c903720f0c05a80110a0622bc3858bb08a0707c405d87df0fba1f846b483d1078637346ee8009007e204444f88b907ce0fa423286e9017e4cfc65841658fbe1f74299861b07aa0f5c24280d513922a5c0198bf504021f743ef861b07aa0f5c24280d5139206bc1d880ed0fc235a42b38315024220e44978825107a240c48e8533006a344c05b84c904ca02143e983c308561b0c360816508f209446498503047e12dc02c8dbe876314cc3ee87df0c360f541eb848501aa27240d7808507fe185c1e883c3025a069454b8bb1006a00cc6898bf50d4e10346a185030126378c07883b119ad1a9e3ef87dd0fc235a42b3831507a20f0c6ab80f30bda048441a895711de14ec38989e919ae28041804533890a02143ef87dd0fc235a41eb861707a21a9c0968a970ace0c5429946a794021a9c21582628d4f180c2a386031b16076c3228daa83b71b5c0ed46039b2e02ec6d387df0fba185c3088d9d0a4a13f46a64533816e1f743ef861b07aa0f5c24280d51392132413281af024a288441e8903123a02dc3ee87df0c360f541eb848501aa27242648265010a1f4c36182630856059603187df0fba186c308866d02ca125c59080691a65130618981f8890b021421a82638fc61f8424241698dae4ba2042c3d507861f743ef861b07ae021406a89c90972093c281416587ae18441e586a702f102163ef87dd0fc235a43f581650fd6098c21f80850fba1f7c26089c9035e009429989031052030c0628169123e22b443d883d0fc235a43018bf500922a5c2b3812482d3018c05b87df0fba1f4c30d86110d821b0c3fb866d02d23b92301c1f100c61f8c3f087df0fba186c30883d5079607e40dc865b0c52125c11c8d3300d630ba299c7dd0fbe13044e487eb04c600943f08d6910f214cc0ec820b17ea0c4c0fb44c18fd600943ef87dd0fc235a41eb861b07aa034c023804517ea2a5c18987dd0fbe01ec69987e11ad2159c031807700f22c8461785c90ffd021601287df0fba1f846b480b707ae186c1ea86030bfe132426089c91a66034c0238045010e02140318bf5152e30bc59083130fff0d840f34263816e1f7c3ee826304ca2fd402389c88fef1f7c3ee861b094a1fda3f5c7dd0fbe1fac54b87e10fc619841058043139214ce30d83d5078614ca3f5c11b0fd51fde25c8d428fd7013430d83d507ae034c3ef87dd00f601e4699835114611c2e0488249192514ce25c82510a071f7c3ee8d43016e324c35887df0fba350c64980951c0113ae481882888f3099426480c083b71f843ee873482d311dc24b8d3282cb0c4c18a8bf500922a5a05dc62b01761b4497e40bb82d20e1446780bb06c61f7c3ee861707a20f0c0b286cd0e16153417d8a9719ae26c440141658fbe1f7405d81bf08f2076c02b80630c22276402c88af00f62c842d68bb1139205946b0447982d2148c21f83fa82d302ec1b187dd0fbe06fc05b87e10fa6185c30884eb07b6216c2918d4d0a061c1c36786cd0a9a355c3fb81691ac2137c6b784790d763caa0b4c45b0b5502ee29987eb037e233c30d86110176148c24987df0fba0f5c30883cb0786017422d805f068a068c0bc8d0302d22c8205dc5330fc21f7c1ea83cb017614d23c0c6cd0abf18ac3134533810206fa0b2c0b7099209940d787df0fba1f4c30d85bf026605947208855109e240c4a5891d10461b0406084a3011a12dc6a14363837e00c4031805700b201fc03d8363037e1f8c3f087df0fba186c30883cb078618ac32c88cf08560d142488d030abe1e042cd43638dc602dc3ee87d30ffe2b344bc83630a651ffe0df86e3016e1f843ee87d30c3618440d585cb06ca05ac41f88510cda19c43ff8491185a23ac1ed852326d2307a41fc5cb0aae20fc3d348738a8e044a05fc7e30fbe02fc041485f885a0fe20edc61b0c22124c24b866703b5216e31b8a3a90071f7c3ee89e91006355a42cc6cd13f213dc383483f92a2201e4818854900b1b34313480381ea38923fec6370c4d12fe25f8b1915f204dc55b44bf897e2ddc0998cfa8fd70f541e586390c6208e23f3c6d3055e0a4a3c0c7df0fba1b3c3c4471187da125a2f8c6d125b1166e71b8ed1066a3a6a2afc7df0fba18442d885ad0cca1b6c3c342c5900a217a0b4c7dd097e38da018c03100ba05a20edc7e30fbe157a018c61107960f5c16281790fc61f7c30d83d50786034c0ed806103ea116c22b845d049e00c475d855f8c621a7a018c61107960f5c0bc80b70fbe1f740188b210ce22b32018c3d70062186c1ea80d3016e1f7c3ee855f0ce227246498d4300ce02546d7455f816e1f7460e8bff1686309435881331c9107d63f187df01061a8c23e81f48a67132413286710a6625243fe89150d8514ce3ef87dd16421f4c30887a70f4216f43ac85b11631140699886c2897f04d40988ba483bf0cd498741db87aa0f2c1198a01058a18441e583d702f20f0c1ea8233060a0d1403087e30fbe)) (q (ReplayFast.packedGroup 6 0xee43058b2f1155094e1dc88ad1155093612683bf04a523be30883cb078616c41a4870a870b184430d84911bee37f46f9846d0ab9072e1c281ca910b255c44248cb83ca196a3f8c6431ea9112e3b5844b11951d063f8800281af1f7c3ee80d68e171c2c3f5874091d702dc3f187df11d51d063ef87dd0e8123ae676875d1a7923a676e82cb1e8916a63ef87dd0b521b543c248e38fc61f8430d861707aa0f4410a84430cc123463ef87dd188e31c46378c3b0eba20e641c8e92919f2d4c04989a2917f2e6404889ba917b1b9463c48af8fbe1f742d18784914724444a048978b36204244ac5a90f09224e3f187df18d619c4637487d9ce208fc760487b8f26021243bc877117a391243bc5950b223902414c8291c0d216e3f187df016e356c3ae8cf490ab19bc041484f8b2e114241ece891dba0b2470f48399dc60b2471448039a8231b43578d3a8aab200c7058555059a39ca41ac76b118e139a414c3c307a20bec7008de91c0a37c43dd8a028333066408c481f8c061f8c3ee8ced0d5e33c2408c7e30fc21f746238c4f189a312c61c87190d5a3d12401c55505960b5470947ff9d960f541e183d10796207450289088fef312c3ae8c8a87af1f843ee83d70fee1c6438b8c3c8fef1f743f083d7031a1c7463f47eb8ec21d7c04247418e1634e43ae8d368e171f7c3ee8ceb19e21d6c67746f38d5a26840498b508d832fec3568bf88d631ab464046a7980e1d74611447588ea180e35b86b1016d11d63f184110d5a312c56b876108e917b64cd89af012e26022d9c5b3130a025c4cf45b3812602545a745a58fc61f745cc8b950d5e2d322b1cd251a4619c4609455d81061f8c3ef8d150a731ab460886711a2d14ce45787e30fbe31ac5ca8d3d012226dc03d80791a2a19d460d409d82fa006404e800325ee207a281c1ab06220492262c03504ba019c51044858de61c04313447d84e2034a1ebcc4125ea31ea1d8c12901cd0ba61748295072a04421bdc3790f690c2e26985cf0c3d0b5e3ed86c085471364069425f84b21afa10ec7050bae1eca10cc7df06461bf43ab41f586ca1e920edc62d10f905ae31983f882cb15b45bd4163835e01a42e4816a829306ac1b0806702d5051e3eb85c30dd61e9a096c6d10a2a13ca05fc3150ace182c2ae8120810b02fc02a8084817f184430d812d017e124c02e808481af1b543c340bf810a1f7c3ee83d70c220f541e58d3301ae08dc61780bf00da0a8c59040d78fbe035c3f183d507961a8c1198635041e17ba06bc7df0fba0f5c30d83d50796035c4e4814702c6052411b41638fba1f7c6998c2f00d602fa0a4c7dd0fbe051c699861b07aa0f5c06b89c9035e04b4042808d016e1f8c3e9866d0c5224fc34e891d0cce240c41484791d4211bc75741478c3604b4042861100ba124a096c7dd0fbe1844042805b07960f5c02a81791642186c1ea87e10fc601740a380d7139202dc0d5808d0fa6058c336893f123a240c414847900ce30bc0348d33021218b430b812d0cb6052499980e882c7186c30883d5079608dc24a81f4828f18b421f8658825b18b41bd410b87ee0fec319849482131f8c3f0842b145102160428dee817708cc24986a2810b02143ef87dd0fc20f5c30d861707aa0f441e18219086a03544e48147025a02ec0d1810b0212335c39d89e91b5602d402b8de08177021410c843507ae1f743ef861b07aa03544e483c31762024464982510fbe1f745d88219010a186c1ea83d7086a03544e480931a8610346ab85ed0fc235a42ac816508560f4430b8147025a04640488c93016e13240d780bb0fa618441e582eb03ca0aec5fa85ef1962188c314816301b614944418b2109ea30bc1ae845f00ce03ac24885c91a65058e0b287dd0fbe02ec3f08d691a9a1ba473481bb110630ba0a3c7dd0fbe186c1ea83d7010a086421a80d5139210ac0b280bb0c2e18441e883cb07862a5c0ed86030a4a00cc0738bf5057608542108147034a15445d888030122335c0f28c92828f05941e883d5010a086421a87dd0fbe2a5c30d83d701aa272421581db0c0600cc5fa821503b202ec1e586110c2e149407382bb04f602d43f08d690ace0c540d783c301da0bac0908cd7022220d441c81a312ae24bc097889710a20b5c1d3837d02c6340c0a38b2083b71f7c3ee87e11ad22a5c2b38315010a086421a861b07aa0f5c06a89c9035e0ffc1e184dd03b603b42a3820d0242355c08988350346255c47785390bc235842d284b683b71f743ef861b07aa0f5c0428219086a03544e483d1078606945d880910126324c6a1840d1aae076c07988031b06335c019830103ca2fd210cc3b10fc21f8c04286590c521f7c3ee8413082a198405b8d13098a35a42b183ff084622fc48d883b1182240c48e88a9126602ec1eb861707a20f0c24281a5176206a428185450432369c0968dab152e1d0409242198fbe1f741e183d7034a2ec40d481650fc235a405b87d307a2082c4418301185e335c12f830b070e1b0c1dc847d043a0d8410c8d33164201fc6dd450382ca1f7c3ee87e11ad202dc3e9861b0c2e1544389874907661b0c441847d1a66115c25b44858fc21f8c04286590c5a105405d86170c22151c3018525024e16cc07143b18fbe1f74689808501761f843f183d70c36185c30883d507a2009406a89c9016a00d454b812d082a) (q (ReplayFast.packedGroup 6 0x1a7430d8611142e124a5eacbd10fc6188c3f085ef881a1962023cbd10fc61f7c31186250d3e1a7420984170bde07bc0f58bd5008e1fba5eac3c30162016c5e9c10f034117be5e884130fc61f7c31186250d3e1a7430d861107aa0f442f78109086a124c117821497a33b0431f8ea8979f191c40e4bcd8e163b425e5c63f1df91b063f187dd0d81256612f89cd12b12f260ff81ea978f180c3f187e10fba32243568c90978b19944814bc38d5a318205dc7e30fbe186c30883d5079602ea360cbc30d822ffa5e1c6030fc61f7460d86af183923ce31988f2978318a42f74bbf84ca13245dec91d0d852eee0bc837101cd2ede2ec836b02f12ed62e685b0976702bc5c14bb18dba14da5d7c375046d2eae10481ec973309b43654b09971a04c45844b8f849a093c13481ec97070e7c0d14b7f8ae615ac2074b7d8db6169c2794979847625e240cc81911992dee3d188090ef52d8e29884e296bf0af452a4b5988da0fac22784f70afe13ca5a9c2bd03d92d2e10081ec84e718bc107843515fe074c209827314a52d260068a949677169c52f41fd83fa0b6c0f64b3580322a52598c741108e04ea597c36f04ce0f62596c011152929fe3c787870ba229fa594cdd51ba60f6252dc2cb050115362a6811287c70f8c459886b089a126452d8416964f09cc3654b25841e0752591c7730e952c8609380e6963f1e6c2de88aa947714c451d4b1d899e104a58cc86b089d2c2e156829087c70f8c20c841514b7149c52d4b018a4e138a57fc62f041e10d432e4afb89c62be620c8ae58a4e105256fc20103d52b6626584b6947f00247cc41e9947e07a256bc43f20412b3632e8acb84da294a55cc547041a10542668ab89587002400987ec957b11b41f54ab9882a297c2198a66952f004c54ac7ed14b221ac49f4a91850a2a36446874095171b6c27984f10a7a299a544c399049d2a1e3c3839d0fa12a163c7878506da1eda541c1e50cc12a062dc83ea94ff0dcc3db4a7b863a1d5a53cc42f082529de1668284860710b420a42ff86060ef417f4a758a220fea539c6db085e10cc53384f30a1a187a538c62d269129be2bf84f309ee27e64fc83ea94db143c2794a6b8db6144c27884f307ee14f42138a6694d30f9c49fc93f089928ae3228a2a94cf167c30f4a658f1a1edc1dd87d094c314442784a5f8db613d252ed2eb07cd296e27188e111ba21ac975844d127e0f8a52cc9f907cd295e10482e103d9295614b828094a7133c3654a5188a2293e33d84e4949b0f3417e4a4b840a07aa524c01120dd291e367855e948b0b344ff4a43857e138a520c4f709c928ee16a801f020d01ce1f38073103222e251bc417082a126420c92f3089928c621683fa945f109c209478b8856104a3c4c78b0c4a1e224ccc1f3133128ae3218a2a945b001c4a04a2b8c7a478a514c527142d287614e8007125d286e42e83b894331b745044a178856105250ac65d0cb20c9c509c56f0ead28263168626940f4bb42264a05801e001c7d749ff853a0a024fcd2eb000527c6093805093d30af40f881ec93b304144eac8330e81272600887f4938f1fd4447828093871db4313448d891a0ff24dbc46d13e1268605a8072933f3dfc00490ea93370abc4834999800e070a4bcc2bd03dd255e26f844e929711442938499082d25262c98413082a126429384510cf623ba4a0c0130fe924fe20c8499082524f600880b5000a1fb440a807292730a74497c281125b4c0c0e3492985d607ba492c6dd05d60a52490c8b311f619f248dc00b03851ff636787fc922313f4271490b824e038a483c6dd06860a4a482c4e3263e0faa481c6cf268923fe239844c91ef0a1444888cc91df164c27346f3939a23c223ac57f08e903ae0d580ea898b131c26246b78d6e1bca05fc1ad017d20fe0d5883e91031f5c44048d98eb223ba111c7d70445230602d8c52856b0ad446c44a9835612a2281c5610a05097e3ed825e83eb1f5c0fa43f18fb20fc22abc1ab0aad22b618c8afa8e971f643a547498fb21d220b3c1ab02cd1f0e3ea87c28f8b1f543e247478fb21d1a3d0c7d70f4103160d780c4818306bc06046bd8fb61af2361c7db0d8504960d68124824306b4090411f835a047a091c1ad02451e8e3eb87a28f4f1f5c3d3479f8fae1e7a3d2c7d70f491afe3ed86be90af22b442b489f9206230242ec90310b91fa644f87e89123227c448484b913e212a40cc89f1031212647b8848902f23dc40b48d39236234a324c92f0c9123f64888924908f244442348fb9252242a40ac9291029202e49e880a8ad324e42b448f992722482324c9070c91182e482860a91e323fc30548a991fa182a453c8fb0c151fe647c860a8ad323c42b443b991520ee23f2c8a70771000e3f280028fd31fe400145a98fd2000a0c9c1a9032506560d48194818706bc06141978352065a23ec6690b5108763ef821c86f71f7c1bd435f836e11f2151c1b70545051e1af814688f306bc23c492b8fb624fa0cec1b30339058618f8160922f0c7c99d40d1836e034206ac1b701a9034e0db80d282f306cc0bc41a5836206920d0c1b103411b2e3f186ca91e7199c98847b78fbe1eda3e8c7dd0fa11d5e3f08756834706c40d147cf8fba1f3a3e6c7dd0f991f2e3ee87ca8f6b1f7c3da47b38fbe1eca3d8c7df0f6122960fb83b9114a21d649788749157) (ReplayFast.packedGroup 6 0x1eec77c86dd0cb2280421a8ed31cba28746cb44118d9e1b3477c87bb1de900c65e881e103d607bc0c687e30fbe188c312869f0d3a1f843ee861107960f0c0428c9108ea3bcc36786d30da200c4243808900ae0d1c2d5841088eb1b8c3738c370512245a0f0c18d17a21f843ee86170c2207840428c9108ea05a436686b10bdf04245e84475831a2f4423a81e1031a2f4408487e10fba324404286170c2217bc36986df0d633bcc29288bc8bdf39d41e883c305f6280c76941e183c21b5402386410c7a3a3a0f0c04704be011c0f086d90f760f5e3208e8e83c306340238bd107a20f0c0f0827d0dc20bec0b4841704be0f5c3208e748aab3bb43088ee90b56164424d43d78c461f7c3f186250d3a186c30883cb0786120c25b85ab00b60d2443b8c4905a31d74642425f8c823a4a0f0c18d17a21f7c0f083d70a96151c1688c4304be042477c43d797a206343f087dd07ae1cec23ac1091de90b460c680470c461f7c3f186250d3a2f44308854b0a8e1ac416887bb04be3bd42418f210b56164464242d19d263d541658ee284bf011c0c686230fbe1f8c312869d0c221eec3ad8ef5090616ac3548c8083c3063402386230fbe1f8c312869d17a21f843ee861103c205a4366873b04be11d441c86a9191632243ad82d119023b4c24185aa88eb3b7c71182c91d150b463ad82b51c320b24741425f8fc61f8461f86ad0bde30ea0f0c7e30aaa097a0c6c7e30fbe188c312869d03c2115c16886db08ea0634023861107b6185c29287970f290b0e1618c468f2f3b1427e8eb68f2b1f8c3ee8c7918e61ab463342d18f2a11d416886230fbe1f8c312869d03c20634023869f17a21f741e583c3068e2f0448b879708ae105c398854b03de23445e38ec50d6602143738c3685871f8c3ee82c3189d1e5e50083c307a20bec22b83cb07860d1c02f88968f2b0f2c31187df0fc6189434e81e1090e1a7c1ea82328dc31cc45ed85470dc111d60f086230fbe1f8c312869d090e017434f83d5079611d438cca01046511d623a80468d7b1b9c61946b19e621eec79a42d183c20b4431187df0fc6189422b869c88eb0f541e883cb07864cbc40e438d9da21eec76542d18c221b7431187df0fc6189434e81e1090e011c1e583c300be116c0bc834b179a1f8c30184750d6210420f0c3db0fc61f7c31186250d3e1a7430d861103c10b0e3568c4a8483015c0d0418d87b61f8c3ef86230c4a1a7c34e861b0c2206340f0c0810925063631187df0fc6189434e84870d3e0f541e582330c461f7c3f186250d3a1b3436986cf008e2f440f08a010fc609f40c6824104bf1aa461f4241831a1f8c43e8cc7095e20a20f0c3cb07860d1c15e805f08ae166c40f8810808f2f4431187df0fc6189434e869f008e3c6c4798ef1090e376c006824103c2097c76e8465058619147a2425f9d12097c0f542c382d21b543668f2b1e923d0427e82c284bf3b7410b84650fc21f7c12f8f410d9e1b447a48f2b058613dc29a8297039224bc73242c387d622e445a8891262a0a143f584e484bf085c7448939140239920f0c6230fbe1f8c312869d008e3c6c2438ddb11e63bc400684650db21b4c36f8f451e823cac27e83eb116a4c540f08e8903de0bac5b18e1e84832f4415e81ef1d1209040f0c6d925ad011e6b98bd10cda1f743e98611088a011c15e81ef1d12090436c86dd0da63d147a48f4105861b7c2d58f2b0b220b440f080b7010a321c12c879504a6247c35e41e18e321f840f08c8284833a2415e87e10fba23a441e854b0e75011e2228bd10cda1f8c3f0861104821c4c0b486d50db21b347958f490b563b747a085910936011c224838d04be1d7415a930f1ab217ac264895926b9097e1c687130fc61f7c6678d5b0e6213246a7825f0bd6244c9be935c88931f843ee80851abe1b9c3728087a6320a02023cbd1048205a479586d51e92164430884450b561f8c3ef86230c4a1a7c34e87dd0c36011c4e080870319011e5e886230fbe1f8c312869d0d3e111412081691e561b547a485910f2e1b6476e86cd1e8218442d584650fc21d7415a8285137a223c99492f1008e126422447978c2205a436a85ab0fbe186c4df8ccf010f1fbc04387310606124a24dc7e10fbe1f746438c83190a0ad63ae931c848311143f187df0c46189434f869d17a219b43f087dd0c363d145ea84b71c024ca45ec81d903de105c5ed80ed021a043c12082b513461c544d242b58cda188c3ef87e30c4a1a7434f861b088a2f5425b8e0126522f640ec8bd103de105c5ed80ed021a043c1208d730fc21f743e987970936128404b8961130e26344c4898b071a0c542b382b48f2f19b431187df0fc6189434e869f0c3611145ea84b71c024ca45ec81d917a207bc20b8bdb01da043408782411e8a1f843ee89b90e2a26ea15ac25904be244c48e891f26fa1e5a120c7e30fba0ad44678095117e0e3412b8091172a132435f8913110a0902467cd730fc61f843ef87d317ba126c25088cf01260c542b38b5116aa099435f891d113a240409185cb016a2a740448dda97bb1f8c3f087df0fba1f4c6388c6b18de31b426482650d7e244c48e891f26fa2d3418a85670be60e3c3cbc25312021e5c3e24bdb8c2e0f441e182fd0dbe15425eccbd91e892f562228bd5008d2f663228e8897ab2f5402a8bd1088a1f8c3ef86230c4a)))) (q (q (ReplayFast.packedGroup 6 0x215244bc00f07cd215630d80890c2200c424882c31d8222bc42a8896915f1acc04248558d5a215244bc6b3016d216e757849d1d510fbe24883ef07e64082161c0311d82216c018862f1cc63b04449803101123c5c31187e30fc21f7439a873702d2149c15e8f2705863cfc2c884e711ba4bac316862b0cc23bbc79c8419001e225627e83e8858700c479380890c4618843ef87dd0f0a1e1c398857f06560b0a385c88d05011ba6206866084bf00c479b40899d82097c0448eb684bf097c2cd862b0dd21e4c76246e98c2218ac30b80890c5a1494317825f0c461f8c3f087df0fba02143dd863f0c82078435486b31916352469e930b0e6a1cdc3748f090e16103454146e98fbe1f843f18d6307a20f2c37484fd195639d421082ba808f02143f187df008e31ba0efc59503bd200e0b680e88e1718ac7454663816e19bc042425f8fba1f7c311862104be1e14768425f831a15fc04486230fc21f7439a87370a4e0af43858f3504be3b8c27388e711220a043318e6b0c560a747a8425f8842097a385c7e10fba188c39b82bd0e6a149c2bf86210fbe1e1c96e870b0656200c06b84211c62382c43b805d1bd121de0be801902864dd408348038c46188406b87e10fba0bbc39b470b8c4618843ef87dd1129166e0188eba85874c3c76d41cf8f7620d2044c0311d76017c760859b0d521884385859b10063b441e183cb0696073c0bd82c300621f741ea80850cde19c43c980831812114c11a8237011218e425f8e4a9007188438588028b37166c310870b112e02da2cdc2c30c3621da0e7c1cf00be38da19bc3c3034a016c0d041cf866e1884385862300621f741ea83cb078604bc0d0834b115e02dc0428b770ce2166c5a181cf052522be310870b07860f2c097834b066e068476087e30fbe22bc3548ba916e21d7431f8f10839f073c11a48af8c421c2c44bc1690719224e31e8f3a90fb0064993487b96da2d7407a89ea90731d6c5bb42c38c421c2c1e583c300be0d2c310805f0e160b0c401c3d507a20f2c1e1859b107205a42108802907300c475d862b103d0b0e76082c307860f5402e824e903f3b441c6887b1d890cde310870b07aa0f2c1e1883900be0d2c19b859b00ba093c76082c3903e0b0a19bc83900ba0cda41cc61b1072151c43bc05d0971216e31f8f00907b19cc3388ce69073188c22f84f4866f188438586230c360f541e583c300be08340d1834b05260cdc41c82eb021a20f431788e300b2034c025864f009920f631183cb0a2613cc0718059033920e631184f101ba044a414c1e11125200e5e78ea88fff00c430d861107aa0f2c11b84951b8a11cc2ae8ec08fef128c76047f19e8a05a479547318dba1f7c3ee86110e611c6601883d507a20f2c1e182fd050e075c02a82368aab1c4c3e1448f9d76395c10d8dc488fb18441e5805500b605e2056c61b015a12da10fc1ab06c201b410f42c5858a182a1a8c00f07d5072e0ff81d2806300c420c835080631f8c3ef83d50796072c319810900621a7c34e848f0466280475483d507a20f2c1e18bce80631f843ee86250fc6072c319865b00620f5408483c30496079439b855508fa190c31e8f048aab1f8431287e3039618cc32d803107aa04241e1824b03ca1c642aa861b0962093c33283cb0786016c1a5829511b11c663f087dd0c4a1f8c0e586330cb600c41ea81090786092c0f287370cca1fc478841cb80620f541e186290e32072c12547198ffe119475087e10fc618a432d80310e3207945008659086a07c43ef87dd1006085c3fb869e9023003c4f748039b22395c00489ee8fff1f843f186290cb600c438c81e50fbe1f7434e87f78c4a1cdc765863d1d811fbe98f84e2856b1f843ef87dd194a329c15a8ca88f2f003c97947958c62189a398c7870f0a0d0c2d64719a65600c21c6c38d1d8111f62aa8f0d1e41035e1e583c301ae11f41a2470b8db622ba2dbc5b707cd1bde14e86f68aab199c3f187df0aaa18a433387df0fc61a74243803107aa0f2c1e1871904951b8617e81ec8d7b12bc12740318c5200c2358c527122102ee76c84211d0500c605d86670062189a355c6a918d502ee05d8665006246e205dc0bb1da1198e3208a011d2517be31a86268aab18a434f40bb81763b0224dcecb02d216aa224c7e30fbe1fda168c7df10b61abc1688c4886c7202445340bb817600c41ea83d107960f0c0c6866305da06fe320881c831b18f476540bb8eb217bc0188bd107a20f2c1b1838d0ffe06fc0f78ec5140202ec15d818c86c70f0c1e583d107aa24247578759068e00c45e887e10fbe1f7430881690cc61cd42d58eb7057a149c2c8885b261e139c473889105020a5c16884491d8a18c438442d18d5e0b420c6c7590c220f441e182fd031a151c27a80570b610636042875907960f0c1a387e10fba186c30b86110a4a16ac0c686030e1612dc02d859b10ee33ea0dfc0310c622f4431381bf0d120d8a23acbc70fc61f843ee88028823164427340478d5a322a018c0470062078635a86ab016d00c65e88109006106360c686bd18e90636372855480632f440f081ef057a063402387e30fbe188c312869f042e1a740188411093611d477a45558dd630d224dcef30fbe185c30881690daa1b643988eed0a4a3be476984170aaa114c24d875b18fa137c63b447588223bcc31187e30fc2) (q (ReplayFast.packedGroup 6 0xf541e58031046e186c30884950b361aac3f187df1d82123c33a8673088e34f2247c7e30fbe14e45c58133160d02ee1ea83cb006208dc2cd861b0c22125412f83c3068a09ec5e886ab1c6e123c2c981690175123e1ea83cb006208dc2cd861b0c22125412f86ab01120f441e18dc5103a11cc0f785590e32123a2b1c6ab0a260b0a2acc731158913a61ea83cb006208dc2cd861b0c22125412f86ab14be0f5e75b85931c6d0e1654d8b41026a2ce215ac6dd0db60ad219bcec100ff4b7402a83d50786093c30d84b700ae088c084803100fe220c35985a505a205f471b42d1940237a203fc3d50786093c30d84b70b362f4401886110d8201fc04183d680ff0f541e1824f0c3612dc414859a80fb088c084859b17a20224018861b0c220f541e583c3032a11f419b819d029a01fc03e85ad096e093c71b841709d20ff476086c107ae0b441c243d78c062ff41eb433788fa088c08486ab0b361f7c3ee861107aa0f2c1e18789029605e41a2807f00fa1b7412f824f1c6e164c19b84471d820f5e3f1860317850cde30d84b70b360cdc0be82d1167d0cde30d84b7006237ec700934d07090b463ef817d0a6619c45cb42c58e2a393215ac5ad068a1e2213ec0c70099088e0768336832b00fc768416192a2201c0b3410997a2186c30880310b36126c041c109092100fe5e886ab00621f8c30d86110eb20424248803f032a058404187bb1e7605a42d585631e4d05860188bd1032a00fc3ac861102c2088c2d541618d562f440188195007e05842c88f27044705a4449416180622f440ca803f07a20f2c0b08a011cc618f479d816908423c9c76d8859056a3ce20b0c6ab17a204241618031032a3bbc233846f007e02243f187e10cb210d432d87590fba0f541e88215037209f479d87bb016e021438d8223060a309446c81610dbe233c149427d832a2f4401881691e4e236418288591db5065601f861b0c2200c45e8810909220f543ac86ab0786126c3dd827d032a282c16181690b5623442c8824b119e0b420cac27d007e186c308803117a20424248849b0f761d640ca87f10b5605a41eb419584fa00fc30d861100622f44084849109361efc3de80890fc61f8432c86ab0fbe1f4c1ea83c30b0a165c3ad8d2b1a5e1abc35d86ad18c6345c12880af081a02345c68d21035206542ac82c48fe3126c3f183d50786348c357824b18bd09f601f861b0c2200c45e881090922126c3dd827c8ac716443548d228937198c041427d9402186c308803117a20424248875907aa0f2c13e82350936097e3f187df04be304c611866f18410ad615d829d056909f601f861b0c2200c45e8810909221f8c35587df0b22158c0b488d104f9158e01f861b0c2200c45e8810909221f8c3ef8a0b04fb020c3ad86a91a55097e10b87e30fbe4b542b1403f8c3618440188bd10212124404487e30fc2196420c865b03e21d64355825f007e09f442a846d1cca1fc440884dd0b22085c2d5856290ab2f440848ef084fb2f440848ef10fc22f4412f861b0c2200c408484910d561f7c236808310aa186c308803117a2042424886ab04be11b404187e10fc6022432d8659007e10640f88e65102219c438a8d28807f1aac5e8810901121f8c3f08659086a196c0f884190c361844018849104be280413e87e30fc21f7c7a08ef11b463a243c9846d001200544db8d2b1a5e22c4405803f007a191418a8567099209943a482d7139a24c213eca0117a20c1413e8a3d17b1236635580311e4e164430887590b562f440848eef0c3612443ef87dd0c2e3ce429284fd1a36351c6a282c30eba233c679485981121f843ef885891a300c4793846d1dd9233e1e583c3117f015c1a548558e2a34ba374c2c905011aae3748f1b10aa00c478b87df0c2e18441e883cb140204247308ee90d5618f4790816908421b543668f150a4a3b5c7928f1d05761e4c14e84fd19451aae30d86110062042424880890fc61f8432c865b1e36215478b87dd0c7a078479087370e6a0794206932d0d661aaa45ec7e30fbe02dc645875b190122be2a582fa90ab215473f485b99f204c458b48558c823c6a398c1331679158e3f187df0ac50b0e1ea83d107960f0c3988473198a11b439840898586193c044473180623bbc2378dd68abb0bac08840898112157475746e997963c6a2aecec10c5e0f2c1ea8031046a166c30d80890c2218b4248873108da1574209846d0c5e0f2c1ea8031046a186c04486110c5a1244374861b011212dc018862f00aa123a2aec61b0962216c2ae47318c5a3a8238bd30103891ba604187e30d5230521f7c59309c90b0e7608731010a1aa4398885517a2188c3f187e10fbe1f7469e82c30dd21cd2161c7df0fc61cc442a8d3d17a20b0c3f187df07de34ac31687df0fc21f8c6b180850112282c3308717081a35421f7c0890062186c30883ee8e6321545e882c31d82022431180310fc61f8430d86110c5a1244398862b0cc222bc05b88bd117e34a468a840d1a3e1c5c76548bf811218f450548bd8fc61f843ee86170c221cd40b4840d0a4a34ec68a8d3508da1b9477948af8c3602243088031092219bc35480828e632f441618089115e1cc479287930c563c72457cec1011218f479047318fba1f7c31086230f0e0cac3c2857f01121f8439a873702d2149c15e8f150e624c3c76b48558c5a) (ReplayFast.packedGroup 6 0x165427347d3886a104a1afc04b00a213641af47bf930603c44b547bd9cfa0b5470b448f803a127c24787ec80e711bc03947b1879a0f1418b81d526da07422b6c051009615b43cec4d900fd1d9613284c905ad1d1e18a85670246287c061446b88ce11ac4544731862a1d1a38dc01b00223ec21cac6df0e360a541ca81a28e370e6c0d147198b2a1392360c1ef03da0a4414a839304d20c7c154807c8ae715cc2b58414845b183c25b4227845a089c03e422b844a08ac03e46bd89c61aee98f83e8843b0dcc10e46ab8cd20b0233dc2f103dd19ce29784e28cc707fc3178adf03aa072c319c1ed07320c5c018461f863607b230dc7b10f6e17443e8878e8c2f17443da4611873a1f3a303c26b014e034a301c4fd08b117063c4878f0d9e1eda2d2c59114a1166e1b187a28b0b202c45883e886df07fc1b745638baa01fa1b7c1d306de07522aec54b02291566158881a8a67164425a45298b46297a274c20b03d5035e2b680d68977128c22844b588a2126e33d84e6891f21ac226447d890210a403f447586320da20d2c39b021e06921b4c26f06d201f2238c2010cbd11860db81b508c111a60d881b50ab911860ff804a88bb06cc0da876488b30fac224d31f09c9111e0d981b501c510860db81b1036a29f44b5809313e90f660db81b500950f5636f84f087a3176c3d943cb8c66144c1fe83fb09e610f406b41a18dba0a4a0aac39502aa06821e1ca7b0e4e4c8a1c6c72d14f50d3e1b78369078a0eec14982fc869b17f430286070eba0e0c5bd430f8a921b5c278430b8ee20882182c30f0dce1d1a168c39d0e661f32161c64f0c4d0ad652387b684bf05cc07042418a96105a111c9a9024108262d186db09e507862e785d509e506fe3068175032b143c07480e30642248a0c8c20905c607b2018c031165d06360188a6a82d300c4539416580622ae208ec031151504260188a6681af00c418540bb80620592042c0310a5101fe018861e80fb00c41ec403f869a0eec1a74031807e00c433483d507a20f2c1e18ec10c8218f440e8ecb0842035a018cec100fa00c4366818c80633b1403f80851da200c43c98eba80ff00c475d807d071a1b6476083cb07860d1c3668ed1007e0f5422380bb0f2618fc0f086b31e1201fc35e88ea817702ec01f807d071a1b6476083cb07860d1c76887e30fbe0f5403f824f0c7e1acc69e84af1d5102ee0f08ec0816f216c5d140ad82662bda03ec0311d7601f47604089896a08d203ec0890c4e3b4403e80ad0f261d6c05b86710936198c04487e30fc21f7c76287070e12196427b829708320fb475085c113c2395a056c1e11da201f43f5857f015a3b4401f87e30fbe0f541e188bd19fa093c02d8190815b1aa4042407d811200fc03e862700621f741ea83cb0176207c1c68305016e021424d82350ce202b205dc07d07aa0f441e583c3084206fa03eced101121f8c3f087dd07aa0f441e583c3068e01f43c98085071a1cdc32081e10d5220744658448815b1164612408391220a0a03ec07d1d8901fe22480b680fb022401f862708c2022401f862700620f541e589e1046a117412f4047801e1e741f4403f832a01f42cd86ab011200c430883d507a20f2c1e1804700aa016c11b803f08e612ec16183fd0a2616b4594859304bd00fe0448bd1008e016c03f862707aa0f2c0188055046e11f42cd807d007e020c10692db01561e0c0b48e368107011c02d83d5079600c402a810880ff1f7c3ee861107960f0c15a404797a201f401f859b0fbe1f7430d861107aa0f2c1e184b7049e083404192dd0b5a01fc3c48345015a126c35786ad18ba19bc023408380ae02ea03fcbd1007e186c25b820d07aa0f0c127807d00621f7c3ee861107964b742d68789068a01fc11a8083015b24a4744408380c20f0c1ea824f0c3612dc2cd849b0d6614cc168407f8c222f4401f861b096e08342d6859b00fa02b4355407d97a2186c3088031010500fe708807d007e1f843ef8223175a0f541e580310b36123c3f18d630ce630ac11b83c300aa01e423a824f138a38040488c8e807f166c247807d17a200c43f187e107aa0f2c3378675184e08d457f80ed0fc201f43f1848f0b3619bc1ea83cb006219d461382370c2e0f4449184e9007e01fc6d1403f835a1f8403e87e3091e166c33786ab08e211cc2348663007e1f4c08e8241174e17cc1c789010c16256c42b87c50aae11d423e8b1a848303b43f0807d0fc6123c2cd866f07aa0f2c0188675184e090411b45398be60e3c43f44e98fc61f843ef8a8f0cde2a4a247cbd10c3618440188083091d11d603e861b07aa0f0c25b824f08e909061e18240891f01f42cd849b0fc61f8469484478d523b021ebc4fd12090cde55680f113b50b165828b890262338a084c2370c36184424a859b0d5616b4056c3d704bd01f60768109044601f419b8195015a016c05dc61b096e37bc2cd86ab0fee1ffa056c3d5079600c411b861b0c2212542cd86ab01121f7c3ee80ad0f1216b405d81690586158c1fe41698fc61f7c0b482c5107a3392162c7e30fbe2c243388b8b02622c1a0b4cc05158a04c459e40bb97a205a416240ad80c24b741ea83cb006208dc30d8611092a166c044861707860d1436e86270f06097c27480bb049602b4210855109e638dc1ea83cb006208dc30d8611092a111c2b18558888f))) (q (ReplayFast.packedGroup 6 0xdfc0da8a6303662bc40db89ab03622dbc35381a70792184c1e983b90ef628d4275889d12b6202443a8cdd143a2f5c019850319e623b43db885b0ca2172c0fa81f919ea06e42648671018a301c0318238943b022451e87c106fe287251ec1b116de06cc1c78387097e0f9465a47c18366022457881b116de0f24309835d06ca32643e0885a943b06d453181b71356069c1dc895b0cae33724adc89d0aca280a476c6e30df6216c2e587a286ff06dc4d5826104ca2f5c3298cf481131a9c0db81b1034e06cc4dc808902620d5c4c2837f0bee18142fe85610ab615942b38b9b173a2e045d087490e5212fc41d886104a609841328b330caa2e7a430c1b10622195c599483b8c320f3c0d8895d12a61f0c38987570dc61bec476472987821ca43e84749836206cc1be838316c213061f284be86ff06c40448131036e26141ab89b9034e06cc1bf8b33006609841888749097e282c5cf87db09920e9c1be8b6107ca2e84510831104c200cc0d881b307920f4c0318067070a049411c883b0372218426043a786220e9a3a4c9b9062206dc0d88131130a0d5c0d387d507060e9a1bfc1b1011204c40db898513721a9c0d381b30792184c3a4837f07520c2418a830d16c22e845ad8653173e13241f284bf0e561c4c3968b9d0bd61f0c4ad890113761f0637e87b68e5706c40d9813107ca12fc0db898509920d5c30c81a7043229ec4dd8ba30f121b8c7a987a3129e25444e689010f821d921f2c3c10e561f421bfc089026206c41f2837f06fa2d3c5b081e583ca0f4c1e0824a8c9f1e643db43e5811204c40db81b1130a18741e983e504ca193a1f2c08902621d240db81b1130a0d5c4dc81a7146a28e45018b8107ca195c5d048ed8f462e8a1f2c089026206c41f28b5b137206dc4c281a70e920d5c51a8a390772280c5c08655173e201c12988ed12a60f243098a1d0f6e1b8c3828b9b0b8a287a1f2c1a7011204c43a48357146a28e44dc83e50249287e09281630a0a009c0168a58943b02241ab81310d4e06c40d983c907a626ec5d181f50f461b9c3388b5b070a286e0e48234940700d4092474983621f6c3ec8b9f0ca62e821f2c1b1011204c430e83d307ca1f6c327c6cb173d0f9604481b1026226e40db8985004e00b43f488b9006a2e0414b83570d4e18640d381b30c3a184c1dc880702c60b143a48b9b07ca0fb477b84910c9e19a43138a470db614923a4c1b3036a13dc072408983660f2430981b50e922c5c3db808913eb1bf437d80e4874f00cc13083a7024902260d98749162e26e458a83150ace02224f0c7150f8502260d98b150fb2184c1e487b70dc606c45578381036e25dc0d3861d07a618ac3a586cb126a2c4c132825306aa0d4c564808915b51e661e0876f0f021f423a4c1b103662abc1c081b712ee26e430e835913c22c5418a85670f3227d43c887890ace0c543eb81a70782094c49a87490e261f423ccc1b303621a9c1e08f3d14061f3425f81b103662abc2f987d7036e25dc0d38a0b162609942648253115624d43cc874a941718741e986ca94071f5c0d981b712ee069c30e87130e9224d412989f584ba09945648b27162527863c889b913c21e244fa4a018dfe2c3a4fac6a7036606dc4bb89ef1b5a00d40198afd0cae2afa4f7c1b7036a27bc32b804a93df06dc0da804c93c30f043e881b103662abc4dc81b50e561ca4571811713b703c470746a787821d643e786a6938b06dc0d8897f04ca2dc24e0c1b103662dcc0998af4815b06c40d980ac937f06c40d981b513a604cc4f549bd962a04c45d049bb8262172c5d149b9836206cc0da89f7026227723bcc7d9062a159c3bc46a78c260f243ac87b5036e06c40d9861d097e26944d189ab137226ec12e82650d4e2c9c67a49bb83662bc430983c90eb21ed467c85cb06ca06c45b785f3071e06d453181b713561f540d389bb04a625749ae89bd19ea1c5467b865119ba131c2b288aa937b069c129891f036e1d944d549bb83622dbc2f981b514c606dc4d587d5034e0c4418a8bd719ee194c67a84c90cae0b5c66e891d0aca24024dcc1b1036612fc30983c90eb21ed44d289a30c3a0f4c36586a919e926a607883091436065a4d2c1b103661d843ae80b6934706c40d9875b015b02b45ba444b866a165c42787bb089526362b9807e9317104c20b84190a4e1af219dc33b052526260d681a90a5e04024c3c1ab03522cc228ec5d302f1145e28b851d00fd25ae01187e892b310542668416926300040be80fe8f2b1b343ca491b86ee099c11949098daa19943c748f38fba165459b48eb8cca1b3c3d4878c91d3004425192f891c7233422848d9852e234627b80e8919f19a454244758722075c23a8a0c9197141c81048c789ca231c3b448bd885618b432e48af8436246a449c63f1bb1220e29881ce90ff0f3c0d883c1036a0444457811290e714c4987485990b23c2c3228e7890b3191c3218e8c90af0aec07248558c3a184c50486270c52125a426c419009920a6414883d8c8e18fc74348299e06190473c481f8c8237fa25ec1b1036a21ca0c9c74d0e11059e0b38193097a21322dbc00f0b6d0e9e51c8a3484470e9c1d482230171206e1b287a28fff18ac3a6865e8fef36243228da88fe31b4c14847eb8efe1f3a3f1c2070c3e014a303c4d10c0d1f8618f831703d91f7e155886e8fbb) (q (ReplayFast.packedGroup 6 0x38d2044c1b10366056471a81e50366022405e8137036e06c409a896d14162ac426482650fb606d44e586a70c320f3c1e4861d0c2608e43db8ab50b7a0d6415a84bf0f120e0c79e8f470cde1ab45538aa9060a15842ad85650ace2aac5568aa515660fb43ab864b0e4a11542484305836206d40d989cb0c32069c3fc88ab26fa0c2418a87c315422acc3898a7a856b06cc04480bd026e06c409a82b5153e184c1e487b7156a0d642de81e5036e25b45058ab1099209943ed81b513961a9c0d3861d07a60f043e887cf05ae1b543c688a711e219a440485f90f4a19bc3388aa7070a125411a8063039203140198a98856b02f40d88089026e04d40d9861307921edc55a83590b7a07940db896d14162ac426482650fb606d44e581a707820c3415a87d10e260b5c45488ab0ee60df41828aa107ca2aca16bc1b3036206d44e5855b0ace2ab43948ab2856b022405e8137036206cc09a861307921edc5058ab10d4e12fc3c486a91e8d08e60f281b3011202f409b81b7036204d44b68a0b1562132413287db036a272c35381a70dc608e455a85bd06b21e8c4a889010ac2156c2b38aab155a2acc37f8729153e12fc186834c84731b8c0f281b3011202f409b81b7036204d44b68a0b156213243ed81b51396069c11c86fd0e0a2acc55583150ace16e459188a88473184c1e487b503ca06cc04480bd026e06dc0d8813512da282c55882650fb606d44e586a7034e18741e983c1153e0d4c1868239097e17041c186690772094c275895d0f8a1abc54e824f011a11e40318495046e2a9c0358384847306cc0d8861307921ed436781b712da13240da89cb034e0f043e8876f0e26189c24286f915562acc2dc877883cb022405e8137036606c409a81b50792184c1e085e10bca16342c585e3155a12fc55487d10f9e1cbc11c86690c4e1e343db87010e06039205ec1b7036218741e981e512fe02f426486cb16e102f630e83d30d9602244df80bd1382159c0d381b10366079455185bf05ae0ad425f85e5120224740db897f16e21aa43b242b5811226fc05e89c1036206cc0f28aa30b7e069c1e082b50fa21c4c3bc437f86b6049215ac089017a27040d881b303ca2a8c2df89bf0bc216342c585e316da2da42b381b10792184c1e087d10f9e1c4c39782390cd21e3431387b70dc61c04398872116d508e630e84b10a8a3c4a05ec2d70362079404481b304720ad405e85e10bca2db439484be85af06c40f286a703660f2430987d50fae35e425f864f16e90ad60d881e5036602244df85610ab615945b58b6d16ca1ca425f82b50ca227140d88b71047206dc4bf83d30782195c59580330622031441284eb10ea24740fb82d703b21abc1258b46856b06c40db897f03662a8c30e861300c601a43888b66847306c40db897f03f313242638b710ca22d9205ec089036206cc0f28aa30b7e06dc4bf89bf034e2404453860b12a221e49ab938906b602f45b886530ca22cac5b28311140502f604481b10366079455185bf036e25fc4df86a70792187430986b904ca0ad437187b7015a07d4337867116ce0e140fc8b6b017a2d5c18687451406018c3888b64817b06c40d98aa306ca08e403180bc84730f2430e861307a608e424b862f03920fb432e41f9836206dc4bf81b315460f241e986eb0aae2d5c0318239037207245958033062207e215ac1b1036e25fc0d98aa30792184c40d8b750f6e1bec37e8b6b16ae0c341ae8a03143d079604481b30792184c0da81e50f6e0ad44fa89c0856b06cc04481331416179c0d882b5097e1f5430983c903ca1edc37187b50b8219a44df83150ace188439f81b7036625cc57984c9034e187430986590e9624cc48085bb0b722ba49738aec83cb06dc0d98089026625cc5058af3099209940d882b5097e1f540f285e7137e1a9c0d380ad0f1216f479e837f13820c542b388ab12021e6c499874a86ff06dc0d9897313de36b401a803315ce195c55d42b583660224099861d07a60ad43658af2856b0794044813303660f043e887cf0e260dfc4e0838b0b7a2bdc3b782b4871702244df81b7036604cc4b984c90bce069c3bc437f87821f440db81b3026625cc26482650fb6179c4df81b1034e0f2430981b507ca1ca456e811715de03c41848e1b0ab61d343db8e21163e02b215ac1b30792184c2de85b915ee2bb424287b683cb06dc0d98089026625cc4df81b107560e3c0c1817f07160e1c25f8acf15ba282c1f28af3138213243a3803303ca2aea044c0890c3a0f4c15a86cb19e90ad60da808914c60dfc67b8567062a0ad40d98af1036e26ac0d88b6f034e0f2430983d304ca1324281885b0f6a1edc29c818706ba0d840ae8c99180e28840198a1b17ad14e60d88b6f03660e3c3cc84be830f061c264826511560ee40af84eb113a11e40be8120830f09940c3450384ca159c18a83650a06061e0c3818107722274090450386ca172c26482650ace0c54455817f017d0dfe15a8089036a298c0d98af1036e26ac0d88b6f0d4e18641e781a70792184c3e0837f06220c241868bd7196a326432983e519ea12fc26485f30a061edc3ab865710b61c4c66e85cb0aca14e2281c1b514c606cc57881b116de069c37186ff0dfa33cc42d85c50ac2166a15ac08903622dbc35381b30792184c3ea87d71af212fc42d876f05690dfe0448a3d0f82) (ReplayFast.packedGroup 6 0x25444a3937d02be17ac5ce872d006e1cac2f1415f836e06c405e80eb026226140d3890109921f0c2f18713006d057604486190792184c10c86fd12121eca0a4c1b7036202f40758131130a0d5c4dc80890cda069c0d987e50ef60ee446989cd12b605241d3815d02be22ac4dd85c9058a1a3c28085e282bf02f4075813103622ccc5c080890cda057c35f86550bc5057e2fa808d036202f40758131036e2614044866d036618741e084a7172612dc25c84450cce10345ce85eb097e1f3c3e886d50f1a14e45c4806908f505760d380eb06ae1dec0a4825312a61f942fc81b7036202f40988985011219b40d983c102be03042fa806700d20e14162869b016e1e943ac8238829306dc0d880bd01d604c44c28357011219b40d984c309920b142f18693070a019c18540eb817a02240db81b1034e06cc0da8b6f14c626ac0ae80eb029207042cd87d90ace060c475837d097e0e3c0c3822319e9057e3f288ab0bf2057c0604183836a298c0e0859b0ace1f640a4815d036e26ac0d88b6f017a02240d381b30792184c1ae8cf50a060994264818719f20e3c0c1817f0f6612fc3a386650eda00cc01a8bd7058633721aec1b116de02f404481b307820d741c784bf07871f3c3e883b58daa4c8a1aec1b514c607042cd8567029203ac0ae81b7135602240d382238fb219b4440874b19f224d4348825304ba301a0e0c14901d605740db89ab036a298c05e80890cda069c51e81c11aee140467a86530ca22f5c02980331b49070605e8a3d029203ac0ae81b7135606d453181b116de022433681a7036623ac1be84bf0faa070467a8265030e094c2fe856112a633cc3d386fb19f107060d881b3017a0224475837d0cde12fa0a4c0eb02ba06dc4d581b514c606c45b780bd011219b40d381b3076a0c2418a830d0b32166c64c83e5097e17cc0a486fd0dfe02dc67985cb0ac21e9c41f895100ce01a44808c07058a13243498cf4829306d453183150b360c242cc831117ae0ecc04486190792184c32983c319ea1ecc23c80b681d706d453180890c320f2430986e3038233e43d980eb06120c542cc83c30b35048636d862681d706dc4d580eb180e09740ae81b514c602f40d381210c0a17f42b381490b36201c51e83b8824302241e486130dc6070467c87b30cca06dc4d580eb180e019c12e81b514c602f430c81b10366131466e81210bfe17242e28a21058a33cc01983ed17ae149436d82c2824306dc4d581b514c603ac60384c519ba019c12e815d03622dbc05e81a70292079c4288807006628e45eb81210cae05fc2cd87d9077107060db89ab01d6301c033825d036a298c0d88b6f017a172c0e0859b0ace0c54254817f044507060db89ab01d6301c12e847919ea1f5c0ae81b514c602f40d38a3d0ca619445eb8cdd0622256c1dc40eb82ba06dc4d581b514c606c45b780bd01120d7405b87d70b9607041d9826104ca2f5c67a86530d26166c6718567098601a405c80eb10a2060451c812083830d7405b85cb036e26ac0d88b6f011219b430e847919ea1a4c67184c300d219c42fc88d3018211ec0468093038119c60db89ab01120d7405b847919ea1a4c671815d10a6058a23cc5cb0fae05740db89ab036a298c0d88b6f017a022433681a70366140c264859b147a24ac48e891f139a13ac129867106122f5c2cc865707ca337425f85650be623c21aec15d036e26ac04486910d3633d467180690b920d7442980b886bb06dc4d584c904ca0224336861d0bf2234c4e6847908f61afc04684a30383111425b8cea82bb02f40db89ab036a298c04483c90c260ebc1b0815d06ba0d946038c9919f21a443438cf50d7200cc01a81c117ae337437189170f661b7416146b9836e26ac26480890cda03142758bbc8383301c0448687193206dc4d581b514c600cc01a802d004e2f5c66e87f5039221a40e082c30dea399a1b1c7a709860d8a280c26509921402357c1b3036e25dc57880bd011209741328ac90d22178a356c68f13451a9e26486f31255193e05e86a7011223ac371866d036206cc0da837d097e27d40d881b315460e3c2f381b712e626fc0da80ad134616f43cf8947129e4df44e687c30e2624ac57986530ca2193c55d46a7811223ac37180bd0cda06dc0d881b3036a04d409b896d13960df425f87610bca0e0c34a8ab506b21e844a3894f26fa27343e1871312562ac432986510c9e2a6234ac1b5036627d2150c1b1036602f404488eb06fa12fc557838113721b8c0d3832f134a0cd437e8adb061a1dec4e882a08bc706c40d98b1302622e7a01bc1b1036602f41e087cd097e26e40db81b50ca6194402986950bc600cc01b89ac8d2b06c40d98abf02622cca337c74d0cdd19c60198311018a0574129466f836e26ac0da8a630ca619445eb864f80a600cc2f1cdad1b521eec6d0459b817a166c67b40b7817a06c40d980b68b830e0c3e1459b836206cc4de4599817a06c40d98cb516ba04cc56e458d853a2394271458b836206d40894557811219943c6878f0a73199434a89c289371db45044497836e06c45c989b5012231a2248c01925f1121636b859888ab06dc0da820f00950eae0db81b5087e01321c5c20f03a50df61e087ce869b18ac3a68658860b18ac3a6865a856b126c22742398f9e07960f2875f0eba2e920f2c83916dd02f60d881b302b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x58e0db81b312e62aec0198261062220942758a39123a1b0c579865115ce05262b28124816f00dc0758713017a06dc0d881b3036a04dc4b689cb02922a641888261006602dc558865100a62a946d08565098e058c43c81f7030a030c4128a39024906160ec81b103660f4c1e0808d047e094454e4163836606dc0d8896d098e06d44e585650c3a13ac44f80c3084602341ff84a509722aa205bc1b1036a06cc05e8037026e272c0db896d00660224336892b122624749be80b705ae12fc3b085c0816f22741888124811f02f401b8131011219b405b865702c606dc0d881a7036626fc4b98aa315e62b9c2f387db04ca13244958565006a2474275889f1202030c06284250b7616e4047800d13f1058e01b80bd011219b40db81b1034e06cc0da813712da272c5588aa50fb60994264892b0aca00d448e89cd09d6227c06180c50846109400e800d0fd222e40a488f10b762a020a4c037017a06c40d985e50bc212fc3948aac826306c40d989c1026e2aca075c0370c320f3c3278756816f06cc05b865315e902de01b80bd036206cc09b8653156500de05e81b7036600dc5788977026209841328abf0bc605240448037026202f40d98af1036e25dc13285e302c61abc05b825d15921a4c58285c709861a343418261157e095c56a83b3076e06c455781b513ba19b40d383c10ace03ac09180ed01e206045718901115a25441f881c115b503ae01b81310d5e02dc0d981b712ee09745648089017a2bc413285e30d262c142e383af0cda20dc40480eb0f49060e0be81851002048a0b1c1b3036e25dc1308abf036a277401a865515f904c60d881b3006e061c098415d87a60f04127413182c606cc01b8af1017a06c45578381036a27740d383c90c2604c43ac832f0f661b8c1be84bf0faa0a842cd8567062a2c8c51a4131836600dc57881b513ba06dc4bb8131006600b40138abf0fea21a40ae835506a62b240e18adb039239520aec1b5036600dc4ee8163036e25dc0988033157e00d457e86570b360c543ec8af103622abc1c08089034e0ee451a885d0ee6057433281830eda0b0a0c1c0890cca06cc01b8af103622abc1c081b513ba02f41e781a7078212fc484878f0be61b740cb89a901da0bf4571415d836a06cc01b89dd157e2bf432b859b062a159c1e486130f661b8c3a5413182c604c40d9803715e206c45578381036e25dc0448619079e069c06184eb02ba08842cd8757030608644758adb1af20d4c1dc4221836606dc01b89770262030c275816315e206c45578381036a277404483cf034e0f043ec83150e8e0ee407680f106aa0d4c5718ac915b60bf4343869703830a24313415d836606dc01b89770262030c410937d09d62bc40d88aaf070206d44ee80bd0e2605742cd874701e203cc0c08ae316221f0c39984be82bb058c0d9803715e206c455783810112069c0c181c107720d541a98ac915b61a1c34b815d0e46189a0e0c1b3006e2bc405e808903621f6c3ea8d790bc612fc332876d0d16189a0c1c1b5036600dc4ee8309061a2b8c56d83e502b9058e09881b3006e2bc405e81b1155e0e040db8977016e058c2fa85c70b860b1458780eb030612fc3c481c10472030c410822126fa155211cc1b5036627740db8977006a00b40138afd14b2088e1f68ef6844303ac0d9803715e202dc1ac87d703622abc1c081b513ba02243368619079e069c41184eb10120ee43d083150dc61d5c2cd41c1836206cc01b8187955e06dc4bb83d307820234048824f15a9060e0d981b1017a02dc0b185c7058a0f043e887cf0daa155a0b1c0b702c603ae3ac83c1036206cc05e80b7006e03ac5784163836600dc57883590fae04c40d88aaf070206d44ee80bd011219b430c83cf034e1e944a3895112a64df41298309062a0c34571859b15b60f9425f85f30f862404389856114021d5a098c1b3006e2bc40d88aaf070206d44ee81b712ee02f4044866d034e18242ff84c309920b142f186930d1e02dc0a781310f4a254c1298311062a2afc0a4c6530b3504c605e81b103660f043ac80eb8eba03063e784be806f02f4044866d036203ac4dc81310292058c01b83a906661d242cd8567018202dc4dd81f5129a28e409280bd01d604c40d881b7130a26e40a48163006e0ea4044866d066603044dd80b703ea25444ad8b81129e27340198b330caa24ac2f140c1817a03ac4dc81310292058c01b87490b36159c0d881b3036e26141ab80890cda069c30e81830bc613240c383850d362e2403485c90382247427588d51202030423d84a1011a111425b8b92838306dc0d8898509921b0a0c3c4c900ce08843b889150d85060e0d881b7130a06cc34786911712022c0348dc282c706dc0d880bd01d604c44c2808903661f6c3eb85e317461a3c3488b89011601a46b54149836e06c405e80eb0262261404481b30782097413283850bc61a0c34881490f9e1f440afc6d50f1905260db81b1017a03ac098898504ca178c04481b304ba0e143498b890d2226ec05b83570cda07940fa8951100e058a01bc1b1017a03ac09883571372069c0d983c90c2600dc2fb85fd0ab615842b38565173a2e6c2cd8b810e52218425f825310761d644d286fb0f6500de0d880bd01d604c44dc80890cda06cc0a48309062a0c345b0859b16b60f9425f815d016e26ec3c489a503ea) (ReplayFast.packedGroup 6 0xd62b0803483eb172410f41e78c7211d20f2c42708f9070e1b2883e838300844c4418786321ec20c1c005134105fe2e5881a82c718dc29183fa82bf1b7c27a414f803a1c6a0a4c43b119504d6317847082631b7c29b402d8c6a00b2092c39b17a5048e31a9350823f0e8c3e6411788c2198a075c56f0719031636f8294818718ec1fc40c18dbe0a4a05fc5df06f502f626880d2816f0ddc2eb87b4815b0bdc0f7408f8db20bbc14840898ba21eca01bc1ad061a1dea016c22f03a5009e0d881b30782022405e802d097e009c3e787d10cca057a013c1b1036602f401684bf006e009c09b8135011206dc4b6837d0cca1db429c8627154e1a5c1c2808b00d6370a016c08f017a00dc0138135036206d40d9813713960c542b381b712da1f64044866d034e1d842f28383005a2ad42de83590f4a25444a9890104a6130c264825d154e2ac43498384805b009c1c18037011e02f409a81b1036a06cc09b89cb062a06dc4b687d9011219b40d3802d0b762a9c347869b15620e141aa8500805b022405e8037004e04d409b802d070617943b0808f036206d40d989cb0ace1f640d387f926fa2782016c1b3036e06c44b684c309922a9c3478ab0804f023c3ec8037017a02240db81b1034e06cc4df8567062a02dc4758027026616fc4bf837d097e179408b8037036206cc05e8089016e23ac013813306fa12fc2f281b712fe16fc371808f137e159c3ec81a7005a130c4808933018100b601b80bd004e04cc0d881b3011202dc475837d097e17940db897f0b7e023c4df83150ace1f643368b67005a04c40d881b712fe069c5b884c901d500d60928505271220da016c1b116ca06dc4bf85670fb200cc0628b2a804f022405b88eb017a00dc4df81b7036625cc0568035005a009c57380bf0b7616e42c38ae914b2088c57640bf806e02f40d881b3154606dc4b989bf011202dc475837d097e0e3c2f386e3011e0c542b387d9034e02fc0618933126a240412984c309922ba457986930d1e053a061c56701831c5439840bf836606dc4b980bd006e26fc056803515ce00cc55d82650caa2bca056c1b1036602f404480b711d60df425f80371546179c0db89730dc6023c4df83150ace1f6433681a70182030c57980bf075e097456086930d222ba41b180ac817f06cc0d389bf036e25cc0d88aa30bce030c579838f023e130c05f86ad15d1030e13284c9023d030605e8089016e23ac01b85870b0604b479940b7836e06cc01b80bd016e04cc4b989bf01120f2430981230b7a16ec2dc8583015a2ba457687b30d0a030401981491575030604480bd006e02dc09981b3036e25cc0608af30cda030c046809102ba2b3a0a4c1b315d206dc4b98035005a009c5738a5905860fb436d8eea818706dc0d989730992099406184eb177d048e0db81b3006e02f405b813312e6030457985e7011e26fc2b387d9011219b40d386a6818306cc01b80bd016e04cc2f3808f137e159c3ec8089034e058c0608abb0292182c1ad81b7036625cc4df83150ace049401a8122829300dc05e80b7026606cc0608abb036e25cc26381238caa2b9a060c089017a00dc0998163036e06cc4b985e7011e26fc18a85670fb206c40d383c10292130c574868f015a048c3ac875b0181048e09981b3036e25cc0d389bf0bce058c0a484c315d21a3c0568693029e00cc130866d017e1e940bf894d1472048a0b1c1b30b7a16ec056868f15d105260198261023f060c3058307018502fe0db81b312e619b40d385ff09862ba4349868f029e02b412989530f4902de04780bd006e26fc18a8567011206dc0d881b312fe2a8c2df80b7165600cc08f80bf098613245b38b7102631a4c1c2836100ce079a08fc1b1016e2cac0db897f011e00dc05e80890782047c26184c916ce2dc43e887cf0d021a3c0af411f937e06c40db897f006606cc55185bf062a159c3ec866d034e0f24309837f12a6182c2c781f5015a1ecc3b69322816f00dc0d881b3154616fc0db897f011e02f44df83150ace1f64044866d034e02dc25f85e5022e03145b240bf817a00dc0d881b3097e047c2f28aa30b7e023c4df85670fb202243368619079e069c1e48613078206d4480895103ea02b43d9866512121e3c36e86db017e03b417e855110f5047e1e486130eb21ecc4d140c5836206dc4bf81a70caa031208bc035098e03ae1bf860a816f02dc04440c58d4e2dc205bc3c10785023e01b80bd011219b40db81b1034e06cc0da808f026616fc09a897f13d62dcc05b86570ca62d940fc8b710aca1f6c495891d12b6240418485e50982166205bc037017a023c09981b1026a2dcc0da89eb036e25fc04481b3165600cc05b88eb06fa1a5425f89a307b236b205bc0bd006e023c09a81b5036204cc4f581b712fe00cc1308b73011219b430c83cf03661d5c0fc80b7018a018c0338069070a2d9c34d868910aa02b439187270e4a1b540f2887b022e389a05bc1b1036e25fc0fc81b513d600cc1308311104a13ac51c891d0d862dc4328814916c9023e01b80bd011219b40db81b3026203ac04780b7137e25cc08f81630992131c579865115cd058e0db81b312e62aec019826102c6030a08fc1b7036625cc55d8033062206c4551866d011a05f40498aeb030e2bcc495891d113a047a0c3c1b70c3a06d43288053097236040c2c54b0829)) (q (ReplayFast.packedGroup 6 0x24263f482d3119a252a480c01f05a522ae23388aa8aab13f42aa48fb908a050229dd3410a75087e27e821e91e71d341a948f18b22139c41a88e110d61acc22847258c82454a35dc7250d7523b6320910891cb149c14b82528d7713f435d83ee90af0ae442b42218782184c1e483490441238e2c888e891ab164424c8a5090f321e493b48d3a422232e31e9214915b49c431e92728f331f143cc91ec91530cd4453ca7700322a3244fc887113b19043229256910f471c31e91ca910b0a0c1408335221e0b248e648818c8a190496347c18f8247da3d0c8b9119a1e823d2c7d923811e7e3cf87a522c921ee8ab863d22a521e631e927890eb19049084867852e4b8a07cc0f90285219632091ea90c318f4922485b895e105a42bc5210a69206e00c817d10361d02429c63d24b1214631e923a907f190492a483b8c82495a41cc297074d20de3c88768904b165419a86f9803205f437c8740904718943a68a250ede1c222ffc2970bfd20863a6834d0cbe09dc529481b9066041a400c63d23091fee3a682bd07511fbe319815d82ba2b7a3f2c53105a51f6e23082668f471b3429a46798de23e6229ac74d0e1909660068700806f0b241428335006d090e15c933703aa085c33e87910cae14d201bc01f05920a14140832d06620a5c0ea81d703e2085c0f193350cf219f412c87a3128e202444280371262090a3ecc64124751f16322923e8f87190492247c18c7a47e205bc74d03ae1c3405b87088f6310bc365436f8cd223d2133c36f179207fc0e581ed03aa099c1cc87e100f91e9e00a8a948f4b19148a147a188da29a2319cadf0402075431981d28f3f190431e91448f37050c07b828480631f8401847998c7a47c23c7c39d05f11e1e1cb87d08ef700443f4477988da28da3b9c05d213d1db63c8876c8ee30cd48c341218cd204823b6c2970e1d1afe31786be8ecb18f47e943f185c20fc23b0c32b05091d6e00d87e88e9719048c047498592271a3a3c64124991d16065807c8e7f0b2454847338b2e2dba0b9c17300f91cc63fd889107191cbe314922c8e2f07c438b472b8c7a4aca344c6290d111ca650388968e2318a43884727895a01fa392c419129103f607e82808c0b181414245678ace0faa390c5930e411c8e2c987e90e43239c466894b11dd0ebe132862b075d03960ad80e48e3706d41e481b3079e215a38ac2c923c11c4631592a48e174694320916c8e0b1c0c3c3470188ee27e237ac46d0de91bfe1d782648dfb474432092708df7050c07d82848df3211c0a146f587062524461841914b91bce4a48013086a3eda378c43512911bb60be93708dd3239c45c85548dc300643f446c3866a48d235fc62b233d1ae631591c88d5f18ac91846ad88ee1a6a353c4330a82105234dc21b12791a5e2c992ee8d2b11b433a45e5893e179447146938a5e0f5a348c62b24251a3e31592b884ff27a413f468d8a5e23ba2dcc62b0b71102620488ee8d174c5c1c046898c56493a343c62b230519d62c986ed07df13f41f74671919a1132337c00f001a4062331c62b2479194e10d92de8ca3404c00691768c9f09d405e42a380960a8c028464d88ee296230dc17d0be9184614e83808c17471410d90228c1318ac92a46058286212444745ff8f2212a22fec01d0fe917e616482848bef18fc91045f5866a23ca2f2c01d0fd1178e27e89f88bc3082c2e245df8fde0d422e4c63f24a9171e31f918086f713f41bd45c585ee07b22e1c20b16a5170644889448b7b0084297830c8b77106c27e837c8b7318b4943437d86fa0fa22cdc4fd03ef164c0fb45998b264be22c7c26b00f9163601082bf0ce5161e30d8a868acf2c6445945618982038a2adc57b25e224fc44b43af8fa6082c0f581ed01d60eba2abc57b262e155657d83e88a87151c20a453982da038a29bc52704c914162368a948a071fa400f908e8a03033425b44eb8c82437a264d09d09fa4262262c2bb06e2038a261c63f215913061908571124512fe0ad81408953071c33e88fb10c9129e98684e289432a34141447d8836296223dc4fd215d11e61df83cd040a1b8223ac20b019a110402744718c4607b40f782050c9a093c212c3a10e6d108e10581ec880b188c29e857309e10fc610381ec82eb143c0ba80e887cb07ac1cc8a4d049d0f660da81b301c10ebe20683af07b1035613580d487b310345298660878714f42198414877309ac12743b7838a1c2c43343b387421f3a1d7c26d0cc108c612781ea845308c4114807c87531ee439b43a78ff622441bb43a38b26252427284190d750e3614e8376870b07b432687388707164c227438190d20dfe447837786ee07121bec8b5262a19ca1bdc29d001e138c2c688dd26024bac0e3867506a10dde0f88b5305010d8e176829086bb0bac148435b8c961ce21acc8e71172138c20283e886ab0d5484e4357803e1fa21aac64121c10d4e39a86110e710cce219854308290cbe32090ac862b19048674311848232f40c2430d8fd2239c477430b8b261142184c29d14b50c1e29f84f085af12643e942c58b9a01fa161d301110e4bfa150c92301c1094e129828084cb10d420a42618b264bea12ec29d0dd1095e15f871884a70af439c4251853a42ba11cc46506a1088e3af86f0844316bc013421f853a086619a8595263507e649189370ae2103a0fbc2bf09c9) (q (ReplayFast.packedGroup 6 0x18ac317813d253e4b048d492b706f6149c1aa413d8c5218ac317813d24ba0d5427e852715010d5631184150c960d4a09ed2af234213f400787b9152503d605f862f01ea04f4347821f234904f6315805d054204f485642a189fa495207ac0bf0c5618bc07a8a9d09fa198a07ac3350b2a18a4315862f025e03b413d82a109ce1bfc02e86a703222de4491803f06aa11ec0be85f5028627ac42280f511160a12273c355099313f435743558ea22a02150c05d066a19042ca84dd05422a9426485270c350a8619a8595027a231c1aa8793213502fe05f9259017e0a8419a859509ce0cd438c88e711220a1415e81ed0402460435a821f24a91ad63a68a3510090a8619a85950542139e27b84fd0b824952150c3350e32239c44882850592471a09ec3350b2a1bb205fc13d09ee13f427382a1017e3c8c96086cd0e9a201429a89e1032228d41b982f300fa08140f5826d060902fe07684dd246a1a9c0c8925d0d9a20144f08667017e1b2c21a892301c50a863b986b50d9a14d414b805d0e6a00643c7800f05720a823c7c0ed0e82223444247358c82427a35ac6412409139e09e84fd09ee165419a84e70b8248f233bc7d3086a082c4d645c18d9a14d44f082970f220a0c2e0876889cf13f43c784e70a4e19dc42d826511e61ad400780090fde3e9235ac3350b2a1bec7e546778f1e0cd42ca84fd09ee1ad4007805d214a05f433b879113c2274235ac78f09ce149c19a85950d6a1be485246b5848e1aa4366874d0f9e1cd2354c4fd2461139e3c783350b2a13f4097827b09ce077c41a88e111ce0af4354860111221da414186b30d6a1e4414b887d032600fc8579231095e104c676865503d91e3e19a86410b2a13dc076827b1542149c55286cd0e9a14d439c8735062e1e3a552c4fd23ca09947db80090df52a8619a859509fa139c0ef88e111ce0b2430088910ed20a0c3c88297032647223b9c64123e504f63b9813d15421d449204aa18a4e1d443dc800f00122a3c13287db1f512a3e8d081171fdd1ee62939235082e1ba425786e121651d462ca83350e32239c448828501f64dc209ec13d0ee51d3e0048fce854319048b9413d8c824734320852701da165419a8719043223844738297108a1804448876b050a1ee415e80fb0e7604f48df87510e9e056c13282a08ff747a48d0825d255d1dce3b98a8f0ff608045488f230c651fee55086252482138c47086010b2a0cd40ef876b0ff62a72550c78124822a7610c917b053a48f2547c4e311ce2244547820103da0af4140829710dd2a465a981de951f138c473889101da137454786250cce2a443a686cb08321af43b88285057a28d2365c74d069a208432f827708261b2c30a854f06a52a463338a910ee2461c2ca88c722fe1e4c8c14a918cce138c473800f0d7a1b8420c8a911526104c25790b295274abc1bd92a69523087c8579231095e104a547c7811503138c470860115021dc48c385950ed61acc35a887d00ba41fa540c4e311ce003c3708a81151701748594a81843e29ae02e90ae8ee71dcc32091c10c8229ac54080091f5609cc4f74a83866a1e6a535ca81001a00245358faa9503138c47386e114fb017484747738c821dcc8f9916d0b2a0cd410c821f118e0a5c8f7879103271b340c947738c82138c4738a7d001e1af437084190ee62a0c540882100ba104c84a4a83843e0dec9014a818c8247223b9c6670f2a1dca53ec64122cd1dce27188e7001e1b8453e821f0ee529f602e909c94e7190c91f4a6b841e00b48114a69a53a18f494d46bd801e1af2533c2170d49253e367894e94c718fc91d4a5d804204da133cea522f2099c7e04a5b8c7a4aa23edc7db1b5a18ca528c667241d293e105804e949b3ab4319424785e6091c0f74a3da45a199c9144a39835206b407f4a37a05e45c409191fe946b1894515c1ef07661cda398c73111cd288632f82770d9511262248abc943f0ae45928fee943b18fc92c4a1b8c7e4842505c52d039d063e31f818e940f199c3c04a03801a1fa2439c647058f18fc8e3418f8b2a14bc27388e10c0221140ef82c7066a21cc41a8769140600342fa81410302063c5c2935c94071654500c52f00420b4a4fac2b9164927be8df89e98c8248ba4f0c6cd0e9a1c1a38ac71522411db644688a30eda0a0a4e8d19f1e0e18ca4e6c0fb0fb91db63b6876890e70b3443949c5945627148f349a193420a124e2c6410c8a4aaa4e1d1250c7a448a4e0d233137f18f491749bda53619048ee49bba1e618f487849b9a09218f482549b58c7a463246ac4fd11a926b60f58607009d23ce36688f28e2f1c5c46e47c78f8e138a4d4c63d221926962e0876a934700643fa49a18e3e1daa4c4c989235d262e4309248931318f48d64985866a1cfa4bfc0091f4d129e29884fd094e291209bc531059a1d041698833111a041c09b8a7681ef03dc2fa49778c7a49524b9c63d2499257600c891292b7461431e918092a71b3c9914951801e13f439886e8929f1ea438749478c8a251a4a6c17d047e2d124a5c0091f55251e32092cc928b19148e049418b5a009a49fc0110e4524de3208fc8926b19047f949338f86470a495c0091281247e2c98a4f0705247644886e88e7f007c39f45378a6e0b4a37dc01315861d041698845111a1bea46ac8d51315245e27e86e8922b11bc1f149138b22) (ReplayFast.packedGroup 6 0x1bfc0c082558d2a3f1a0c0c6f51fe9021e01680bf0302021c12982670303004c35481f6810f00b405f8fc1041607b415e92310dee0fba016c13d0daa02fc0c0800f001200b4315874d010e095412d846d0d2e247c46484f7111a4c5429a88e511dd096e315825b0c023eca12dcbc50cf1095631586d5059209542c982c9006e1ea431586011269021e04382c922d6139c7d840878c561b542c980370f52021c12ac46d0d2e247c46484f7111a295429a40878c5646744fa8fe6806f18ac4f0819309ee0a5c043402d8302002409e80bf005a00dc36a83550d2a4c8c8e240378012003c01b862f0c52094434a917e84a318bc3788fa4806f0b24004800f001a000436a80370d2a0fbc46f88e726e62244140829704a245fc5928fc684a319942f790131f36099421a8527020e04140be811b04fa41fa01bc00f04a2493c2368697123e190446288c3119213ec9b9886d267a223401b918284a319942f79182805b0604004800f001a02fc12891e5205245ac7d88695041e00b48f042538c5e18a435f869523390946164800f001a02fc918869507de239c4488281052e40dc916812322f1060609e80bf01da0604129801f002609444a484351f55094607680bf027a060412882538e9a18ac36a827b061a07dc29384f7144a1ce429a87c9062e0be2128c01f237d060609e80bf03021aec36a81e30fd2233434b9323249d078e00f86f2830302fc0c0923109fa1a541f781f711ba007c00992eb22d647847d883eb041e11bc01690288303164c91884fd07de0a740fb88dd26361824009930111f20cc41968e771cf607140e386ef0626096c452413d817e04f40f1825304a200240c0862b07c209520c0c13d03c602fc128800904a6060492e8695075209563ed9186830302fc09e825100121c4c0c08949086a3f2a129c00f04a309444a48721086a1fa40098fce84a3164c19a8721109622443cd87e883c704f405f81e304a200241ef825307c209541f086cd0c56164c47784e50a4e13dc132853505723ea212ac8e110d6164c12a43e18c56164c33143df817e04f412885930e260fbc470886b030209521d4c62f0c5246ca12ac45109321f4c3a7418187de239c44883350bf20602129d25d001a164c19a825307c20e0c4648847111a4c540a189cd0509094e3a88219123e077c14b846d059228da128c1e30b261aec128862b0d9a095427b85350b820a5c30482b922e509461ef925c83c7164c007825103c618ac366874d04aa13dc29a85c1052e18241d48fbb002624ac129830c8753099421a85270cbe1c5c47742558c560ea40fb801f00261bc47dd4251801e1aea0f1c00f04a213ec27c83df1e9e3d34902801f05921cfc304830d0fea0cc419682990a4e14ac434887104ca3fe40f9899903c60954455826087bf164c19a873f0df60d563788fb684a3164c27281f711c2239c00f884511222a0c902413d817e164c3898503027a07641288009151e0cd40c086bf06aa48c20c0c593066a13f41f78675118e1d4410c937111ba0f7c3eb86e703be23c40d4818101e215a4324846a84a304f42c982510d7e192c36684c909ee14d42e082b9234113261d481f700262a3a128c59309fa0fbc0fb88e111ce004c422889115062a3a09ec59304a2002409e862b0992198e1d484f70b8113263158a1f234104f6006923109fa1a541f788e7112204f41428281066a0a5c3fd92a70246416a09ec0ed05921c548f4813d22d509462c984c904a213f41f781f711c2239c00f884511222a0c8f44503817e164c00785030cc6192c34784f7246a170631585c08d1f18ac1d4923484a7149c44782528cc7087c91a464ba55e0cd437d8feb041607b415e81df050a223c07cc84901f21fd2281c00f0a060944264c62b0d9a164c26484f70a6a0a5c30491e90b830cd42e044c987521322281c00f09fa087c264c1f7003e47a2128d2af130a479205fc0bf04a21324281864b0f4a140c33146878e9a2b7c1008135060a10bc5cc4663949a45ea325c62f22f5140e28189510cc6140c4a881910d4e1b549918627247a1d34300864b09ee27843b787750f5a1eac3bb8737004e0bcc03f807d0d9210bc1a6464b801e1ba47e1861b80261fa2300c7d3086a2082281c00f0a0618ac91e84fd123a1802281c00f0daa140c37484f709fa48f429a82972382182600f87488a07003c281460184ba4702281c3572381132605f8251245108e6332823888e3190494d425189921aac317862b0c52140c37f805d08e20af412886010c96186a300c00d001201647ad425180ba1bfc00782510dd213f402c860884a3224437082510501140e26486ab0a061802325c4fd0d0d1806315862f00ba180427e80590c36003480886412035186e37486e120fd182634490af20821ab47e54503801e1324355805d0a061ba427e86090d71140e37085028c1319043044601a2e219048da42398e9a18ac36a87a913c2064c14b8239057a1ce42b5854e8473003c140892f111e085c2bd82390d491326355862f099245e402e800f0e5e429400c870100b240da273c2b908f7083c437435586aa0ea63a686cd066a165438c821911c2239c14b86011122064c1428791057a0ea43b3435589ee170209ec3350b2a1c6410c88e111ce0a5c422889102460a14164902901eb1e6c50140bf81ea496407a80bf0c52)))) (q (q (ReplayFast.packedGroup 6 0x4d6c4f340898dbe06b40d482a7055e0a1c76181a50b4e0224766815305a2037c06c84f113e627f407586e513f50b460d681ab0352272c5518ab501ba1d7427882d1156d0696143815f0b36037c0ac805b0349139e28684e68b930c6c2e443cb834e11bc2398e9d07963ae2319c593130d183e02d80e106ea17d2300c6d30d810b7e16f82a505210d7e093835e8bf30a0441780fe8beb038407385d902f117262b88826819f033c108844100a5170683e90d30b2e43722ddc5bb0b26165494545bba522165c941429f853e44f489c8591226d0a7e14f85970b2a468a25cc98d0971166e36f84f28ad3152417781188ac71b64176873c8a6b1b7c148452b8db20a52281c27901a5079e0f3829289cf1b4427944d7873209b403e43fb886a083c4f840d781ae0fea264c46f089d129e31f91be88d70c5c18e870881af0ff406b84f2889313f435e43e187f60fe42b5856287bf10bc58e865887630b1c8df43a9a44208fc8de43a38b2a1be21bec23f24210dee0ec864713dd0d563e98f9a86630ae4506432d805a19040c0427d80be44c2139c62b0c010956366885680e7003403941c38fae070a0c9c62b0325078e31589e083bf19a491d41d38dae0d8a0c7c6d114c1060602f9152826f18ac4114087820a021c140411782da038205cc807017103de2bf86f8818f16540ef80f705a502fe21a865e805b02fc09b800f001209cc0638117026e003c00680bf005a060400486431f99045e09b8009001e02fc139818f018f04dc007800d017e00b4010852f022e082c21182bd018e1a348bd40c791be4dcc08381050236012c80980c702fa41fa0c7c0bf026e0034007818100ba00240c786ab0c5e3e6a0c7c137001200b4297818f02fa17d47e7418f826e00247b64181822e01648094137805a29742de8181247e0604016813704b62974010852f05a6165431f92d2826f06040168a5d026e496c2dd8fcc826f060401680bf01da09ec10581eb084604dc1cc82fd0fc20c7432f841906fa13dc1d84181805a06042de8a62830302fc01681810c5e045c10086ab03c6063c3a68781060a04d433384d7164e074a0f1c52f0b762a447e7418f831e49720c0c02d0a5e06043158629026e078c2dd8fc706f63e6a0f1cfcb0042106c927864d00b2410209bc62b017e00b421182bd026e14bc0f14181805a0ffc07684dd07b61aac0c082550d9a1e0433386cb08320df427b89e10a6a0dcc3da860d0c1e110a12ac1370b91060605f86ab005a14bc10581eb08460af40ef813724ba1d343c083050cbe199c0c0413789fa163205fc8730059021e14b80378236039a016c0ed09ba00b401b8087001e002405f8243062604da121c2550c56090a09bcfa71b52099a05fc0870012003c01b8fc1022e45e2043c037005a03b426e8087017e14c409b862b04aa09f41898013061a2142189c63d1f9109f629882cd03be206c12d8a8a826f02fc01b8087005a03b426e8243026e3f2c4a882739b1e3e6c133c62f0c6504de009813684871bfc3148254817f00dc043802d01da137405f862b048609547e680130e4648fa12ac265086a082c32f82518ade1542121c0bf005a096c02e90b1104a497a05fc087005a02fc37086e909fa496a05fc087006e00b4076827b017e09440098fcd022e090c845895121c5094692d859b247d090e3e98435041607ac21180a707321f8c17e40bf805a01748584087806e00b40438531059a077c1218251002602fc91a86cf1f8218ac29880ed04f6045c10581eb08460e6417e87e10eaa197c20c870d09ee1af48bc40bf817e3f02128c531061a48a2121c0870a620b3440d805d214902fe01b811714b6129c8bc4087805a48ca01bc02d010e00dc0078009138a02fc29882cd03be19148e69167178a09cc31e8fb4817f0024007800d04a100de043802d006e090c05f863d238d090e8e5862b003e095491f82430fd213dc304873f119a0a5c19a869724be253c928425584aa497c12dc669148d09561648595066a077c37c852710b642c2129c64125a504f69708998810f00b404384fd006e04f4006800f0012094429882cd09c6239c4488281052e19148b3847b1f5509468c2862f1f9a410c21a820f03a601e4027413d806e021c27e802d074604f44a2824323e104f609e8531059a206c02e80bf211d090e00f81f7247d04f68e584fd003e04f402c9042827b280c37440bf803e04da043c02d017e04f4004808724b619141aa91ee810f0034043864500b240ba09ed25b048604f409b42438a620b340f1c81b14d504f600f81e323dd03f600f8722817f00b4956864523c9021e02c9064806f2714016c0ed017e04f436a802d010e18ac07e800f001200dc99186010d0e3e6a01bc74d0c56164c128803708da1a5c11c891f11863e7c27b933d048604d207ec0870c5600b409e86d5017e164c07680fd04a6094499186011f8d094e3a6862b002624ac18681f7111e149c27b873916be14d2128c03704723f9a07ec62b0b2611b434b844904c2232427b888d262a14d4477829701f908e63a6862b041607ac182865f0303135c5cc40378c5613743d489e1006e13dc15e823903da082c0c04087805a04f436a80bf010e003c004825326461bfc12a8da51f4a0944319425384a6099a0c0cd990c663e7a043c02d027a02fc043818100261c8a0c0c6d52646) (q (ReplayFast.packedGroup 6 0x69c093817901ce03842ec851b027e0b84178804300fa080c028879d0095010e0d380db1c1a04fc17082bd1d2a010c75880c91d8e05cc729812702f2038417881250206039c2918e9d037a223c142832b0a3617640a88dc106f205bc71983351d9a0704087814b0a5a3a8c20a843100fd052e0d68a2709c6086c4708eb9108a052c47541c1835a06a408989e30a4e086c2ef8eb908ca18c49b541bd9ca6010c75880c91d8e05446e0800b0af64c5c1f484e30832149c296819d882a3a8a0bcc2bd1d2a010c75880c91d8e05cc72981511b82002c14b8281111e15ec98b84e30a4e14b47518415060610641f48e9c82e7040c15c81a70206055c0a881870c72032450881d705f60e641cd8e6d02a2036c70681ad0352049c30789e51bd608fc75e41578da60ab40f340df85d6037a0a8c10301b638340d681ab034e06bc09f82e105e2049c0a2804b12be080c0b9413f81923b1c06fc6451cd901de0d681ab035201dc4e540c98206036c70680431d6206b40d381af057a0bbc17b82e505ea3a54736812702ae394c06480551bd6006c0a2896901be148c09f41458196054415b807c81bf015c02c8e330c663aaa064c1a71cda049c0ab8e53035a06ac0d78dc10016051414b82b7050201f4447815f1bd603244b480df12bd057e00d87f4828b069c09381571ca637040058e6d01ce03842918e9d028a01f41bc8192828b049c07081ad035e06a41e385f502be09d40a2896082bf0144025841901920fa46f5875b117104961ba807d04de04920abc63905724cdc0ea80e1044e08ac0aac26f175d054612f87448207040c73686411d79040e06d8e0d00863ac415e82eb05c20bdc1788ec71d2a3b0c09381510206149c29682651d45040e08184e282a33b0c0d384f709fa039c0718e9d06e20aec03e863b03fe072c092c2710095040e0d388e711220a0414e82671ca5036e0218eb1057a036c74e810302a20494007800d1ca6370431c863500ae01647618eb91c661a547554151835606bc00081508207036c74e81ab035e040c0928151803237ac02e805500b63aac6e08e3308de164c227881900e104964ea8a388207036c74e800f001a394c6e08b2500ae0aac719802d1d29036e06d8ea3087e07049b988df0ce613dc81040db835a06a42168ae5020620c49b9886b11be138c27b83f708ca104c24c8457089a3aaa04fcea3011318fc75e4043835a06a415e80431d2a022404f80db1c1a0494729829d1d861b4428a812d01d213c42938103106221140a5c57f035606a40a6813b1c650496044847a81b7027c04480431d2a049c07380e10a26143c28a8e9d1d860a7472980db024a0e6c0a5817900aa068a0a5c375027318bc0eb412581c2039c0d681af03522584089807701d617d41bc82d081b705b402d814500be37046f581131d5600342a3846f091e3a8a04fc2bd00863a5404481ab03520a044478849013e3b3409c8e0d01b6049209cc1ad035606a409380e113ce0514092ce33066a04e204fc2bd00863a5404481ad035e06a436d81251c1a049c07089e712ca027c03b810f028a14a403041258502223c424888926e606b40d581a901b6040c7198527027615fc27a4089852e010c74a81ad035606a415e8089024a052c06f89cb01b63834087815102a62cec4e989dd1d9a08743af89de82970af40218e95011204945be80e31d9a0dc40718b7d02da05c40d681a9029605140ce89eb13ee04b43af87b313f9036e0d681a901b5049614b81ad0352049c70680db8bf2006402d8dea81130a5c0218e95035606a415e8e330112037406c80db0afe04ec422888b0501036e7198e95035606a427984ef0db6049401f8ecd066a2a8a044c0431d2a38cc14b81ad035606a415e808913960494140888f109204e409d83350afe297c766408980863a5406f83710fe602242e9851d01b6049414540db835a06bc0d4850c811338cc0d681a909e613bc36d8125202a3b32021c2bd011238cc06d82a5054e010c0aa815701be14742cd4157835a06ac0d381af0352272c4af839b072a032403e41558dbe06b40d581a901ba049c278859b1c1a149c2bf810326ea04ea021c2ab1ca638cc36f81ad035606bc0d480551bd60e540aa89cb12da0374093804309e2383454c8527103601e40de8a9a82ab06b40d781a901b2143209fc00f1d39036e0448e330dbe0af4060832b01b613c42cd80e901ce149c2bf836b0a3a049c02a8e0d10ee37aa06dc08902aa03041c88e330356069c0d781a9057a144c28785151d3a3b0c09f815f0a4e03ac168836d0f6e055c06d8bb70bea25b4094812700fa3834064881b1bd5036e0d681af03520f2c06d850d80ee25821e5c1ab034e06bc0d480e112da04a43a24157801a003c6e081231ca504fe2898e9d01820cac71986df035a06ac0d4857f027e210c42093731026055c6f5850d0c9203841e5812712623832324c509035a069c0d781a906d6036c1a58961019a04221e5c0c106560f2a286c6df1c66144c74e81a903560304195813f1082204c0ab8deb1b822edc00683cb81c2049c37c8e0c82af06ac0d780551b820174006807107963aaa0aac0c10dbe04941ca815f09e201540aa8bb7024e0382044c6df0112030419d890702ae04b40af859b14da3b0c07587b302a20b460d581a905a2036c54f8ab50dce2aca168c1ad0352) (ReplayFast.packedGroup 6 0xd1c74b83cb004e15fc1248e9f1d9e38d400683350df20bee02e8dec855b0f4c1e08055049d0a36332893a8493024c707423d80b20cf20b3c6d50e7104e630c86131d6900f624b803c812f128c185409385f6024c04b8139055a371a09cc093036204e401340978792024c01383c1012e016c1a281b1027306d40888133850e0f6204bcded051a04e404b815d012603b41e781b7036206cc1e483d307820d8c1248215103a363c72a81f3016a264c4b7897b1322263c2df83610266179c11e816686c70bec2348e96851b0eac6f680970a9a0f4c1e084690492184c30e806309260574048c4b7012104e604b815d0126009c0d881b50a9a04441438138812f0d8c049802703620f2430983c1036a025c088828d00be0d2c3348a4726461f44467436386e2024e25e805d0125025600287e88127153404b84bd00b20f4c2a684bd0792024c11982370c6a199c02f8362812715341e983c108d2092425e80931bce36f422f845b0121024e322858e812306dc0d881b3012617b40488bf700ce2b42048c091012a2e1a2c7c54d08d23a343208f42897b15342348613097a16b42d5833905de39bc32086451e8515a627b8350897b15340d88569097a11a442c458b801e07122a6c2fb1d2d14961ec934701c514762328a588a33168c1b8c51d004d0bee28c8371097a06c40da82fb02220bdc785863d1e050bee1b8827b079e06c41e081b505f6044a28cc51906e1147e0ae808a8a3b0f241e0805f0689146e0d981b50a26038a0b5c48302d50bee088854905f514662c585490a1b18fc3218f428a07001c0f992e289b74bfc0038a8c84430884355833c89b30b4c3fa857f111e1d84013437186e20ffc26c81b1036a044417b883d06e1136630c81b1036a1532252c6650f290dc61b881b3036a038c1ec84f7052e06c40da811102260af4293891888fb10ac41543719dfe0dc4797863d1e5110e63c18a4686eb088402f8374812f06c40da847c812706dc0d8843901261294036897d012e2652252c1b7036206cc4b8809712d9024e0d881b300d6024c0348a9a88730e2c0348438871706dc0d9899700da25d21b8c1b1036a152c089423f85da2d2a0aec15d047e016c1e5423f86e21b6c0ae83c907a608fa1b8c15d0716016c19e423f80aa08fa0d0c6431b5105761b8815d0341125e40585a888fb0bbc088437988fa3bec1bc8f0288fb127c2528f18887b207c6f3403380663afa0d0c1a1105110e60d881b315a6024455443cb8792184c1e08438871711741b841a183423afa1bac3c90c260f041a385ab004d0cf61e4861307820cf20d0c38b0342016c1ba438b871606841e983c10792184c1a280270b6216b436d9323046e01541ba438b86e20f2430983d307820e2c02a805b046e0f2c36f85ef0cca10e61a585b1004d0f2e1c5805b07a60f041e48055046e184c2d6802706960e6e36e9322871706841bac6411bcd06861b8845d0c3a023425b81a104820f3c1e4861307820be41ba87cf068e0e6c39e80270a8a16aa1bac61d011a12dc0d083c907a61b5420b8545039208fe99182368393184c02b83748343187404684b706e218640d0823f164e1a0c2f7838b07361b6c0e4439b8792184c1e08347004e16ac27684168717186436f81c98aa2105a0d0c61d011a12dc1e983c1049612f443f81c903420e6c1c583cb0686190473e8e810b223a421e5c6411cfa3a042c98e2e8737184c2d683430b5506863098027034216aa0e4c371036e06d40e4804b006508fe1e087d1047e187404684b707a6092c1e781b1036a0c041e58a33169a276c61d423f879e0f241e983c1073500ce30e808d096e0f4c1e0824b079e0f247568d8f103a128c11f803287970f3c1e08301036e06c425186b71e3e1ef4622439b847e2072019c1b7036a28cc4ce803317710dc61e983c9046608d41b8805706de19941458626871706dc0d885b3092d0de624e84a31be90a2e1b7861305161b6c1bac5ad05590dc61e983c90c5208d21b7c6130b620bd20f4c3cf07a607a219ec345128104f600a813c8103184c30e83db0102124c1e983c9046e1a641e0805f08b60cf401343638c2617bc1b786df0b5d0cf61a5836f06890c5e4268a5885eb009c1e483c1117d0b9630c81b30c2606d41ec80e305721492168c01708f90ab61e483c1004e015c1a2428b8792184c1e086dd0dbe16ac45f802684f3146428f807e84e31b6414842698da62c2a115c62d0cbd089e0d381ef073e01f210ec6230521079e23785668397181c02941c18afe04b20dec2ed034f07b413481ee82f309140f541738862013a0b7c6d906c50546100886e829718bc1c5413f8ad6175c03f412580ae01642d8410f873604545bc4103867a068206fc26f0465036e1cc858e81930e4418040778b2604ea037c4db0a05010e06d8e0d024e040c02184f7035a06ac0d781a9057a039c14b82b9055e394c74a8281111e205c064896100ee3704005807100de119410b821b1d7218c445b8e9d07ba11bc4f68eab09b2199c02e85030d41032615e8103008613dc07382af1d2a0a5c140888f0af60ae472982b7062e038c0d3839b024a01f40648e9d001e0edc0f88051009610640a2827907ce3704232847708de3ae475586310cce1a82064c0e30c6e058c1fe8439087a069c2ee807e8087032476380db1c1a037c08180db1c1a))) (q (ReplayFast.packedGroup 6 0x19c0358dcf024a09240498619036218746e9854f0a5e07242598dd1093e2e42035c067024a009c02f861d02ba12cc1bc806a80cf049409a8081036e06d41ff83ad012207a40368dc30afe07240ae845b036206cc0138159006609247568d8f0b2202d47678067068603cc07884d91d2d01b60998eb280cf06dc0da806700da03ba0f4c1251bd904d60408249036e06d40108134824b016c013406b83660dc41c5806b00d22b1a048c09100661fa409281e911ce02040d981b50a363bfc52080e283d328a40404091824a149c0408a170121049609281c980be009a09ac01905ca0eb46fa4125804e016c12481b3036a04cc09a8df51dfe006407184f7024904d604081b7036a0eb417281b3036a038c27b81251bf2366c789803311d23ca2092c033057e1382048c08107560242058c49f0899009e0588ea5004e1432058c0930c32009c09985510269009e0998e351d66020409286d90392009c3348a08804f072409286130b5a3ab404081b70c3a06d42c98027093212c41d680330492363c00992f8804f009c04080930c3206dc0d883d3078207a4058824b04421e2c2a742218db202042b1877f141107a61248027065600cc2c986f91bd907261e483c102660cf20d0c49d109d04e62c8844e824b02043168124826b285c04041338a360202092c0810a360882048c2490042004c6cc406591ae041a019c033012202041e781b3079206d42924033826a0494013813300ca024404081b700b208cc09a83cb006606d42bb851b088e0abc09c804d055a07a209ac05700c90496032808100b2184c28d85ac8067020428d81b3036e019402c83d3046602440e48125079e06d41ec80e3055e04e4026821500650496032805508790246040851b012103ee2a28a168187128c226409180ca015c22e823c80cb02040328091001600141d58d86812301940408db9000e0eac6bd40658102146c22e80650122030c0b181a10c320f3c6ef87570c8a04d46de409181020194215812480cb115422e80810a3618b412480930c3200146cd82fd05f20884215828b1b32153c048852f01f6019217ec0051b36364c12480930c320f3c1e082fd0aa236a429882cd00c90be604080c308ba146c0d0c1a106e90a2e0da81b301c613dc070829708ba020428d824901260f3c30e83c1057a0be42308d9b1b260a0444793170ce6138c6cc8527082e016c02f84b680cb06dc0d98ae100ca269a07dc249036e06c40d981b501f60cdc03287be81230924049861907fe14bc2a7809083431b54040863b0c3a184c3559323092902460db81b10366260c0328aac81030a2c02f828b01220f241e081a1062e121c333808110aa0dbc36d86df0692009c22984ed081d0dbe04083170342024c30c836f0887154420a40818516024418b84870102068402e8e9f08ca106421a82e514b10d8e04e897910350c5e14580910c3a184c4aa42fb95ca04020d0c28b0122187430989551d4a06841458091090e020412480211d3e11940db81b5062d06861458091090e020433381a106c6186412480211d3e0a2c048848701021fd44478465012627e427b84430aa60bec20d8da91b4a361c52286931b260f546cd4443812211941458487010209241b180211d3e27e427b86290cce4d0c38d436f8516199c31493430122121c1b7885486c70a2c0488487010218a433381a106c621549a1836f8dae08821b1c61d0c32110c74f83cf0eae0bec09a841b0fed068674f878105f6106c0d0408181223a7c040800f001a00246dc814b1af50bee12480211d3e147404842f58db64c8a145c6130c3a0244249805706de0a2c99c42e586c6092211bc6df0a2a0abc387406d80da258a077c1b7036606d403389cf00d6257a048ce9f01de003c0068009012208cc6dc8d7b02ba052a119c1b70366147a048c0ef001a024402c82f48123024428c80ef001a003c02c82e51b7103be12483c907a603bc234806305f612f40be845b046608dc17286350242024225ec0ef00be38d217dc2fb01dd11a66e1805901dd03de460840e81df03dc124815d08b611a403380ef036606d427f89f889430a5c250445b897a116a033c1b3036a275c0db81b51446019c4b344bd836e06c40d984bd154e019c4c044bd836e06c40d9806d00d625b2234c46f1d590d8e00980191afd0bd60078362824b224c6e740918122184c6e1812505e903de0db81b30a3e370a048c0f701220f2a1b0c5970df1024607b861d07a60f040ae805b1bda093c04840f780be017407b433d86960d8207bce351d3e003419e824907920f041a58ded01ee009a22dc1b7036206cc59e8a9b00d225f21b8c1b7036626bc608806716050d8e22e8db8867b0cf419580270afe184c092836300be06cc0da8e9f1b863ab4237844f11864bac22e80e30ad239521b1c33d06560d840138613024a031415e80c1052e15fc12485b11d3e017471a8dc31bda003400c86e110360d8c45c852707aa13dc22e8e5525be01b41a84363803205f45984361804e184c2d7805f0b550d1e24c92f8867b0d841e483c1068e009c1e78613067a017c02d812502ba0f6415d8dc306c60034002814b1b290d861e483c1068e009c309833d00be016c092815d1b860d841b1c0270afe092474f8ead1bda11bc00c92fa86c3003400593371cb50cf61e5833d00b2370a19ec3c90782) (q (ReplayFast.packedGroup 6 0x3b0c0b38e53035a002400a81af03e605920b3c015001206b40d7833103e2059624b8038828b010c6c68015001206b40d784fd028a3a8c20d8585007505160218d8d001204ee3f48916822322e42aa40bd81fe383404480a51d45029e26880a6814b152c763863d1d79010e07f8e0d00860294751811109ee13f476180bd024e039c15b82b302c9044607f8e0d008626c429380a51d46138c46e92eb0222394c09d864702cd04ee0ff80bc8223003c07f8e0d024e029475183e90832014410580bd8c8e39b2052c13b01fe383402181270222049c21a87d3009a014405281b70422084c05e819b028904ee09d8e5301fe38340218ec309fa099429384e30d7a237420c9301024e0444026805103e208443e9858b014a06dc14b81170179059e0f68e6c827703fc1fd8e0c81ff06ac0d481671ca603fc00681fd1b823aac02b8e330b2600b409d8e95108a009c47083ef1d8503fe0b38e53044a363400985a9002606b40d781a910164dcc01c80ff03e20af410e81ed1d2a0b24736416782ce08a46c6419d855e1fc20b3c00f035a06bc0d48013033a218c11f8ea302ce39b40f98039038a203c14b883301fe28ec15e82c91d8e09c474a423f802606b40d781a90a5e106c080803b056220b20b3c00f0026067446f88b101da13740d681af035215547618167020220b41588039007607c420c81ed082a18ac32f872d04a1059e00981ad035e149c29884151d8e10640b3803b057a203c4198a38833b004c00781ad035e06a440593730076040420c841b0a4e0672114c00f044b06b40d48043044a007c2d487e926e6239c45c8229020228ec164852f1d8e3a5475186d90aaa0a441578ec2844b010c2118e6c83fb003402c8dc083f70aac60541d182ba114a042c23f03fa0aac1ae8293052217a41c8811d06d6021431a81fb03a207ac112874288a700240078f9a86bb0aac1ae44498c7e3f220fdc30103f601f2223c643249101ee105807a881705ec293811885bf0fdc22b8412837b102c26f845082df1b6416f816f05da06f414a827903dd10fe2a2843d89ea108627889590b9a15cc03f43978c4a1cf41cb87ea87f315e43ab43ed8cbe1ec432d421d855608740ea43e18c5a07d61328ad710be1f4c2b585d503ea01fa140c4fd001e112414e83e90dd222d444888fd05021c7437740879066223404343d98e9a1b343d185d70e1104761c881d703aa0c6408e43d392e649421e7c63f249909ae33487fc80f707ac21f81db009e1354050807b04d50f2e2378728860f40b431f90288363285c3c5842b036103562848306814f029c06a43c989460a26237844c850f0a1c1448a86878319a43678626873f19ec178839f02210efe434858a8777131407343b388ee086c25443ad8afe159a15dc3c7079a0aea1d5c477043616da1c5d2c5053a46b2035c6230a9201aa1c2c3852252151c94e43858a8a152488f43798a2a2df21bacbbb01c50dc63118621050e1c121b7c0050e810da61dd83c7049d0d26216841284d709ac069433d89461242194c50b06520ff219cc69d12361a8219bc2cb138d0ca62858316864f0fd418bc62309e50bf6231862107f90be63169313117a0c9c5098a1684d30e4408e4027804e09a2172c6d10a2a13c2162c43b20410afe3a9807e856b188450742ad8afa0ca43ab428ba2f248b410d903684f30d9c1c9807c83670bac0d94267911a4c54451828309ca1bac3b44031873200c20b2c1650221098e3108a14849700240068f5a849315e4266807e834704b492d410f821e068a11ec00f157908ce21a81848453007c07f40d78a26035a0d2c5a70672069448341538dae0bdc2a4811902a613d20f2d2d90a8e03c419981e512b2168403f422785ee152c0b3c41503de07b432b816707661cea089c12702250886101820700f907d626581e9886e0fe20d8c3f9099606c20f2c4f1176a13d203cc14b041e01e40e4c435009d06de05284d103460efc13180d2836b13dc48c40d781ae13c20abc2950522397c1b3807c80db188c96c854700d9009e01381568367009c30040d7804e035a018c0270061036e01380da8363009c1f0418d804e09e209fc027027d062e01384d682d3009c25c4165804e089a0a2c02702890576013826682b3009c3934135804e08a2099c0270a2d0496013856c823b009c1b44109804e079207bc027031903ce013816881e3009c0b240ef804e0472070c027021102ee01380ba80ff009c03f407d804e01f2048c4fd0acd020627e876280db009c4ac84f1080a0b12035c2f70709019e2c882b480670bbc29540278066015c0134033804e00cc12481b3036a016c09a80e309ee1fa447380670ce601b2033c06700d603bc013805b026a00cc040851b0fea223c0da81b301c20a5c0d880910afe05641958eff0b223c3c14183431da9019e019802700b604d4040851b0fd2239c03381b50366038c1f684f70c3a230429384e31d6501ae0408067036a06cc03580e281df00cc013805b026a017c040851b0fd2239c0da81b301c6019c1f684f704921874789867309c63bec29380f681271994160406b87da104a033c1251bda019c0928135004e04bc0198249012618640db81b30c3a01ac6e78d6b01de062c0998dd30a9e14bc0e487e902ba12cc6e888bb0842127c247840b18322c344d984c70aca07d2077c0810a36) (ReplayFast.packedGroup 6 0x1ba11dc4f708d101ae36b830f05ee01ac11d873d0c4e1df45da411d8556047229ac41b07d1033e29f807f054a049c06744218da210842f8415982b2104a249c54708424b6208ec535023a0302028c53501820e44180831906360142055c54b0482124c05581128b1f07ac5cc83048aeb0034326442d8b3e139a16fc42d05bd027e04f829089e3303c03e42038196080c02544ef8a8e13ba165c2cb059244a2213c57500fd103631f8fb482b314f40ac4349a2a618fc8a5418f8a96046205dc6370a22063c05d83f486070cd414141f9869207e418140bd8a2613c41fb842d017907e6255840d031a0fda05ec4290a26151c1fb83fd084e103431180bd00fe174c0fc44f18a260ff431184f0880710a420145858dbe10f22bec59d065110a62838429080a0fd2201c165092e100a2bcc4150a17142c269842900fd142e2e785d509dd0a4e3dd8292864f1eec19a829285fb4824361914a84931b5c1248352835f0bf429e81af095610340578497064d0bf6517853d035e02bc24b82fc84ef09dc32a8a530825042e216857314620fdc085862303c10c5e28583170a161232265c42709960fd22bbc323142515ce21383f70997132c517456f950a1e1c532456d885618b422a44bf897e03a203bc42b00ed06be24081ae8ad718a43628a148ad315143c34403865201fa1d6c30f0a9213dc1d6823a87cf233445c844d08060f9a28cc8cd0a31035e36b80d6873b25641ce8414827b001c09e45679f9e461c82290b30d5a494a2b2cf990c8a3e9a2b1c01900263db22b0c6451fc5156632290c683f303a40fc80e28aa3191486d454fa44e236c8a4454d85aa206a227c44f001600147ce444fa02e001c7b144338c8a4502190c00f00123e820fcc32103f10fe67ff844f20fd0e76219807e863b03ac18e83f908290dc623485ff03c50ab6236867c822b1d5c156856f0229031631086dd06820314060839d06e229fa092c12524f915068c49137234600b487645178c8a1904831450d8a2e143229dd0550c7a414a292c0190a4914ae2bd931715f60fa2292c4fd0a62290a11ec23d08da248228fc2a706750d660be852f020d06f60de83dd06b1147617581568a371fb43f4886b0a3322e45ac4491843640fa1c9c49105210d161c98369068909e618f82788a2f0c6418f853485bb08840f541a78c460c6c190829082af069c31181570fc20a42081c1030aee0b6c03e42a581fe01f415282dd0aed1436108807c89ff10a429e841489eb001c0058f6089ab1354266c01f0999135626a9069002a3d9a26ac01b00321352192c3250c3d136626c927b0b2e49b226cc5930b2a49d226bc01106fd13560088f80899b00640098f6a81071c8419a808286ff000c3fa930106fd0ebe31483ae898f4a5c31e9298898b001c7c344bd8016400225cc63d24491176164845c8967190491044b18c823f7a254c6412329126e232891e87530ea485142fb85f603a224bc59d00fd124e2a58113024e043a248c09f0529121e8059033066a4112138c2f7023109a631781fb855607ec3ef827104d2075a23fc51320410b4600482d0876700341d943658c5620820b0c36502c109563178254832f0e3c0cb43d98c560f62125c00f04950fa600783e888d318ac3d14269863209a2231c6d7087d01060208eb088c31d34366862b0e0e0dcc3d1445d859a476222dc63f22a511565108658889f086c85540d181a201320cbc5f3032d103e10d924c82ff15c40bf4275853a4952092d16325264b14016912a81a7150403f40d180fe15c406980d104ea04920bfc56b01c505860bf85cb02c10fee0708a5e872f14ec3fc436ba13241e48489069005a424a1b3c5cf00fd0d762a2840e83a70a7410d92ff001624b20bbc1d305da05da198c2ef0db200cc1cb86268627168428784ee837b1fa445d88cd037a0d62179c59311d10b8e17982e300f90bee2b084f085c30abc28a80e68527269453b42518ede126a124c5450492105211fc57b262e155211dc6d709e908a62368080844b11bc048421d824e013210ac007139107fe40992eb00ea0fac0ad88d083fb086c2398182836f17ac3ea88a08363176c34287b4835f11fc03f41ad97620aac08e85768357006c7b641a98e9a18841a6865f04ee08520cdc53502ef027c06241679f0600647b64165895628ba04fc3671cbe069c04f41458c5a035a07fc2a7020502f627980af8a1601fa053c3131f9902962368797089d027e3f0807c813710ac21a8fbe811318b40d840778c6e29d2020c041013d010e0d581a900ed01060208e9d0856010c70680411d3a06b40d781a9014a363400980bd082a104c293849902020224418882d10560b3c1588e53000e00e40f881ed03d6172411d80a7013625840578dea817b39b40218e0d014a363400980411d3a06b40d781a9017a20ac729800703e600e4407883305f502f60528d8d00863834572808989ee004c0d681a90111029602083e11d3902263e381008087010474e80a5142d01060218d8d001203fc70681ad035e02f40a28e6d01123a8c20a8417083212640b28041101a0b3c43581671bd6216c755830b00b638ca0b3c1af0352004404c4165893236340d681af035207c40f681eb05c20bc411d80a7066605946f580110076156404d4165835606bc0d480af048a05644b6817700f905160218d8d028a))))) (q (q (q (ReplayFast.packedGroup 6 0x144c07b848901dd14a694d81e5224d144636d81e51f0514067fb851b1fc50ba60fa81110db605143ec82f50036190436d84b30a36493213cc2f50c5a03ec13c85110a0e0be405786c914a61e2a04ec1f5013a191c36d8145001e191417482650a8a190494a42e98db60514294409d822207d404e8647025e035447685a30c82149c132922e818b440c12e923c813b191c04e82e9018a003c1bec089240d031608881f5025e018436d81d903ca0bd421a82650a7a151420280ff00a201fc157857705020f7c062850c85d3027400781f50db6051490c42bb878e0aec2fa410f8a8e049c08781138a8e044a04ec111013a076c23283e1003611c4061c7e9119a030c917409d822207d436d812f03b20ba40f282f5086a1f4c13284990a7a1514202807f00c20a0456c80cd0422126c1be809d0c82445224dc04d01fe014411a80d901150ba624d82e92431035620286db01aa018403f8441019a0872174c01b0db6146c916872f0cca1722067c4050db6049c17480cf0225101636d840489371b6c23881e504ca149c2a291030a9a48fa0fac64703e90b0e0ed849b15ad07d616181f48137026c4a442c3800e003c32082c28613190494242c3a45e48841f08fc883eb191c0fa42a58b2617920fac1f50f850a063e985010391032e36e812705d2032c15241f5850216cc08890a7214a16fc0fa82c3002a252432084351ef10b0e130864108da437a140c1110b6618a43328309062a0e6c52382c10b7e0b0c00a8949083210d47b88f6f1efa0a047bd42c38c52199416087f5111e0b0a184c6290cca432c1cd8a47058242e42d590d721b2430427e83090a56223a2d9c5b70222173c2d980890222006c3a0931500064bac90d85db8bb2155491e45d9948e19040ef45cf8036173c31692290bab07dc27b83fd08ca09822e7c01b0fd22334238809725461a5c94045cba45a1a5c90c45b78222172c33286290582291c1cd85b30b6d173690983ef240d16de00d87f5111e16da2e5c01b0fd223342388097245d17260ec82c1138916fe21589488b5716fc2d5449b89ee126a2dfc6d5051916de320927125760c2495c45b380361c8a2d7c47304c116b620c881085430a8400145ab8c8a43622abc7e90aad168e164881a8ad319a452382f50841138e922863f2455137e841800d1ff90446088874a897f13dc26f84be884b483c34d8fbc87e74894184922285bf190481f41118c8e0442150c2a125bd0b0e85890a1061242ba150c29703fd07e632292248223016408841f58c824312088c9e90222002c003852d1ebe07d416f83f303f1044602e866905420444259826b107e06ac50c89370c82140c14e9210822310944f4805d054206ac3a093150fd219a40888a47107d0a8621289e900ba19a4150801f00363ffc8358a4704ca0f8421a8185215e149c85190b1047e0f5c4478477061242ac1cd90a085431d0498a8669148e09941f085270c82138c1509220835700540d541c78586071a294c6412501109632084248843082429486db0b4619a4210452d801e002c81a4425a48a19a452385a30db60bd42948209245e1086242856f0bae1e342b48784846f08dc09687e708420db430b4421846e04b43d785b086471d5c53d832305210f9e36a8a0886cf0af4366874d1455011e02380890691063e05682f704822ecc0c7430f8a5a0b4a15ac2eb0725011e8a4845b008d06d623683e6808f452c8a681b506ce108443d913102de011a0dac367084221ec1879131229605bc21281b50c621e5435388f30e9a149c1ef84b700fe104c3d78419056a13dc35e41b582de451c12387cf0c621e5436686a711e61d3429383df0e6e01fc15e83d90f5e0a5c0da82b48aaf2334264430fa262108443d8367229a155c187457380fa1eb415b8192861f05bc8a58047801e089c8728425008e41ec00c8a95040b11b48a84047848e0644315874d061e0f7c0f8820508aa01f420c846109ee011a2abc3b510f509161228a4a8a7f004448444d7853a001c26b44cb841613a437f84350fa618ac566443b8b2214c400982d2885311b434d4425a28e25448aa44218842453a1a9c0d306a5108643d845b08c6452a035c54900d5027e36e82eb013e2492202c59f14d909fe434888f04fe162a05fc20b017d0fd600884da87db1b442af43bf859a00644e343bd8022146a1b8c07f085e055a1b3c725227d0d6e00a850283631e040c4852308c206c40f1422b87c210ac11540d78c5a035a198c74d0d9a0cc2128c1f304a10cc62a58352863f1b64177854b030a0d6c1984317801e4b8c0ee89c685c70abc3f38777032508f6236800f06e213dc11e85fb0f220a5c0c9410b817a144c0fa8573021610141b3831700fd0afe504842b0c5a1a043628429015e0fd213cc4cb01dd07ae23680b082b3151c210415782b2105209bd1650c824512047c15711e900ce2e280ad011e00cc102827882671d34366862d03d60f7c0c88205026e04cc23041eb8f1610ac31b81eb117a197c56584cf057e04cc24583f4826f0b8c03e842503dd011e366855f0e9a1af40238527052e04dc1a9430f83d60c143a6862b04da0fb2128c4fd001e0a742ab83be84571b343a68781035208ac1de8319063e1cdc0c982510f9d07360b18523087610dc0e681e30bb601fa065c0cb0422012a03cc20f0fa601e457f81c90146) (q (ReplayFast.packedGroup 6 0xafe25c92208543118c22286df03ca0afa131c413096e133c1508262857f26a4884423180ee282417c82bf0cd504d6900863d23f9037e06f86550d8e08c206fc6290d46196c1a7813501bd0aa62e8813f0b350a8617382db0c56197427882a9067509762a3850b017909462a38959096e083207dc0fb017508ae1b4818a843b3e340089076832b065403f42138eae29ec5d5421194923e1a0cac171032907de2d084e683bf26d48c741dd88f2108c54484e881771e2c1168ad9096e133c05d82f883b712b451741c9853a48c20b0c0070ba9008e0119266821f19147e6401f82be016c00f409b813627e2065c297120d026e27e8086804718f4934401f803e008c0af809b0db605140af8023003e026c005800f0c8e032c02a904d086a10140ab409b8016026c044864700aa416204dc00b001e0154828401f8c8e007c0b086db04f2008c320810e803f191c4f481db0db610f42a281c90222026c0fc86db087a151400f82f503b903ce21680f302ad077600a86db0a36251a00fc6db087a151417a8511003e191428041db93d2072404d8023243a008c7e2801503b6199431482c11101076e3f487a12485072601189e904ca1f0c2a2889c838f03dc28d903c82c3008c3e140f78fd223342378a6f0991026e088802308e2076432092b10db610fc3cc40238222011c0af8023013603dc3238089000e002c16180551ec903de011815f00aa14b2065c055089d026e011800b001e04440af86470135008e32380230222011c06580f7002a0b0c2df8fc081ef0c342938a1713d1032e011811103b219043cc81df07cd008e32380230222011c0af80cb01ee12ca07ec0151f9503de2c9864124aa0154301846f207d032e2c989e90de2254c4a4872108321fa400a8fbf014a3f1a011c6470045028e14e81c68047008c08880a306121764238923d04a23f0a051c1112436008c088804702be07644de802d0fa610d4051821d2205026e04d805520ad026e0448055209d008e088804702be008c003800b001e032c04d837a8197015481c40238222011c0af80cb0fb2008c87e801f0fd2239c46681c907b61a5c2e68953241d008e3ec802301fa27a44b588cd01ee16f488440fd811203f487f40238b2605840ee802303b625ac18784f709fa06d40fb85bd221507de157895308d249420b0c1d9073605840fb8357220e1a5488541f791ce1e841f7924e83bb0f6c2c99101003e1fa43f288e7119a48cc1f785cb094a48c20b0c6dd033a1f9c315855f06821ddc171846b0601032e088804703ba21d4065864713d2022418f81f88197191c0ec821102c2164c91884fd0c0607dc2378015206e032c7e0421183b20674177889e83bb077490541f3843611dc15041dd84220c7c3e241c98b26481c02a903303ba4824011830f0b5e0724332920e83bb0f843c58fbd0932005497c41db804625ac97c88e71172138420083e882c30c7c44f415f8c8e057c01c800702c202247e0416187c227a20afc0390016003c088809d008e190402b905280730cbc3238038821f051495040e58db6051201cc039021e057c32289e9111e006c0ec883b045620fc14e89ff03ba4b8a01cc0e5007205820ddd0a5215203c48354161821e044404e80470c8e015c8528161002a007c7b680c520d505860dd829d02c106ee3ac82df215e01d44a990aa82c30584062860920d505861ad8f6c81cb00e408890a68073044404e804700ae00e2062c7d3086a087432789f080730b7c00d810f022202740238759018a01d401c4087a462254c9164039821e057c4478039010e487a03ac00310261fa44878473043619f496f8075053a0582043c6650c52254c16083f28073044404e8047021e031400d800310260ac43f488cd08de0f244fc84f70c8e021c0f980b50a0600e4038829702360392043cfc902220274023846f13f213dc5be810f0542021c54a922a810f27e427b87e91172225c20c88cd0e8213f40dd82c912ae021a0ddc1bb25c60a5c0738127221106ee0f881bb13e20cdc88687ff221503160af888f0036486c06281db246d031659d8379247a031414e8549066e48fa0edc01b03b60846323922883b71fa445c88e70bb5043e0878111013a011c003800b03ea19047e4903f03b62b5c244818c83eb015c29641c9a42a0f9c903410f90ea0cbc04e839b0222011c483829700361d1c32092df00ae124207bc49d061503561a387d2819f19147be409d8c8e07d4088809d019e0c5436d82f504f2001c00a90a72146146c27540cf813a07d4067800f001603547b98f7101ee3d5a06ac09d03ea003c36d80d504f209942a2855881ab051485f40cf813a07d408880cf1ee607647ba86db04f20bd40f28f711eee135428d40cf819e07d4202809d0db604bc08881d901aa043c21a87d304ca0bd424c853d16f2151403f82ff09a2133c0e481f1042608443e2825d04c615bc2bf8451118623349808357038a41b414e907484bb1b6c09685150c56157c21c87750efa093438783a5056e01f206ac6db028a04bc85b90cb217e0354838801f0fea146c44790cd04ba254c86840cf825e07d41ca8405013a04440ec80cf05d210d43e9826505ea14f42a2807f15b2018406682810422126a174c12f072a033c36d8145217e432c838801f0a360bd4866409d85d202740fa800f000e1b6c0a284b081ef) (ReplayFast.packedGroup 6 0xb74018808a80a302ec02b83950226118c07f840501b6077c29e807f0862014415580bb00ae0e54089846301fe101406d81df0a7a01fc2188051019a013406e80d90b35077e23183d50a120fec0b9c431019a014406e804c81b302ec07f840501b6015c1ca811308c61b7c222843d0a7a038421880cd00a2104c026804f01b22b64045826f05ea08d206dc6df0b0a0e4c9b2853d05b60b74110807f01b605ca0afc2e103bd02ee23180ba821f46540048fa2817702ec13c810f00f2057a12ed26922b2499c8e782d5129906fe22e817d1689057e08780bb080a1b6c0af843d0a7a01fc218841309a2293a0afc0bb01be06fc007815f237906fe3a59166821f06fc087815d03f246f20dfc0df037e002449b41bf83a2252a087c0df021e042a0cac4c5133d043e007800903a2159205dc4630176065412e8079032a05740df81f901be06fc004810e8527069c0029034837f037c7d58009237906560ca80bb0a8e09920cac0bb04ba037c0c3c45302173efc0039176819f28140c340bb821601e405d80cf01be3d9c004808920dd042e05d80cf01be0654833800f021641ba067c089037e01e40df80bb01be057414985590012033a149cf6b0012424a0dfc195037e042e222810a837f111406f80bb037e015c02382e905264202174c0bb01be003c864859705dd06fe26f800f0979065605d80df032a02f605e8f69001e3dc205ec0070012420a05dc0bb00f202f406f81bf0112191488d80091f1906fe05e80bb02ba43d205ec0bb00f202f405d80df037e3f5c004926b0a2611f20dfc089037e02f406f864524d200247ea42e1801200347b041bf817a02ec170808901be111417481d100ae45645bc817d0b2e06fc01f854f0b622dba174cfad0012473a170c0df02ba3eb4002902483bf3f440029046817b02ec03c80bd01be0b8c087800903f1069e7af800d1f7d02f604480bb017a01e406f81a702ba476a0d3c00903a23eea05ec0bb00f202ec06f80bd034e3f8c0e88fb8834f037c2228005001241540df805716f245842d8803f0a9e05f439940bd859a047405e81a683ab18f47ef41a7834e075402b8f9483ab037c0e880571f21069e06f81a702ba3eba0d3c00d03a23d7205ec0df001202f402b815d228102f606f8009000a057481340bb81be111405d80bd21d2003c003911102163e1205ed0e7088a003c00380bd1f1e042c88e40bd8016001c007844503aa02f40858f8c817b003c003800b03aa111408584451eb23e2405e81a683ab111488d90052232015c0d3c4a30896011a05ec513017a200c29c84c10af104c64bf9198817702ec0ef80df017604c42228007034e042c7ea41a7888a037c05d8131000e042c3b2413183be003c01140bb81be04c422280ba826304c48c38445066e015c023817d066a165c08e934b059a128c8db4187947e45a2098c00f098e003c222813100ae011c0be83350b2e04749a582cd09464a52098c00f001614ea08ec17d066a165c30241178dbe0474155813100da0a441c88301078a069c1a58117030d05ee15e817b2649055607481d502aa075a06fc46301bd08de11b87e7033a0b8419f831b0601037e44e80de84bb09742a142e38682285a143c63d2211040e16d82e7020601f41b98286851318842b7413580ae011a06fc0df02ba037c09a91bb04a318bc08e413581be057409a41bb969608041f2413585d204d40dd844504a2022487b41bb81be01e40dd82e309a906ee3f488cd026a06ec8e690f5227e083424c884e837743d4106805709320a248114135826a46f40cac42b08fd04d609a846d01be01e42668a94826b04d406f807908c603b431784d5211e3eac8e582cd138e0a5c091902308de24f410b81d6826b118c09a40df81be06ec1a340f185ea132c1e180f106f2065410983de83770d3c17a84cb04f203c41ff91070db613740dd90ff077a3e0a1a7c463069e09e415f82f5099611b42b18a94869f0bd423183d2868f037c174c0f121ea0bd413c86db238a46f4174908e816f1b3405b4341835e03ea11bc62b046d0c6618c84f0867710bc2b543378a5a1942057c507015d040e9b28102865f12042be424b8496113a00fc1b9003d07fe00681fe816f18bc05b432788a24be44648847111a1e6a0fbc6d103ee0c5621e830f8a7a0dc2185c01906fd0be619a88f7109d066e17c856d14a60f343ab40df81be066c160c463113d066e22280fb088a066c1608046852742348459089066a165c14942efa16a4314863832720dd0ba6370851885830b04171c547082e256422284b68583118c0e384630552165c160921122120cd41b042c1867a26a20cdc46312b6118c0e3844504a2118c0ee819b0da20b0431e92151f9a135c92d42c1a4223f2426b925485534964150c63d24bd066e21e852708c60afc0cd89a9003218f407b80572085066e9088fc92212495c00882cd138e276407b82970236045c81f40df8dbe10fc443844508c602ec06f846312b5037e22280df008e066c23181c683371614293819b057a206c1504263a23218f488d40df88c6037c0e3d0b10c7a42b206fc2a103360b9c16d85850786118c22286df03ca006406f841304c612dc26783ed042619840f884f110ce0cea06fc2a103360b9c16d85850786118c22286df03ca10bc03f805703ee0784154821301be006423186df038e))) (q (ReplayFast.packedGroup 6 0xb2408e409d808a00042dd86f1025e000494890c324ca0cd404e818f222e05f49a584a3251902760009291251e4a34251844a80cb00b487340458de2033c36a800104ca1f4c99185270a9612642658045013a462c84391ab21de45bc236817d00320b24032844c813b0004022812f013a003c8fa90fb06d61b843d040dba1521be488240cf8de2033c0008988819f02743e98265000212dc06784cb0f81033e4a9833a817700341124077a4aa18f492d406d873e080c03e4045a3ae007c8c940018176151c000885b008a01dc16080bb0a8e1614067806d00020e740e884150832118c02a850f09de15fc04289b880db02ec2a38445019e05740008417073a0c4c02381d100da105420c84990b0a015428784ef0afe114404288c9090e211c446814302f60a1203bc46300ee036c231922481b718f491040bb88c6036c05d80010dbe10f418780bb0dbe143c53685d305f503761c982db063205e403e40db819e227a057c00d010901de03b80010786076c215878b015e0fdc070815681b3003407b40c1801a079a05dc89f018202ec13c80da8183030490880c12212030406c83c3042602fc91081d124aa3f24495861102ba460205fc3af017d036606c80c12442495c06e923b22a6038c92c833514ee223c978892b109e0b5c7e440e381e60002070c48b0335037e19c83d10d3d0306060805b000103760fb800081830304000805d02ba011a060c0d9018226a206cc05d0001030606080d901b7000427f8077042618b42158a1704620f7c0ab845509da122c19440d984f2030603680010c7a497c912923f242a0cd42cb80c1099223244668847111a03d2067c001019b015433b40c180aa410a042c46f25e61322036c6db0002101418a40018002030406680cf010a01b406640cf819e045a066c0cd010a151c1998959092e01fc28784ee819b033485680cd01b2190484740cd810a02ec06640d98002118c0dd40cd819e033406c86d7092623b487a40d9913e033e0ae8000819b118c06c80cf019a04dc06080cf019a489490a80db2396261412940db801a037482140cd819e03643cf80cf0182033406d86452375036e454802f239903360be80c1019e0364066800d01da0bfc06c80dd16f2036a06ec0590109036e01f848719b22d7206cc05f0109033607682ff16f20332067c0ed03760002064c3251245030604280c101920482066c24d07521c4c12e81bf0865032604280010c6a1082060c0850cd2240c000c001017603ec00040bb835e100c08484148147199c8dc402f8c824962000c02f01460002036c5690a8a121403683d481471b7c1e1808b00fe125c536408b895629e2000c0a30002022c23192ba81171904000808b0176028e051808b805e05dc04540bb88c647c2051c0011289026631e92c280db1674124835d16fe10bc24b402f858200bc9088463119500be04c8085005e01b4878854712b2083422f84ef0a1e05a2036c02f08c62002017c099010a00bc05d805f00b24964910800f22a60cd4884903f0a8e01b42498959041a0564312845708be495427781d3014605a42eb8a67249902ee04c8085005e118c02f82a1097218f48ab8335221a150c10681590832117c92d84ef053a13dc13f857b07d1026604c90ad0132118c31e90b08133021401780990176118c02c827d066a0cdc4539184817700bc042809901764884007801908c6017c0018741260222341bb829d22a60cd437c8a770afe04b496740bb805e021404c80bb001e0064231805f00061d04980888d0c7a0ddc14e9157066a1be42bf81a2817700bc042846300be01642a78337114e489204cc4630551022e0008030810b0004022c463006100e695f863d257100c691d863d247d00be2b48001005e00c402280010e1600e48e0404588c600bc0308379080a169c36d82f5051203c2018c66f209e002c8c8402f88c6016436d81e5000201640178031010a015c0224085a12e00e48424045805e0164023800100620214022852714be167c1ce4085a1da00e487c4045903601148f882cd23a100c601780590002118c02b803121aa014631e90d88063011c36d843d0a7a149c00083ff00a2206c1b182bd093207bc5c78413068a0e84217803080a30e1431e8528806303bc070813f0f1100be23186db0926000402c802f00620bfc028801f234a462487682cb00ae2de4023824d129901468b6800f23a9011600f8645234d00c60ee81d1021500be860800f2109000617180310176037c017824b08c61b7c0008445010a022c28f809904ca10d43e980c50786149c24c84b7099e134411b804506461984026850d0236014419f859b052a15fc15e845111ae041204cc0df005e19dc125408b805e11140304085817600bc22281a500c100be171802f0063094405d402f805e00c406f8463019e021400780070ac102163228130805f00c405d86df01be000422284630b0a0e4c04281d1056a015c29382bd017a011c0ca817d020e20c4167802f03aa3f8a017c001000e00bc08784a30131014636f812901ba0a4406480c0806300c405d8057072a044c23186df087a14f4028859b14da05cc03f405180a2111402b85b1045a1f4a022c263001e26ea018c0bb0dbe161429e8051006229b423a807e806302ec36f839305ce015c22285b1176a07842e98175045a038c1538413008a) (q (ReplayFast.packedGroup 6 0x211c25f4135a45248ec09a923e8293287491a411f80b606fc02a805d0b6a0a7c02380cd007e45d48c39013230245ec7cd81490e42001430d90e68233047c3e682f10231041e31e810683cb18fc81f41e19fd218f47f641df8c8618fc83141db8c8648920ead20d010a48da0aac1552315074e07890328397286c90441bf8b8e45e20ddc247048a0644230807c835f021443c41a58b7e43fa04cc0992579068e012803083374bc498b87f50812213a0ccc63f24ad065631f9108830b18fc0bdc64324ad05e639592b082d318fc0b441758c7e49120b9c63d246505a6321912c82b305bc40040eb819a02fe05f826504b603ac2114157a1ce063c4004155810a468a032c047053e16d401f814900ca45da0a4c047066a063c3e58cfb0f76461209fc015121104de24481e8826b165419a8a0a8263015412541298a9202b45c182708097049c211820b09d20bc41dc804a82430cac3f3411d857a102a08bc2f70331044e23f8149086e0cbc03f410f8da20512084cf7900323e2207dcf7100320842012c0890172021432280fb001e009400a89130c8a190400f92d2804b111413d80251f9903ee0fc80b98052221a039c4fd122900a601482bf010a01cc05c80fb020f4964078903e81f7021431e80f3a4be03c482140b9810a003c079863d24b2033c05c40f3810a003c92f80fb019f164429f402980520afa053d041215e11bc0824029810a25440078073014e00a431e80cf0ab60f8c434888f121a13dc1bb829700ee410c31589530d9e0f4c387821b0f220ab2067c46f08da03ca014c0cf001e01dc81f8953081e0f4c54a855b10d200a44574105801e2cb2067c46f08da41844a9905c814f01cc04280a70c7a033c07dc0552161033e007844505e604d2053c085014e02e602a90ac814f003c222853f0b2604d2039c44504f60094053402ba446254c90f4029805600a40394085800202e40ec8089088a09ec00080cd019e021419091c31f8a000402b80fa819f033404280010642011c8e18fc5019e03ee81d846f0002491454a8013220a18f41139248819f00048be8063019e015485440cf8002085400884d70ef6250c3f692470f42211492189532496165c19a876903860502066c0fb008a038c37e404981c2033a022c07901f6011402482650fa6149c24c853322ea007c90b404980024832022c3e100f20114023805b008a011c02b80fb22ea481c8dd81f5214240cc23780cd00922cd487e40fb80f203d61f0802522f60094022914d01ea03ec082800f00b6429c00d87e911ce22e4322923f0dd2155427b923d0d9a10d42af81e3069a1ffc33f8276820b009490d40fb800248da07ac045004a45348e080570ced00961f0802481ab4bc41c040d185720552012c079004900de0068556804b041406880d501f600dc02b805b004a42cc0788ffe804b0cdc012801b01ea1d0400187e9262a4bac3228317152a1ba42aa829708de13dc82084692085041600087c3006d03ee03c8037003e1d2a07ac33720260d543f4846f093219c2068c07901a2035401b800100ae016c90e9227066e428c2c8801b0a6d034601b801f00f212a204ec00104ca10d406284430c2a034201bc0f501c600dc07d8057013a408c006846f04ca10d43e9852700ce0f5c8e691c912a60d9207dc045227d00de07a80e301aa03ec02b805b211e472c811846f00f203148b3803721e903ee00087c081ab011406a40f581c646f2079d06512a6417a078c59108de02bc57c8066806f003c29882cd077e00642ef89d9052e13dc01b40e3819a038613284230e5a02fa06dd2550f2a4932024c1850b8a0bdc024855c81ab01e402340d18ae21834068404587c20354022920a81ab011406a80db01c219140718079008a04bc00082330a81038e03c91a681ab011406a80db003e0384920821f005a440c91e8645066248fa070c0450612036e06d80e101c5033606680ce81c701148e080cd214d038607180e081df056c48540e3808a08cc04680cf0f31038606a802d008a440a06dc0452435035621a804500024ac4432804500024ac420a80010c7a108c05f872d256501161f086f1008a033400080b98f86027600091c2810b000490e404580f20004022809d010a136405c86f10002462c8e990bb001e035205cc045010a0274378800109b204bc8c590bb001e033c0c79113067a49da042c09d008a02e43788085000245f2042c00f01b603842cb833501c609040c2854b093210643bc8451010a2324423888d1146050497f81c30ed1038e19a800f0002038c84c873f20e5038e2cb800f00020d8487d80d58036035206dc00101b6038c2a8909881c70cd42cb800f00021f4c24c845125f2232400d888d114626848fc40db800247ec32292c881730274022812f01b602e4067818f00c902e6016859303b204bc0078951019e1c4c0c7910f066a252439084191096224405280850282050c181828505360a641c381c305b2231c44d84fb0171036e000812f01b6421c86e85c1001e0cd4067818f20e60b5c19340db800204bc2da80db053e46c419a80cf031e2de4877817d007e2dba06dc12f01c6033c0c7800f01c20cd400080da81c7165c070c0012495033e0008265086a1f4c1218423041613a4086828103950276022809d0de204bc0009291218649948eb8645251e033c0559116819f) (ReplayFast.packedGroup 6 0x18c3ac844500c204bc043923112a618dc2918163245a0ff403a84d30032004424a91011f8205c4485408780f602b2038c29d0dc6002c031812705760a8c0f88207038a0edc1dd8869057a13dc98b8b01136100ae01f802b00e2021c07580a500ae0164023808d21463efc085893f2435023602c8057008e2544016809b12a6023411381a2811b41ac7c19103011a441a052d0351ffe3d7c4a8904112a640f4046825b207102362368104810f075402c903a80e300fc0159219214a48ac81b80711f82004400780592452135c3f6886b011a1a5c0434071807e48ac0369101005a0232036c0592452049c038923100da0adc12f407180e20fbc046c057229501c614e800f0d1501b609383f100d900ae01f800b00e2023405290a31f7e004426b87ed244600ac40a81fd04b6486a052c0a5014e02cc12d80d701cb00b402f915481af442c11380768167029c8548fc5248e254c3569242814f254485484d71f890296005875903aa2544052802d0ac6029c4a980b3214e01d485540b38016000c3f487f526021ba444784f706ee0a5c06b80b31f85035e2348024814f018c91e80a71f95029604d8953014a089c0128fc3214e02ce3569238814b440c8358f830852441a04dd23d2216089c012408d81d601c601f9219214a48ac0388fc1011a48a412d84d72461023600580110fda205423781fd013501c601f922b243201c402f914b005a440405281270016018c371829d05760a8c0f8858b076e21a415e93170d6226c2038d0a5001648a4237807122020064063809a80e348a4852804d245d00ee27b80e901ce056c08d807107ba00ea026c12708de002c25183c90796230c20c881325d601341f580b309ee03bc038403f8db6051401f8001011a40dc02c9228811b00fc36d8001243248a4104866909ee1454918829d0016189c1d388b906a211dc397403f811a00fc00586db0002039490c90a5012711bc00083ad01ee0064880408d8002023401f812922021b6c0a28092815b135c7e040938db6000490c90a5001e006400187f50a364c04447922d01260e34388408d800201ae02b90368043005c01486d7011a0084056805501ae01aa063c00b03e501ae19b85f70c7e01aa046c19500d30174034406b81ee40fa034c05b00d500fe00089c08073190c063403194e629a2014c017000201a4011c0010085005e01f8029073600fc01483b5002e0174046803f00520e6c01f8029076a00c4011803f002e00a401c802511a500e602e8953115a254401c4023807e00a41da80ff002e00c40128107004500c601f8029076a256a014c02902de005c02e803103a90376941808524c900c606e8031005200fc00b816f022e483c4a880f3249d045e083921f01bb00c400b802901ba041c01f805d02de03340988117023211b409a90fd152e3ef209ac031002e00a406e803f12a203cc7e58a972215047e0168046823305bc02e920b12a203cc91e4117820e005c01f805d005205bc0668131006203743ac80ff240e3efc87f801300aa40d42d7807481ff041c02e921a806345fc00b802901ba041c02e816f0062033409880ff08da3e6c54b90e681ff041c8bb40dd831e152c08b4031820e005c02e802902de4644113805b0a8100a600b810712b600c401488d301ba00fa018c05d0061037636e809f26ca03fc06e41078112005a05cc00f017101f600580071ec9005e00b803f26ca1b74122839305b603fc03e40c78c7e4b3205cc0071fb9005e00b922b02ea005e00b92091436005e01f805d00b6011c08380170232031c36a828d22f248640078953017248c208cc05d002e48a2083c01700ba016c02389c1245245e402a922d206e002c239891f070613dc46681bb03920e9a079c247048a06442b940c7802e270205cc73107dd02b602e8a62802f171c02e818500b6011c531863f002e3f2403d85e1244200b48844017800e005c18684070b31029612d923081330a5c1ec4069833248ca021c63d0c8648ba01fc03f00860174034408d835e05e2034c1d500cf05bc4c54065a56a021493d404389c600fe034806700aa017401f816f0086041c079404382de00c201fc06900ca016c033805d0b6a01540078047007e02342ca80990e26091c0c787cf015a252439088d501e210644258487014a010c0a1814119f60e3c0e188c70ed213e427d894325e24c5c2ad884f0fba119c35981b6815b482c0169102813300c401281d2811b076402383db242e00b4887818f01720262032c06700ba016c03480c707b6461c8c0806522e9019e046806680d301a40b780ad01f3022415f40c782b24602056c08d00d102a603d8fc0811b05bc0c289c080d3016c08f806700ba01a4066837d008e01542ca80890a5a486c7df8909004a004c0c781a480d3019c044922680cf016c08f805d00aa00fc0a4804703960cd42ca85b5023204d404690370016019c88080c701f2223c97f828506ce48c2033c595015a02a405082711356149c3ee806711c201a447d408d8e26079419a8595011a0764005819b0b7a21a4447894305060a143b5876905320af41c481ed05b207c444d8899115e21744048197028e4dc209aca632451046619a8595026a05ec9179233039e1eec441852719f60464880417b82f6002c0ef417b866a066c4478283052e05ec19a8595093a068425a85a51192)))) (q (q (ReplayFast.packedGroup 6 0x9d401f406d88b600aa030d25d0d56496a01ac63f1f2e01847e286e3003a1d0442385fd111e1fa447383db0c860dfc14c80351f06020c0e6825b1ff500d600e8741106605f450080350b19018600e837f053a3f2a01ac52f0b0600d40804051893e213a01fc5fd070100ee00e8358805700ec8bc803b22ea0144015805700760184023808922f600fc7cd800922ed018602c802b80a20184000803b0056017c0aa8f9b20fe01b480d91a5000a033a036c06d000a404a036c8e322f500ae01d907f005600ec0308f9b00220004044824b0fd21d04473917d2262211c44687710746020c8734061807600ac8c3405180a6033201fc0850e4241fc3bd8f9a807700ec01f9208809b211c446806e807f00ec852803b00c201b401f922900a248bc02b90370016015c81b804d053a022a026d03700e248c402686d1025a0b94049814d02fe154a028c03f007601849148051008e01f4917408b811603541e4407d8946170c17c4071a462043c90c403f807600fc038805700f901c601d806d00560184914923500e248bc4e48927002223a431e857f246604b436b923109e60a7426d84f7044501c601d8fc0807f00ac01d806100da48d491482fd008e026401f810f00e102662cb83611f8227244478943050a1dac38f923302524402043c8ff103207f2036c06d007648aa036c03b010e0144036800f011701ec90c406d80760184914807b2432026481b806d0116440204cc5910992030446684f70fd20e9c00c829716424402043c03b2456014401d80612452021c0038fc0810f021c471922e811700644d188250fd221a4447804711ce0ddc0b688d9033d021e2c88fe903c2021c2518297053a169411d8fea810f3fa406a84ba80c3016403040758fda21142ca8257097e0b4a038cfc107ea48c2030c061007601c427484230732082c917824f04da0c140b940718076018403d808708460af4274802b24620a7449c89c7042e0a2c00c86670c52440452b83690316037a030c03b206e00ec01584451f82018490c86ad147a135c91887811381018626b806124610196232818880c348bc31e81b12465014601d802b246900ee01d90a1007600040288065019a3ef490580612419019601d8001241a0164029803b09ea40cc04492071f7a004490887e90c7a239c45c92150aaa484c3c08a0714a211dc2124061800e033a028c03b0056485a01dc02b0076019407a90ad00e2014485990a7004a03c41138fff20d6015c08f405180e201d4030862b00a204cc3a688f3218202f41ef852701a610441ec883911cd0146012805080c3022403090c1017a00942c8822720de004c484407581124322032c065215901be98a808280cb0004032808b2152254485780590c563ffc31e90b1140e1d342c790ab07f211540f884770b59019604490a2807700ac01d806f001e019403a80112476021401284d7042a1fa4434888f0dd20ddc27b829708d2033c9684083866a16543ee80b3050901d600780f500ea3fc404280250b22089c0b3890880cb01bc007803b0056020c032809911c6021204cc02b007601bc00081d512a248f431e862b247e23cc3c0874d0cd60f7c06985210f5e078a032c0110002003c0328951248200944e487e910d2223c374837709ee023614b846924b9020e00780f500ea3f0c0428025094616444a882270a660cf429388f31f1501d607a8fce80df00ec07a8089000200ac06e806f1fbe001c94b80cf250901be044803b0002037407a802b00de001c91388e301ea18f494486a7000e135c10a80750b7221a4447874d07be0ddc04c807e80df3f6c7f280250946164438982270d4e1694299808d019213dc293890911e6092c7f08539053a020c023403d802200f201dc089000200ac029803b248a000402980b91f8a0004045863d2492089c8828a2d09ae21a4447924701360dda029c00101c209941d7820b084610d4121810d00a6197402c806e8077022401580a52442003c7e4801100b240fc05a82150fd21fb40018869111e1ba440a82b106ee0a5c01d40a5814a029c02c80ad017e089c0088951001e08543f48869111e1ba41bb84f7052e11a4072910a817f003c31e8011042a1fa43a0888f11ce211c05f805f22ad02fe01683350b2a0a143ee910d016704740a140ad92a2022c7af8fcb0c5618f47e682270e9a281c0b384551f8e10642ba40a792a2497402c8567140e0a82052cfbf0216022c26b82152446223c434863d06ee489404dc29711e60f64069408d81f6089c7f1403d816a00f2043c00f00164132038c00100e101d67ed84d7250d01c604290d280c33dc44a88f7a805700ac904802b011245d490390a1001e018490580cd1f7a004403889530a0a483a038c0cd1f7a00448ba9207001e0004906813b2425018603092130d220f02030d207001e4284000920d017e3ef4008813a807f003c0038fd8805700ac8bc907f000245f401f917700c245ec07a8f9b03a200443f488e7117215548c189530a0a45fa030d17722f2460413e800122fa04bc0168156807f00ac0449178805700ac044803f0056429481b80611f82001c0088071246218dc291805907fa48a423280c280e33f0426b90a480c301ec015403f805602240158061245200fc1359230807f0184914805f007e48ac852800b053a0c2c88080710159018601590a50016) (q (ReplayFast.packedGroup 6 0x1aac44f4045802a0252021c14b041e01641af403d8012069a01dc64524bd00e6133801506dd00d6044837a806700040ea402583720092010c021000d00a601480068063111402240038372000a00bc017000d00ae3a5800722cd008e0c682c500fd00762848374800f00ac4ad8003800e000c0bb8185003a001c001800102ee48ca00ec023000700ac001924910c2000e003816f038e00d40078003009600ac00183ff007a00c2001c03d000e0074001816f01c648ca001c01d007a00d400780070006001c0b7923f24ae01247e6910d05e6497c0d980470b22015c019809108de410a001c0031f8248cc914922f0db20bb447182f3052a48d41a18046800700640b7923f12ba1d04001925f152a4c54975846d0aaa49444a9925a803b007401d8042803b007401e8035000e26fc389800f050e0bac28e81b314ae24a408a81ed171e0f7c0f88e5f051e0a5c25b858b082621a420c857b112a01da00ec035007a007400c80ed0e26003c01c8851001e244c429401d806a00f4003839b0dba14c4389800f00a2188400e8393057a206c0238907055e14c4389831d07be115420c86bd09fa25da028c00f011e4d9436e82bd0206206c1e380470686241c54385870e06189a01ec03d00ce001a019d10b0066496a01ec00702de0614003816f038e00f491989bf007b001c01a803d00a2014c00380610da60e4c175910c80c3003c003925b027608fc434806112520bac0f681f10b160a5c1478e5f171d018601d821c80a7001c01a803d00a2014c369839305d60a1a029c035001e25dc09d80110c7a00ec7e4405180a248cc02991570032003c001874125d64c5401d85551f9a496c369805701460262029c019001e04ec92f925b02420e8a028c00f00a218f40c040518a62006416985250b2a206c15e83930da6497201ec035000e00f40288053013e4492029c00f013e00ec12d821d027644ba028c051013e270a028c669148e027c007863d225604ec008803b0211012604f910c807b0064334800f007a48cc09d8a4724b500f63348525148e01da01ac02b030a00d201dc053009100e691a92332452440421d8fc0806b001c0b789c101f200ae0b78006803b48ac7e09229245a48bc17984a3008e021c03540078056171c0158007006a003c2fb400780a2018401d80390056001c00e803d093e18fc038806e807b0ffc01e820b084613a41cc824f04da0c14018404b893e01ea01dc03b0072001c015804b0bfa223c434838d00fa127c31f807b248901f631f92b90416108c274819104560c12025c04b03b901ee00e87e9037a123a01cc07b0072001c33386290096189c36b81dc80f700ac00380390c7e17f401a888f10d2017c02581dd140e0e34092406580b240fa01dc02b006a17da01cc061007600ac01a800700f601942fe888f10d218fc01c838d04724b2a032c07d003a17f43f48869111e23341c681eb247a1454032407d803a17f4434888f071a486c24f92f90afe04b4911407b80560f3c01580350bee007431f8059018e40fa01dc03b006a00ac906807d240e00743f488cd010601ec93740838fd206d4905407da40e0164907801d000640cc10d865308ee0a5c0ff407b893e06f4058406590d2223c1bb8297071a190c91e8469247d00ee003802b007617f4434888f0c7e111c0328376807700ac003803b003a00d42fe87e910d2223c466863f071a01ec24f80b1037a076c11c929280f718fc1ff803104724ae201dc05f000e00ac01d85fd088e21a4447838d0472491a032c239071500ee00e83ff0b524dcc1a48423057a18fc01d804b221100f62fe8869111e18fc1c692b8806b01ec003c0070056286c028803d0056019401a801d093e01c60e092f880db07fc4614065805600f401a8175003a1fb443587e9093e18fc2268465037a062491040358056298c01e8035005618fc0c28fc9140e019402b903e80cb4934356869b00ca488201ec03d00a100d601a8061943600aa01ac035000f00ac0038448806b00d4028c4c3005500d60158035008e00f4030801d0fd2233403e806d00e201440418fce80e300743f4806d0bfa223c45c83ff1f86490429a830309ee0a5c234803080db22e4531863f1f92106c4db8953249901860158035008e298c31f82a5248900f6038802a806b01b4015801d0fd222e401a844900c214d427b8209007a020e368801d0fd222e429a84f70c7e1d0492c8335025a15fc315876c807b112400e87e9117214d427b8209083617f44478869071a497419a8285057a07b402c81f1007a4102030c02b00c201f608785f680c317f4447886902260e349114035805600d422d403f9f0600b47df4035805600d403e8175003a1d0442385fd111e1fa447380610116199c3188805007e254c321808324bd00fe01f8297010a00b40b4408b803a1d0442385fd111e1fa4473808b00b2020c049825b0acd026692886ad2085024e12d9226811700fc14b8085005a0b44883805908ee400a042d0ff0c86163411d922480c300743a088470bfa223c3f488e7011619b4042808309ae190c34480608117016426b9223249e1ab4820408589ae488c016910a80fb3f1401585fd111e21a400e87e911ce00d43a088471f7e00b47c180831f9e0e3412d8fca806b00ac01a80710a4618dc99083fd08ca120c31f924d0d3640fa038c63f00df) (ReplayFast.packedGroup 6 0x224183400b801600d400283b0800f004402b800700b2011a003c011000e00d400b80592381005e000801100aa00ac0038035211e005c8fb863f0112477a00bc62d0b7e0b0c0a781610031004631d8137004606342464003802e004c00880031336190492c82af00ae19040ec889f207e11a427b8060802f004c008800300ae12cc41f82df09fa018432389150081004e00880030002015c00e80170025007602b82ab02a2004e1639023000a46fa008c001002600448e1401380021f0a001c001002624cc00987a500260074001802f004248848c08647003e003c917925911aa49540ce82af0fce0e441a5836d0326227a010c6410007004c001801d238e46f431f91bf000a408c02a908f012e18f443591cb0de20c7c7d58ac321e900760098003001600d48e391c10b7e129a009c0010023019c00b400b800200d48e14003807a44fa000c0530006471c31f80008007000400181770309000602980270002000c0bb89c08007002c022800b00020574014801100064822008c0690095002e323800b058d000e026800300170574010400380020134008804d007e000403190370016000c90c810f24620a7400e81f125c60edc00982bd08463f0200ec04d0002000c90c810f2462018c81b800b053a00fc0f682bd138e004c05440038002013402e8063007e06e401486d7206e48a406c80131f82000491490370372000c10584e900b600740508047009e1064220803b246a101403f4063809a0154001405d809a0174001404d90e601160008053237d00fe884863f00024402013c001237d001e02a8006803310347d8401182ba45e2006c15d002d0016013807509ba00140228063001a471400891c90032423c3568fab04e6027200cc477001612bc42d84130a4e106448283ab09ee0a5c234889e802300348e2847709ba001402280630c16002c27e83d707d6149c459826510b620547d58183211d003626e8005008a002c031805d211e01348e4813b002200647d580c521e9001603c80271f56001401f91bd001a11dc8e2805d211e004409d91c9009b281c44f403f8c5e10ac23e8a7102ca05ac22a8481084d003653e80791f5624f410b8011001a4cdc2f191c8804f018c00091c3238201c48b3862f00f201bc7d591c9266e022410b91bd08de009c8dd893d211e016c89f803f0706247c46484f7009a03444a991cc80e301c403ac089237901c60dc91c10002470c03891bb004a245427b84fd23921b342af874d03c611a43c8829705660ecc8e289530f5e01d401881a880eb10bc1a94071a38211bc0318001238601c48e6859100c204e404084f71192472435c88a30da61f9c157870f065620da038c00123860e6c8e2860b00e2472411e889e80e313f433a85fb019644fa037d1c10002470c0448073237901b619a84a100e9019e10087de8097054c0944049805e0442022c01722cd010e00f802f0e9501060179179003e48d201fd13f21ea00b48de403d805e011a01dc597015d00e60268740803b04ac306801c805f014c01786410c8a09a492b402f8f86014401780390c82484402e8641065a010c8844039805e00ec02482b903b200e444f403b8c8200bc01d805905c2012402e927d217a49fc02f84fd0036095c8ad403b805e190432386450082016401a803d065a012402e81ab0fd21d0447388b9007e48c47e092351d4e00ec44a82671222107c20e85890b020e5a01fc55524a900ee02f82fc8073281c05b402f805e009c3e1802f007219143208049266e08bc15c803508f602dc92c8fcd247e48949288591002a0024236845904c213dc401915680731f0c3ec802f0092190492c903f2422164415c847b006a00e401e803b099223343f4805b035500ee2c884c9119223340228f93009a00fa01cc2b908f600d481a8fbf008a012c4738a4108d100be3178051005e07ec01d888100720aac09187c50b221914928822924b500ee01d802f8f8600bc02880390fb2019c09182970c82495490884fd0432015c8a940678b22191c033924f246211b402a80cd03563f2c00492fa80cf13f411484e5245a239c06680551f8e06ac00487e8805f012401740398c5e00e40fd888100de019c01c81fb0a2e0aac0eb821708de00ec2c8806d099100ee0fd8049007501be01c81fb0f89019e01c81fb009501862c880c0807300e4323804900ce48c403080cd01f9019e033903b246e48ac006846f019a1e9c7e2406b88de2d22033c049006a019c0359037208a033401e88d480d713f402480bb0b22245491a4067a07248a400680cd1f86011448b4061a4ba491c91e904108de164400692fa8073012401a864700724984935926324ca03342c88fd102be04fa01cc647006a01849118049006a486c90e9219206a489c2c880cd00b63efc2a7803880c3191c02480352436487490c9227214603342c88fbf052623a491040498092014e000837a8093012443a862f035901263e1837b00920144029889d04f600c402a81ab126e002402b87e9076a2a54390820480a722741bd804900a20ed4029805b00c21904884802d22a5018602d854b073a09543209153249a1a5492a405386f60ed4024805104f600c402981ab0c8244247e4924d207e002412c860909ee13f414b846924a9014e1bd8049088a0c42028c0350965012e01a81f8809318bc0ec86412476))) (q (ReplayFast.packedGroup 3 0x16544804003800a190400880070012000c91d4009800a00bc008800b019a00cc00488750086004c7e180f11f9d004e0178015002601ac8bd40138c8248ec00a8043004a2454039803706b613dc2c8808c801300143209211000a00bc004804700ae0b7a004c00b000a00bc0198007019a061c32080090026015481f4013a14e06ac3914009801600140178033002200b40218007019a061c00d875b001201b4887400980721c8492040058002004400591c3002e470400280130062408c7d5805700aa002489f893f211d005e00091c30016001402c90228023014400391bc80170dec1d840078002003400380350016) (q (ReplayFast.packedGroup 1 0xbc32080032302003c44f80071f92000400a802f0c8246040079245027a086c20786670276036a003c00100924964922805f015609948a991090a4e) (ReplayFast.packedGroup 0 0x20034002864100060194008800b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40872 : (runProg 6 (evenMask 217) (s40872,get4 s40872 0) p40872).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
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
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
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
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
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
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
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
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6487 := (m.poolC false [20, 58] [63] 0 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6707 := (m.poolC false [57, 60] [63] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h57 h66 h67 h69 h73 h74 h85 h111 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s40872 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3335,Z6891,(R u1 Z3 1)⟩,⟨(R u116 Z1019 116),Z4937,Z7625,(R u116 Z1019 116)⟩,⟨Z1770,Z5453,Z1770,Z1770⟩,⟨(R u48 Z2463 48),(R Z6156 u119 119),(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R u69 Z283 69),Z3531,Z7084,(R u69 Z283 69)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5033,(R Z7737 u119 119),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z1955,Z5577,Z1955,Z1955⟩,⟨Z2763,Z6422,Z2763,Z2763⟩⟩,⟨⟨(R Z534 u9 9),Z3762,(R (R Z7334 u21 21) u85 85),(R Z534 u9 9)⟩,⟨Z1411,Z5156,Z1411,Z1411⟩,⟨(R Z2159 u10 10),Z5751,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2989,Z6584,Z2989,Z2989⟩⟩,⟨⟨Z737,Z4775,(R (R (R Z7508 u21 21) u85 85) u119 119),Z737⟩,⟨(R u32 Z1575 32),Z5272,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2301,Z5966,Z2301,Z2301⟩,⟨Z3150,Z6766,Z3150,Z3150⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3392,Z6958,(R u1 Z103 1)⟩,⟨(R Z1119 u21 21),Z4956,(R (R (R Z7648 u21 21) u85 85) u119 119),(R Z1119 u21 21)⟩,⟨(R Z1839 u52 52),Z5499,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u113 Z2507 113),Z6282,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u69 Z329 69),Z3614,(R (R Z7107 u21 21) u85 85),(R u69 Z329 69)⟩,⟨(R Z1330 u10 10),Z5061,(R Z7778 u119 119),(R Z1330 u10 10)⟩,⟨Z1992,Z5624,Z1992,Z1992⟩,⟨Z2783,(R (R Z6456 u21 21) u85 85),Z2783,Z2783⟩⟩,⟨⟨(R Z588 u10 10),Z3842,Z7365,(R Z588 u10 10)⟩,⟨(R u96 Z1451 96),Z5192,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u74 Z2181 74),Z5805,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3018,Z6624,Z3018,Z3018⟩⟩,⟨⟨(R Z773 u111 111),Z4822,Z7538,(R Z773 u111 111)⟩,⟨(R u96 Z1607 96),Z5304,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2328,(R Z6014 u119 119),Z2328,Z2328⟩,⟨Z3180,Z6799,Z3180,Z3180⟩⟩⟩,⟨⟨⟨Z167,Z3441,(R (R Z6979 u21 21) u85 85),Z167⟩,⟨(R Z1170 u21 21),Z4979,(R (R Z7666 u21 21) u85 85),(R Z1170 u21 21)⟩,⟨(R u116 Z1863 116),Z5529,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u51 (R u49 Z2588 49) 51),Z6320,(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩⟩,⟨⟨Z377,Z3658,Z7129,Z377⟩,⟨Z1368,Z5091,Z7816,Z1368⟩,⟨(R u48 Z2044 48),Z5671,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2865 u52 52),(R (R (R Z6480 u21 21) u85 85) u119 119),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z3870,Z7413,(R (R Z643 u5 5) u9 9)⟩,⟨Z1505,Z5217,Z1505,Z1505⟩,⟨Z2223,Z5836,Z2223,Z2223⟩,⟨Z3056,(R Z6692 u119 119),Z3056,Z3056⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4897,(R (R Z7570 u21 21) u85 85),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1646 96),Z5344,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2359 48),(R (R Z6053 u21 21) u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3228,(R (R Z6820 u21 21) u85 85),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R (R u69 Z244 69) u85 85),Z3488,(R Z7031 u119 119),(R (R u69 Z244 69) u85 85)⟩,⟨(R u32 Z1218 32),Z5006,Z7688,(R u32 Z1218 32)⟩,⟨(R u69 Z1917 69),Z5555,(R u69 Z1917 69),(R u69 Z1917 69)⟩,⟨(R u116 (R Z2679 u115 115) 116),Z6372,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3701,(R Z7167 u119 119),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1394,Z5132,Z1394,Z1394⟩,⟨(R (R Z2105 u9 9) u33 33),Z5715,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2942,Z6528,Z2942,Z2942⟩⟩,⟨⟨Z681,Z4734,Z7451,Z681⟩,⟨(R u32 Z1533 32),Z5253,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2255 48),Z5868,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3121,Z6720,Z3121,Z3121⟩⟩,⟨⟨(R u51 Z954 51),Z4921,Z7600,(R u51 Z954 51)⟩,⟨Z1730,Z5377,Z1730,Z1730⟩,⟨(R u48 Z2402 48),Z6096,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6845,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3351,Z6933,(R u1 Z39 1)⟩,⟨(R u116 Z1024 116),Z4941,(R (R Z7634 u21 21) u85 85),(R u116 Z1024 116)⟩,⟨Z1783,Z5463,Z1783,Z1783⟩,⟨(R u48 Z2468 48),Z6240,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨Z293,Z3555,(R Z7091 u119 119),Z293⟩,⟨Z1284,Z5042,Z7746,Z1284⟩,⟨Z1963,Z5581,Z1963,Z1963⟩,⟨Z2770,(R Z6436 u119 119),Z2770,Z2770⟩⟩,⟨⟨Z544,Z3810,(R (R (R Z7339 u21 21) u85 85) u119 119),Z544⟩,⟨(R u32 Z1419 32),Z5163,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u74 Z2166 74),Z5767,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2994,Z6592,Z2994,Z2994⟩⟩,⟨⟨Z741,Z4781,Z7514,Z741⟩,⟨(R u32 Z1579 32),Z5280,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2307,Z5978,Z2307,Z2307⟩,⟨Z3154,(R Z6775 u119 119),Z3154,Z3154⟩⟩⟩,⟨⟨⟨Z147,Z3397,Z6962,Z147⟩,⟨Z1137,Z4966,(R (R Z7652 u21 21) u85 85),Z1137⟩,⟨Z1846,Z5505,Z1846,Z1846⟩,⟨(R u116 (R u113 Z2549 113) 116),Z6292,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩⟩,⟨⟨(R u69 Z340 69),Z3618,(R (R Z7111 u21 21) u85 85),(R u69 Z340 69)⟩,⟨Z1340,Z5065,(R Z7791 u119 119),Z1340⟩,⟨Z1998,Z5646,Z1998,Z1998⟩,⟨(R u51 Z2792 51),(R (R Z6460 u21 21) u85 85),(R u51 Z2792 51),(R u51 Z2792 51)⟩⟩,⟨⟨(R u74 Z605 74),Z3854,Z7375,(R u74 Z605 74)⟩,⟨(R u96 Z1458 96),Z5196,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2193,Z5811,Z2193,Z2193⟩,⟨Z3031,(R Z6638 u119 119),Z3031,Z3031⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4848,Z7545,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1628 32),Z5308,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2341,Z6022,Z2341,Z2341⟩,⟨Z3189,Z6805,Z3189,Z3189⟩⟩⟩,⟨⟨⟨Z187,Z3447,(R Z6988 u119 119),Z187⟩,⟨(R Z1195 u85 85),Z4991,(R (R Z7671 u21 21) u85 85),(R Z1195 u85 85)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5537,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R (R u51 Z2600 51) u52 52),(R Z6336 u119 119),(R (R u51 Z2600 51) u52 52),(R (R u51 Z2600 51) u52 52)⟩⟩,⟨⟨Z385,Z3666,Z7136,Z385⟩,⟨Z1374,Z5097,Z7832,Z1374⟩,⟨(R u48 Z2050 48),Z5686,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u116 Z2885 116),(R (R Z6487 u21 21) u85 85),(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨Z648,Z3874,(R (R Z7424 u21 21) u85 85),Z648⟩,⟨Z1515,Z5225,Z1515,Z1515⟩,⟨Z2231,Z5848,Z2231,Z2231⟩,⟨(R Z3077 u52 52),(R Z6700 u119 119),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z920,Z4903,(R (R Z7575 u21 21) u85 85),Z920⟩,⟨(R u96 Z1650 96),Z5356,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2363 48),Z6060,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3250,(R (R (R Z6825 u21 21) u85 85) u119 119),Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z262,Z3495,Z7055,Z262⟩,⟨(R u96 Z1232 96),Z5014,Z7695,(R u96 Z1232 96)⟩,⟨Z1927,Z5561,Z1927,Z1927⟩,⟨(R u113 Z2724 113),Z6392,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3708,Z7309,(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1398,Z5139,Z1398,Z1398⟩,⟨Z2110,Z5724,Z2110,Z2110⟩,⟨Z2962,Z6540,Z2962,Z2962⟩⟩,⟨⟨Z695,Z4744,Z7491,Z695⟩,⟨(R u96 Z1547 96),Z5260,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2266,Z5872,Z2266,Z2266⟩,⟨(R (R Z3130 u53 53) u57 57),Z6734,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z4925,Z7604,(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5390,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2406 48),Z6120,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3319,(R Z6852 u119 119),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3359,Z6946,(R u1 Z89 1)⟩,⟨(R u116 Z1034 116),Z4945,(R (R (R Z7639 u21 21) u85 85) u119 119),(R u116 Z1034 116)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5473,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2479 112),(R (R Z6248 u21 21) u85 85),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z308,Z3561,Z7096,Z308⟩,⟨(R (R Z1304 u73 73) u81 81),Z5053,Z7753,(R (R Z1304 u73 73) u81 81)⟩,⟨Z1971,Z5585,Z1971,Z1971⟩,⟨Z2775,Z6446,Z2775,Z2775⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z3823,Z7343,(R (R Z559 u67 67) u73 73)⟩,⟨(R u32 Z1430 32),Z5178,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2170,Z5787,Z2170,Z2170⟩,⟨Z2998,Z6600,Z2998,Z2998⟩⟩,⟨⟨Z746,Z4785,Z7523,Z746⟩,⟨(R u96 Z1599 96),Z5286,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2312,(R (R Z5984 u21 21) u85 85),Z2312,Z2312⟩,⟨Z3158,Z6780,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z154,Z3425,Z6970,Z154⟩,⟨Z1141,Z4970,(R (R Z7657 u21 21) u85 85),Z1141⟩,⟨Z1851,Z5511,Z1851,Z1851⟩,⟨(R u113 Z2553 113),Z6300,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z351 u67 67),Z3633,(R (R Z7116 u21 21) u85 85),(R Z351 u67 67)⟩,⟨(R u74 Z1347 74),Z5069,(R Z7799 u119 119),(R u74 Z1347 74)⟩,⟨(R (R Z2024 u111 111) u119 119),Z5652,(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨Z2797,(R (R Z6465 u21 21) u85 85),Z2797,Z2797⟩⟩,⟨⟨Z621,Z3862,(R (R Z7399 u21 21) u85 85),Z621⟩,⟨Z1478,Z5201,Z1478,Z1478⟩,⟨Z2205,Z5815,Z2205,Z2205⟩,⟨Z3041,Z6648,Z3041,Z3041⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4875,Z7551,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1635 32),Z5312,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R Z2345 u111 111),Z6040,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3206,Z6809,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3454,Z6994,(R (R Z191 u66 66) u67 67)⟩,⟨(R Z1199 u119 119),Z4995,(R (R Z7680 u21 21) u85 85),(R Z1199 u119 119)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5542,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2671 116),Z6352,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z401,Z3672,Z7142,Z401⟩,⟨Z1378,Z5106,(R Z7850 u119 119),Z1378⟩,⟨(R u112 Z2065 112),Z5701,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2927 113),(R (R Z6492 u21 21) u85 85),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u69 Z658 69),Z3878,(R (R Z7429 u21 21) u85 85),(R u69 Z658 69)⟩,⟨Z1519,Z5231,Z1519,Z1519⟩,⟨(R Z2238 u111 111),Z5858,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u116 Z3087 116),Z6708,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4907,Z7580,(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1654 96),Z5363,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2377 112),Z6070,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R (R Z3262 u111 111) u119 119),Z6829,(R (R Z3262 u111 111) u119 119),(R (R Z3262 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3505,Z7059,(R Z269 u5 5)⟩,⟨(R u96 Z1241 96),Z5018,(R Z7708 u119 119),(R u96 Z1241 96)⟩,⟨Z1932,Z5565,Z1932,Z1932⟩,⟨Z2749,(R (R Z6404 u21 21) u85 85),Z2749,Z2749⟩⟩,⟨⟨Z518,Z3725,(R Z7316 u119 119),Z518⟩,⟨Z1403,Z5143,Z1403,Z1403⟩,⟨(R (R Z2133 u73 73) u97 97),Z5731,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z6556 u119 119),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z704 74),Z4754,Z7498,(R u74 Z704 74)⟩,⟨(R u96 Z1557 96),Z5264,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2275 112),Z5934,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3135,Z6738,Z3135,Z3135⟩⟩,⟨⟨Z989,Z4929,Z7610,Z989⟩,⟨Z1752,Z5405,Z1752,Z1752⟩,⟨(R u48 Z2410 48),Z6128,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3323,(R Z6859 u119 119),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3380,Z6951,(R u1 Z99 1)⟩,⟨Z1113,Z4949,(R (R Z7643 u21 21) u85 85),Z1113⟩,⟨Z1818,Z5482,Z1818,Z1818⟩,⟨(R u112 Z2483 112),Z6268,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R Z322 u5 5),Z3574,Z7100,(R Z322 u5 5)⟩,⟨Z1309,Z5057,Z7768,Z1309⟩,⟨Z1977,Z5603,Z1977,Z1977⟩,⟨Z2779,(R (R Z6451 u21 21) u85 85),Z2779,Z2779⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z3829,(R Z7358 u119 119),(R (R Z564 u67 67) u73 73)⟩,⟨(R u96 Z1444 96),Z5186,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u74 Z2177 74),Z5795,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3006,(R Z6614 u119 119),Z3006,Z3006⟩⟩,⟨⟨Z761,Z4812,Z7529,Z761⟩,⟨(R u96 Z1603 96),Z5291,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2316,Z5994,Z2316,Z2316⟩,⟨Z3175,Z6793,Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z162,Z3434,(R (R Z6974 u21 21) u85 85),Z162⟩,⟨Z1147,Z4974,(R (R Z7662 u21 21) u85 85),Z1147⟩,⟨Z1857,Z5521,Z1857,Z1857⟩,⟨(R u113 Z2557 113),Z6308,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z357,Z3641,Z7120,Z357⟩,⟨(R u74 Z1353 74),Z5074,(R Z7812 u119 119),(R u74 Z1353 74)⟩,⟨(R (R Z2028 u111 111) u119 119),Z5665,(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨Z2840,(R (R Z6473 u21 21) u85 85),Z2840,Z2840⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z3866,Z7404,(R (R Z639 u5 5) u9 9)⟩,⟨Z1489,Z5211,Z1489,Z1489⟩,⟨Z2211,Z5831,Z2211,Z2211⟩,⟨(R Z3049 u115 115),Z6680,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z883,Z4880,Z7566,Z883⟩,⟨(R u32 Z1642 32),Z5332,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2349 48),Z6046,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3211,Z6816,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z3460,Z7002,(R u69 (R u65 Z227 65) 69)⟩,⟨(R u32 Z1210 32),Z5000,(R (R (R Z7684 u21 21) u85 85) u119 119),(R u32 Z1210 32)⟩,⟨Z1905,Z5546,Z1905,Z1905⟩,⟨(R u116 (R Z2675 u115 115) 116),Z6360,(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨(R u74 Z497 74),Z3682,Z7150,(R u74 Z497 74)⟩,⟨Z1385,Z5114,Z1385,Z1385⟩,⟨(R u112 Z2074 112),Z5710,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u113 Z2934 113),Z6508,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z667 u73 73),Z3884,Z7434,(R Z667 u73 73)⟩,⟨(R u32 Z1523 32),Z5237,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2248 48),Z5863,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3105,Z6715,Z3105,Z3105⟩⟩,⟨⟨Z936,Z4913,Z7595,Z936⟩,⟨(R u96 Z1658 96),Z5373,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2387 112),(R Z6086 u119 119),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6839,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u69 Z276 69),Z3514,Z7069,(R u69 Z276 69)⟩,⟨(R u96 Z1247 96),Z5028,Z7716,(R u96 Z1247 96)⟩,⟨Z1946,Z5571,Z1946,Z1946⟩,⟨(R (R Z2757 u50 50) u53 53),Z6414,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z530,Z3758,Z7324,Z530⟩,⟨Z1407,Z5147,Z1407,Z1407⟩,⟨Z2138,Z5745,Z2138,Z2138⟩,⟨Z2983,Z6568,Z2983,Z2983⟩⟩,⟨⟨Z721,Z4767,(R (R Z7503 u21 21) u85 85),Z721⟩,⟨(R u96 Z1561 96),Z5268,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2285 112),Z5951,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3141,(R Z6744 u119 119),Z3141,Z3141⟩⟩,⟨⟨(R Z1015 u52 52),Z4933,Z7616,(R Z1015 u52 52)⟩,⟨(R (R Z1761 u66 66) u97 97),Z5423,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u48 Z2458 48),Z6142,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3327,Z6882,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3337,(R (R Z6920 u21 21) u85 85),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z1021,Z4938,Z7626,Z1021⟩,⟨(R u51 Z1771 51),Z5454,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u48 Z2465 48),Z6160,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z287,Z3533,Z7085,Z287⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5034,Z7741,(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z1956,Z5578,Z1956,Z1956⟩,⟨Z2764,Z6424,Z2764,Z2764⟩⟩,⟨⟨(R Z535 u9 9),Z3763,(R (R Z7335 u21 21) u85 85),(R Z535 u9 9)⟩,⟨Z1412,Z5157,Z1412,Z1412⟩,⟨(R Z2161 u10 10),Z5752,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z2990,(R Z6586 u119 119),Z2990,Z2990⟩⟩,⟨⟨Z738,Z4778,(R (R Z7509 u21 21) u85 85),Z738⟩,⟨(R u32 Z1576 32),Z5274,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2302,Z5968,Z2302,Z2302⟩,⟨Z3151,(R (R Z6767 u21 21) u85 85),Z3151,Z3151⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3393,(R (R Z6959 u21 21) u85 85),(R u1 Z104 1)⟩,⟨Z1121,Z4957,(R (R Z7649 u21 21) u85 85),Z1121⟩,⟨(R Z1843 u52 52),Z5501,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u113 Z2508 113),Z6284,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u69 Z330 69),Z3615,(R (R Z7108 u21 21) u85 85),(R u69 Z330 69)⟩,⟨(R Z1333 u10 10),Z5062,(R Z7787 u119 119),(R Z1333 u10 10)⟩,⟨Z1993,Z5636,Z1993,Z1993⟩,⟨Z2784,(R (R Z6457 u21 21) u85 85),Z2784,Z2784⟩⟩,⟨⟨Z590,Z3845,(R Z7366 u119 119),Z590⟩,⟨(R u96 Z1452 96),Z5193,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u74 Z2182 74),Z5807,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3026,Z6626,Z3026,Z3026⟩⟩,⟨⟨(R Z774 u111 111),Z4823,Z7539,(R Z774 u111 111)⟩,⟨(R u96 Z1608 96),Z5305,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2338,(R Z6016 u119 119),Z2338,Z2338⟩,⟨Z3181,(R Z6802 u119 119),Z3181,Z3181⟩⟩⟩,⟨⟨⟨Z184,Z3443,(R (R Z6980 u21 21) u85 85),Z184⟩,⟨(R Z1172 u21 21),Z4981,(R (R Z7668 u21 21) u85 85),(R Z1172 u21 21)⟩,⟨Z1866,Z5530,Z1866,Z1866⟩,⟨(R u51 (R u49 Z2589 49) 51),Z6322,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z378,Z3661,Z7130,Z378⟩,⟨Z1369,Z5092,Z7817,Z1369⟩,⟨(R u48 Z2045 48),Z5679,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2866 u52 52),(R (R Z6481 u21 21) u85 85),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z3871,(R Z7419 u119 119),(R (R Z644 u5 5) u9 9)⟩,⟨Z1511,Z5221,Z1511,Z1511⟩,⟨Z2224,Z5837,Z2224,Z2224⟩,⟨Z3068,(R Z6694 u119 119),Z3068,Z3068⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4900,(R (R Z7571 u21 21) u85 85),(R (R Z906 u17 17) u50 50)⟩,⟨(R u96 Z1647 96),Z5346,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2360 48),(R (R Z6054 u21 21) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3234,(R (R Z6821 u21 21) u85 85),Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z247,Z3489,(R Z7032 u119 119),Z247⟩,⟨(R u32 Z1219 32),Z5007,Z7689,(R u32 Z1219 32)⟩,⟨(R Z1918 u97 97),Z5557,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u116 Z2680 116),Z6384,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3703,Z7170,(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1395,Z5133,Z1395,Z1395⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5720,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2946,Z6532,Z2946,Z2946⟩⟩,⟨⟨(R Z692 u10 10),Z4736,(R Z7483 u119 119),(R Z692 u10 10)⟩,⟨(R u32 Z1534 32),Z5257,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2259 48),Z5869,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z3126 u53 53) u57 57),Z6721,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R Z957 u17 17),Z4922,(R Z7601 u119 119),(R Z957 u17 17)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5379,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2403 48),Z6108,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6846,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3352,(R (R Z6934 u21 21) u85 85),(R u1 Z41 1)⟩,⟨(R u116 Z1025 116),Z4942,(R (R Z7635 u21 21) u85 85),(R u116 Z1025 116)⟩,⟨(R Z1787 u33 33),Z5466,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u48 Z2471 48),Z6244,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R Z299 u66 66),Z3557,Z7093,(R Z299 u66 66)⟩,⟨Z1287,Z5044,Z7747,Z1287⟩,⟨Z1967,Z5582,Z1967,Z1967⟩,⟨Z2771,Z6440,Z2771,Z2771⟩⟩,⟨⟨Z545,Z3813,(R (R Z7340 u21 21) u85 85),Z545⟩,⟨(R u32 Z1420 32),Z5164,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2167,Z5771,Z2167,Z2167⟩,⟨Z2995,Z6594,Z2995,Z2995⟩⟩,⟨⟨Z742,Z4782,Z7515,Z742⟩,⟨(R u32 Z1580 32),Z5281,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2308,Z5980,Z2308,Z2308⟩,⟨Z3155,Z6776,Z3155,Z3155⟩⟩⟩,⟨⟨⟨Z151,Z3399,Z6966,Z151⟩,⟨Z1138,Z4967,(R (R Z7653 u21 21) u85 85),Z1138⟩,⟨(R u116 Z1847 116),Z5506,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 (R u113 Z2550 113) 116),Z6294,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨(R u69 Z341 69),Z3619,(R (R Z7113 u21 21) u85 85),(R u69 Z341 69)⟩,⟨(R u74 Z1341 74),Z5066,(R Z7792 u119 119),(R u74 Z1341 74)⟩,⟨Z2004,Z5648,Z2004,Z2004⟩,⟨(R u51 Z2794 51),(R (R Z6461 u21 21) u85 85),(R u51 Z2794 51),(R u51 Z2794 51)⟩⟩,⟨⟨(R u74 Z606 74),Z3859,(R Z7392 u119 119),(R u74 Z606 74)⟩,⟨Z1466,Z5197,Z1466,Z1466⟩,⟨Z2202,Z5812,Z2202,Z2202⟩,⟨Z3032,(R Z6640 u119 119),Z3032,Z3032⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4854,Z7547,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1629 32),Z5309,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R Z2342 u111 111),Z6024,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3190,(R (R Z6806 u21 21) u85 85),Z3190,Z3190⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3449,Z6990,(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z1196 u85 85) u119 119),Z4992,(R (R Z7672 u21 21) u85 85),(R (R Z1196 u85 85) u119 119)⟩,⟨(R (R Z1893 u5 5) u33 33),Z5538,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u116 Z2668 116),Z6340,(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨Z391,Z3668,Z7137,Z391⟩,⟨Z1375,Z5100,(R Z7843 u119 119),Z1375⟩,⟨(R u112 Z2058 112),Z5692,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z2890 u119 119),(R (R Z6488 u21 21) u85 85),(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨(R u69 Z652 69),Z3875,(R (R Z7425 u21 21) u85 85),(R u69 Z652 69)⟩,⟨(R Z1516 u85 85),Z5226,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2235,Z5849,Z2235,Z2235⟩,⟨(R Z3078 u52 52),Z6704,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z922,Z4904,(R (R Z7576 u21 21) u85 85),Z922⟩,⟨(R u96 Z1651 96),Z5358,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2364 48),Z6062,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R (R Z3258 u111 111) u119 119),(R (R Z6826 u21 21) u85 85),(R (R Z3258 u111 111) u119 119),(R (R Z3258 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨Z263,Z3496,(R (R Z7056 u21 21) u85 85),Z263⟩,⟨(R u96 Z1235 96),Z5015,Z7696,(R u96 Z1235 96)⟩,⟨Z1929,Z5562,Z1929,Z1929⟩,⟨(R (R Z2731 u85 85) u119 119),Z6400,(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3710,Z7310,(R u74 (R Z511 u66 66) 74)⟩,⟨Z1400,Z5140,Z1400,Z1400⟩,⟨Z2112,Z5727,Z2112,Z2112⟩,⟨Z2965,Z6542,Z2965,Z2965⟩⟩,⟨⟨(R Z697 u10 10),Z4745,Z7492,(R Z697 u10 10)⟩,⟨(R u96 Z1548 96),Z5261,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2269 112),Z5879,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z3131 u53 53) u57 57),Z6735,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z4926,Z7605,(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5394,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2407 48),(R (R Z6121 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3320,Z6853,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3372,(R (R Z6947 u21 21) u85 85),(R u1 Z90 1)⟩,⟨(R u116 Z1035 116),Z4946,(R (R Z7640 u21 21) u85 85),(R u116 Z1035 116)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5476,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2480 112),Z6252,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z309,Z3564,Z7097,Z309⟩,⟨(R (R Z1305 u73 73) u81 81),Z5054,(R Z7763 u119 119),(R (R Z1305 u73 73) u81 81)⟩,⟨Z1972,Z5586,Z1972,Z1972⟩,⟨Z2776,Z6448,Z2776,Z2776⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z3826,Z7346,(R (R Z560 u67 67) u73 73)⟩,⟨(R u32 Z1431 32),Z5183,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2171 74),Z5788,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2999,Z6602,Z2999,Z2999⟩⟩,⟨⟨Z747,Z4794,Z7524,Z747⟩,⟨(R u96 Z1600 96),Z5287,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2313,Z5986,Z2313,Z2313⟩,⟨Z3163,(R (R Z6781 u21 21) u85 85),Z3163,Z3163⟩⟩⟩,⟨⟨⟨Z158,Z3427,(R (R Z6971 u21 21) u85 85),Z158⟩,⟨(R Z1142 u85 85),Z4971,(R (R Z7658 u21 21) u85 85),(R Z1142 u85 85)⟩,⟨(R u116 Z1852 116),Z5514,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2554 113),(R (R Z6301 u21 21) u85 85),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z353,Z3635,(R (R Z7117 u21 21) u85 85),Z353⟩,⟨(R u74 Z1349 74),Z5070,Z7801,(R u74 Z1349 74)⟩,⟨(R Z2025 u111 111),Z5653,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u51 Z2804 51),(R (R Z6466 u21 21) u85 85),(R u51 Z2804 51),(R u51 Z2804 51)⟩⟩,⟨⟨Z622,Z3863,Z7401,Z622⟩,⟨Z1482,Z5203,Z1482,Z1482⟩,⟨Z2208,Z5816,Z2208,Z2208⟩,⟨Z3044,Z6650,Z3044,Z3044⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4877,Z7560,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1636 32),Z5317,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2346,Z6042,Z2346,Z2346⟩,⟨Z3207,Z6813,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3455,(R Z6997 u119 119),(R Z192 u67 67)⟩,⟨(R (R Z1200 u85 85) u119 119),Z4996,(R (R Z7681 u21 21) u85 85),(R (R Z1200 u85 85) u119 119)⟩,⟨Z1899,Z5543,Z1899,Z1899⟩,⟨(R u116 Z2672 116),(R (R Z6353 u21 21) u85 85),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z403,Z3675,Z7145,Z403⟩,⟨Z1379,Z5107,(R Z7851 u119 119),Z1379⟩,⟨(R u112 Z2067 112),Z5704,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2928 113),Z6496,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u69 Z659 69),Z3879,(R (R (R Z7430 u21 21) u85 85) u119 119),(R u69 Z659 69)⟩,⟨(R u32 Z1520 32),Z5232,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2240 u111 111),Z5859,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u116 Z3092 116),Z6710,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4910,Z7581,(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1655 96),Z5364,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2378 112),Z6074,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3264,(R Z6835 u119 119),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3509,Z7061,(R Z270 u5 5)⟩,⟨(R u96 Z1242 96),Z5019,Z7710,(R u96 Z1242 96)⟩,⟨Z1934,Z5568,Z1934,Z1934⟩,⟨Z2750,Z6408,Z2750,Z2750⟩⟩,⟨⟨Z519,Z3733,Z7318,Z519⟩,⟨Z1404,Z5144,Z1404,Z1404⟩,⟨(R (R Z2134 u73 73) u97 97),Z5733,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2978,Z6560,Z2978,Z2978⟩⟩,⟨⟨(R u74 Z714 74),Z4757,Z7500,(R u74 Z714 74)⟩,⟨(R u96 Z1558 96),Z5265,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2279 112),(R Z5938 u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3138,Z6739,Z3138,Z3138⟩⟩,⟨⟨Z992,Z4930,Z7611,Z992⟩,⟨Z1755,Z5414,Z1755,Z1755⟩,⟨(R u48 Z2411 48),Z6132,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3324,(R Z6874 u119 119),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3382,(R Z6955 u119 119),(R u1 Z100 1)⟩,⟨Z1114,Z4950,(R (R Z7644 u21 21) u85 85),Z1114⟩,⟨Z1822,Z5484,Z1822,Z1822⟩,⟨(R u112 Z2484 112),Z6274,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z325,Z3578,Z7102,Z325⟩,⟨Z1312,Z5058,(R Z7772 u119 119),Z1312⟩,⟨Z1981,Z5610,Z1981,Z1981⟩,⟨Z2780,(R (R Z6452 u21 21) u85 85),Z2780,Z2780⟩⟩,⟨⟨Z565,Z3830,Z7360,Z565⟩,⟨(R u96 Z1445 96),Z5187,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u74 Z2178 74),Z5797,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R u51 Z3008 51),(R Z6616 u119 119),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨Z762,Z4817,Z7530,Z762⟩,⟨(R u96 Z1604 96),Z5293,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2319,Z6002,Z2319,Z2319⟩,⟨Z3176,(R (R Z6794 u21 21) u85 85),Z3176,Z3176⟩⟩⟩,⟨⟨⟨Z163,Z3436,(R (R Z6975 u21 21) u85 85),Z163⟩,⟨Z1148,Z4976,(R (R (R Z7663 u21 21) u85 85) u119 119),Z1148⟩,⟨(R u116 Z1858 116),Z5524,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u113 Z2558 113),Z6310,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z359,Z3651,Z7121,Z359⟩,⟨Z1355,Z5077,(R Z7813 u119 119),Z1355⟩,⟨(R u48 Z2035 48),Z5666,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2843,(R (R Z6476 u21 21) u85 85),Z2843,Z2843⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z3867,Z7409,(R (R Z640 u5 5) u9 9)⟩,⟨Z1498,Z5212,Z1498,Z1498⟩,⟨Z2214,Z5832,Z2214,Z2214⟩,⟨(R Z3050 u115 115),Z6684,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z894,Z4882,(R (R Z7567 u21 21) u85 85),Z894⟩,⟨(R u96 Z1643 96),Z5337,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2350 48),Z6048,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3222,Z6817,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z3462,Z7008,(R u69 (R u65 Z231 65) 69)⟩,⟨(R u32 Z1212 32),Z5001,(R (R Z7685 u21 21) u85 85),(R u32 Z1212 32)⟩,⟨(R u69 Z1906 69),Z5548,(R u69 Z1906 69),(R u69 Z1906 69)⟩,⟨(R u116 (R Z2676 u115 115) 116),Z6362,(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨(R u74 Z498 74),Z3684,Z7156,(R u74 Z498 74)⟩,⟨Z1388,Z5122,Z1388,Z1388⟩,⟨(R u112 Z2076 112),Z5711,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u113 Z2936 113),Z6516,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z671,Z3885,(R Z7440 u119 119),Z671⟩,⟨(R u32 Z1530 32),Z5242,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2249 48),Z5864,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3108,Z6717,Z3108,Z3108⟩⟩,⟨⟨Z941,Z4915,Z7596,Z941⟩,⟨Z1712,Z5374,Z1712,Z1712⟩,⟨(R u112 Z2388 112),(R Z6088 u119 119),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6840,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u69 Z277 69),Z3515,(R (R Z7070 u21 21) u85 85),(R u69 Z277 69)⟩,⟨Z1254,Z5029,Z7717,Z1254⟩,⟨Z1948,Z5574,Z1948,Z1948⟩,⟨(R Z2758 u53 53),Z6415,(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨Z531,Z3759,Z7325,Z531⟩,⟨Z1408,Z5151,Z1408,Z1408⟩,⟨Z2141,Z5746,Z2141,Z2141⟩,⟨Z2984,Z6570,Z2984,Z2984⟩⟩,⟨⟨Z724,Z4768,(R (R Z7504 u21 21) u85 85),Z724⟩,⟨Z1572,Z5269,Z1572,Z1572⟩,⟨(R u112 Z2286 112),Z5954,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3143,Z6745,Z3143,Z3143⟩⟩,⟨⟨Z1016,Z4934,Z7617,Z1016⟩,⟨(R (R Z1762 u66 66) u97 97),Z5427,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u48 Z2459 48),Z6144,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3328,Z6883,Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3339,Z6922,(R u1 Z36 1)⟩,⟨(R u116 Z1022 116),Z4939,Z7631,(R u116 Z1022 116)⟩,⟨(R u51 Z1773 51),Z5455,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u48 Z2466 48),Z6164,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z288,Z3536,Z7087,Z288⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5035,(R Z7744 u119 119),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z1957,Z5579,Z1957,Z1957⟩,⟨Z2768,Z6432,Z2768,Z2768⟩⟩,⟨⟨(R Z536 u9 9),Z3764,(R (R Z7336 u21 21) u85 85),(R Z536 u9 9)⟩,⟨Z1413,Z5160,Z1413,Z1413⟩,⟨(R Z2162 u10 10),Z5760,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2991,(R Z6588 u119 119),Z2991,Z2991⟩⟩,⟨⟨Z739,Z4779,(R (R Z7510 u21 21) u85 85),Z739⟩,⟨(R u32 Z1577 32),Z5275,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2303,Z5972,Z2303,Z2303⟩,⟨Z3152,Z6768,Z3152,Z3152⟩⟩⟩,⟨⟨⟨Z141,Z3394,Z6960,Z141⟩,⟨Z1133,Z4958,(R (R Z7650 u21 21) u85 85),Z1133⟩,⟨(R Z1844 u52 52),Z5502,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u113 Z2515 113),Z6288,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z335,Z3616,(R (R Z7109 u21 21) u85 85),Z335⟩,⟨(R u74 Z1336 74),Z5063,Z7788,(R u74 Z1336 74)⟩,⟨Z1996,Z5644,Z1996,Z1996⟩,⟨Z2785,(R (R Z6458 u21 21) u85 85),Z2785,Z2785⟩⟩,⟨⟨(R Z591 u10 10),Z3847,Z7368,(R Z591 u10 10)⟩,⟨(R u96 Z1456 96),Z5194,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2183,Z5809,Z2183,Z2183⟩,⟨Z3028,Z6628,Z3028,Z3028⟩⟩,⟨⟨(R Z775 u111 111),Z4825,(R Z7542 u119 119),(R Z775 u111 111)⟩,⟨Z1624,Z5306,Z1624,Z1624⟩,⟨Z2339,Z6018,Z2339,Z2339⟩,⟨Z3182,Z6803,Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z185,Z3445,(R (R Z6981 u21 21) u85 85),Z185⟩,⟨Z1180,Z4983,(R (R (R Z7669 u21 21) u85 85) u119 119),Z1180⟩,⟨Z1871,Z5531,Z1871,Z1871⟩,⟨(R u51 (R u49 Z2590 49) 51),Z6324,(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z379,Z3663,(R Z7133 u119 119),Z379⟩,⟨Z1371,Z5093,(R Z7827 u119 119),Z1371⟩,⟨(R u48 Z2047 48),Z5681,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u116 Z2878 116),(R (R Z6484 u21 21) u85 85),(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩,⟨⟨(R u69 Z646 69),Z3872,Z7421,(R u69 Z646 69)⟩,⟨(R Z1513 u85 85),Z5223,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2229,Z5845,Z2229,Z2229⟩,⟨(R Z3073 u52 52),(R Z6696 u119 119),(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4901,(R (R Z7573 u21 21) u85 85),(R (R Z907 u17 17) u50 50)⟩,⟨(R u96 Z1648 96),Z5353,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2361 48),(R (R Z6056 u21 21) u85 85),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3235,(R (R Z6822 u21 21) u85 85),Z3235,Z3235⟩⟩⟩,⟨⟨⟨Z258,Z3491,Z7034,Z258⟩,⟨(R u32 Z1221 32),Z5012,Z7690,(R u32 Z1221 32)⟩,⟨Z1924,Z5558,Z1924,Z1924⟩,⟨(R u113 Z2712 113),(R Z6388 u119 119),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z3704,(R (R Z7295 u21 21) u85 85),(R u74 (R Z508 u73 73) 74)⟩,⟨Z1396,Z5137,Z1396,Z1396⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5721,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2958,Z6536,Z2958,Z2958⟩⟩,⟨⟨(R Z693 u10 10),Z4738,(R Z7484 u119 119),(R Z693 u10 10)⟩,⟨(R u32 Z1535 32),Z5258,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2260 48),Z5870,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R (R Z3127 u53 53) u57 57),Z6722,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z967,Z4923,Z7602,Z967⟩,⟨(R Z1734 u33 33),Z5380,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u48 Z2404 48),Z6112,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3317,Z6847,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3353,Z6935,(R u1 Z42 1)⟩,⟨(R u116 Z1028 116),Z4943,(R (R Z7636 u21 21) u85 85),(R u116 Z1028 116)⟩,⟨Z1796,Z5467,Z1796,Z1796⟩,⟨(R u112 Z2477 112),(R (R Z6245 u21 21) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z300,Z3559,Z7094,Z300⟩,⟨Z1293,Z5046,(R Z7750 u119 119),Z1293⟩,⟨Z1968,Z5583,Z1968,Z1968⟩,⟨Z2773,Z6442,Z2773,Z2773⟩⟩,⟨⟨Z548,Z3816,(R (R Z7341 u21 21) u85 85),Z548⟩,⟨(R u32 Z1425 32),Z5166,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2168,Z5776,Z2168,Z2168⟩,⟨Z2996,Z6596,Z2996,Z2996⟩⟩,⟨⟨Z743,Z4783,(R Z7518 u119 119),Z743⟩,⟨(R u32 Z1581 32),Z5283,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2310,(R (R Z5981 u21 21) u85 85),Z2310,Z2310⟩,⟨Z3156,Z6777,Z3156,Z3156⟩⟩⟩,⟨⟨⟨Z152,Z3422,(R Z6967 u119 119),Z152⟩,⟨Z1139,Z4968,(R (R Z7655 u21 21) u85 85),Z1139⟩,⟨Z1848,Z5507,Z1848,Z1848⟩,⟨(R u116 (R u113 Z2551 113) 116),Z6296,(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨(R u69 Z342 69),Z3620,(R (R (R Z7114 u21 21) u85 85) u119 119),(R u69 Z342 69)⟩,⟨Z1342,Z5067,Z7794,Z1342⟩,⟨Z2010,Z5649,Z2010,Z2010⟩,⟨Z2795,(R (R Z6462 u21 21) u85 85),Z2795,Z2795⟩⟩,⟨⟨Z616,Z3860,(R Z7393 u119 119),Z616⟩,⟨Z1472,Z5198,Z1472,Z1472⟩,⟨Z2203,Z5813,Z2203,Z2203⟩,⟨Z3035,Z6644,Z3035,Z3035⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4863,(R Z7548 u119 119),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1632 32),Z5310,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R Z2343 u111 111),Z6026,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3191,Z6807,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3451,Z6992,(R (R Z189 u66 66) u67 67)⟩,⟨(R (R Z1197 u85 85) u119 119),Z4993,(R (R (R Z7678 u21 21) u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5539,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2669 116),Z6344,(R u116 Z2669 116),(R u116 Z2669 116)⟩⟩,⟨⟨Z392,Z3670,Z7140,Z392⟩,⟨Z1376,Z5101,(R Z7844 u119 119),Z1376⟩,⟨(R u112 Z2061 112),Z5697,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2921 113),(R (R Z6489 u21 21) u85 85),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u69 Z653 69),Z3876,(R (R Z7426 u21 21) u85 85),(R u69 Z653 69)⟩,⟨(R Z1517 u85 85),Z5227,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨(R Z2236 u111 111),Z5852,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u116 Z3080 116),Z6705,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z924,Z4905,(R (R Z7577 u21 21) u85 85),Z924⟩,⟨(R u96 Z1652 96),Z5360,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2375 112),Z6064,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R Z3259 u119 119),(R (R Z6827 u21 21) u85 85),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩⟩,⟨⟨⟨Z267,Z3500,Z7057,Z267⟩,⟨(R u96 Z1236 96),Z5016,Z7705,(R u96 Z1236 96)⟩,⟨Z1930,Z5563,Z1930,Z1930⟩,⟨Z2734,(R (R Z6401 u21 21) u85 85),Z2734,Z2734⟩⟩,⟨⟨Z512,Z3715,Z7312,Z512⟩,⟨Z1401,Z5141,Z1401,Z1401⟩,⟨Z2121,Z5728,Z2121,Z2121⟩,⟨(R (R Z2968 u50 50) u57 57),Z6544,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z702 74),Z4751,Z7493,(R u74 Z702 74)⟩,⟨(R u96 Z1549 96),Z5262,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2273 112),Z5895,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3132,(R (R Z6736 u21 21) u85 85),Z3132,Z3132⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z4927,(R Z7608 u119 119),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1749,Z5397,Z1749,Z1749⟩,⟨(R u48 Z2408 48),(R (R Z6122 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3321,Z6854,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3375,Z6948,(R u1 Z91 1)⟩,⟨Z1036,Z4947,(R (R Z7641 u21 21) u85 85),Z1036⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5477,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2481 112),Z6256,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z310,Z3566,Z7098,Z310⟩,⟨(R (R Z1306 u73 73) u81 81),Z5055,(R Z7764 u119 119),(R (R Z1306 u73 73) u81 81)⟩,⟨Z1974,Z5588,Z1974,Z1974⟩,⟨Z2777,(R (R Z6449 u21 21) u85 85),Z2777,Z2777⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z3827,(R Z7349 u119 119),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1432 32),Z5184,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u74 Z2172 74),Z5792,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R u51 Z3004 51),Z6604,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z748,Z4799,(R Z7527 u119 119),Z748⟩,⟨(R u96 Z1601 96),Z5288,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2314,Z5990,Z2314,Z2314⟩,⟨Z3165,Z6783,Z3165,Z3165⟩⟩⟩,⟨⟨⟨Z159,Z3432,(R (R Z6972 u21 21) u85 85),Z159⟩,⟨(R Z1143 u85 85),Z4972,(R (R Z7659 u21 21) u85 85),(R Z1143 u85 85)⟩,⟨(R u116 Z1854 116),Z5518,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2555 113),(R (R Z6302 u21 21) u85 85),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z354,Z3637,Z7118,Z354⟩,⟨(R u74 Z1350 74),Z5071,Z7802,(R u74 Z1350 74)⟩,⟨(R Z2026 u119 119),Z5658,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u51 Z2805 51),(R (R Z6467 u21 21) u85 85),(R u51 Z2805 51),(R u51 Z2805 51)⟩⟩,⟨⟨Z628,Z3864,Z7402,Z628⟩,⟨Z1485,Z5205,Z1485,Z1485⟩,⟨Z2209,Z5819,Z2209,Z2209⟩,⟨(R Z3046 u115 115),Z6652,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4878,(R Z7561 u119 119),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1638 32),Z5319,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R Z2347 u111 111),Z6043,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3208,(R Z6814 u119 119),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z3456,Z6999,(R u69 (R u65 Z221 65) 69)⟩,⟨(R u32 Z1203 32),Z4997,(R (R (R Z7682 u21 21) u85 85) u119 119),(R u32 Z1203 32)⟩,⟨Z1900,Z5544,Z1900,Z1900⟩,⟨(R u116 Z2673 116),(R (R Z6354 u21 21) u85 85),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z404,Z3677,(R Z7148 u119 119),Z404⟩,⟨Z1380,Z5110,Z1380,Z1380⟩,⟨(R u112 Z2071 112),Z5706,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2930 113),Z6498,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z660,Z3880,(R (R Z7431 u21 21) u85 85),Z660⟩,⟨(R u32 Z1521 32),Z5233,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2242,Z5861,Z2242,Z2242⟩,⟨(R u116 Z3093 116),Z6712,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4911,Z7589,(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1656 96),Z5365,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2385 112),Z6076,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6837,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3510,Z7065,(R Z272 u5 5)⟩,⟨(R u96 Z1244 96),Z5020,Z7711,(R u96 Z1244 96)⟩,⟨Z1937,Z5569,Z1937,Z1937⟩,⟨Z2754,Z6412,Z2754,Z2754⟩⟩,⟨⟨Z522,Z3735,(R (R Z7320 u21 21) u85 85),Z522⟩,⟨Z1405,Z5145,Z1405,Z1405⟩,⟨(R (R Z2135 u73 73) u97 97),Z5743,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2979,Z6564,Z2979,Z2979⟩⟩,⟨⟨(R u74 Z715 74),Z4760,(R (R Z7501 u21 21) u85 85),(R u74 Z715 74)⟩,⟨(R u96 Z1559 96),Z5266,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2280 112),Z5942,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3139,Z6740,Z3139,Z3139⟩⟩,⟨⟨Z1010,Z4931,Z7613,Z1010⟩,⟨(R Z1759 u97 97),Z5417,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2456 48),Z6134,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3325,Z6875,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3384,Z6956,(R u1 Z101 1)⟩,⟨Z1115,Z4951,(R (R Z7645 u21 21) u85 85),Z1115⟩,⟨Z1831,Z5487,Z1831,Z1831⟩,⟨(R u112 Z2485 112),Z6276,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z326 u5 5),Z3589,Z7104,(R Z326 u5 5)⟩,⟨Z1316,Z5059,Z7774,Z1316⟩,⟨Z1989,Z5611,Z1989,Z1989⟩,⟨Z2781,(R (R Z6453 u21 21) u85 85),Z2781,Z2781⟩⟩,⟨⟨Z574,Z3831,Z7361,Z574⟩,⟨(R u96 Z1446 96),Z5189,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2179,Z5801,Z2179,Z2179⟩,⟨Z3009,Z6620,Z3009,Z3009⟩⟩,⟨⟨Z771,Z4818,Z7534,Z771⟩,⟨(R u96 Z1605 96),Z5298,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2326,Z6004,Z2326,Z2326⟩,⟨Z3177,Z6796,Z3177,Z3177⟩⟩⟩,⟨⟨⟨Z164,Z3437,(R (R Z6977 u21 21) u85 85),Z164⟩,⟨Z1165,Z4977,(R (R Z7664 u21 21) u85 85),Z1165⟩,⟨Z1859,Z5526,Z1859,Z1859⟩,⟨(R u51 (R u49 Z2586 49) 51),Z6312,(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩⟩,⟨⟨Z360,Z3653,(R Z7124 u119 119),Z360⟩,⟨Z1360,Z5078,(R Z7814 u119 119),Z1360⟩,⟨(R u48 Z2038 48),Z5667,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2862 u52 52),(R (R (R Z6477 u21 21) u85 85) u119 119),(R Z2862 u52 52),(R Z2862 u52 52)⟩⟩,⟨⟨(R Z641 u9 9),Z3868,Z7410,(R Z641 u9 9)⟩,⟨Z1499,Z5213,Z1499,Z1499⟩,⟨Z2217,Z5833,Z2217,Z2217⟩,⟨(R Z3051 u115 115),Z6686,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z895,Z4895,(R (R Z7568 u21 21) u85 85),Z895⟩,⟨(R u96 Z1644 96),Z5340,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2351 48),Z6050,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3225,(R (R Z6818 u21 21) u85 85),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z3465,(R Z7027 u119 119),(R u69 (R u65 Z233 65) 69)⟩,⟨(R u32 Z1215 32),Z5002,(R (R Z7686 u21 21) u85 85),(R u32 Z1215 32)⟩,⟨(R u69 Z1907 69),Z5551,(R u69 Z1907 69),(R u69 Z1907 69)⟩,⟨(R u116 (R Z2677 u115 115) 116),Z6364,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨(R u74 Z501 74),Z3697,Z7157,(R u74 Z501 74)⟩,⟨Z1389,Z5127,Z1389,Z1389⟩,⟨Z2083,Z5712,Z2083,Z2083⟩,⟨(R u113 Z2937 113),(R Z6520 u119 119),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z679,Z3886,Z7444,Z679⟩,⟨(R u32 Z1531 32),Z5247,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2253 48),Z5865,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3109,Z6718,Z3109,Z3109⟩⟩,⟨⟨(R u51 Z945 51),Z4916,Z7597,(R u51 Z945 51)⟩,⟨Z1723,Z5375,Z1723,Z1723⟩,⟨(R u112 Z2389 112),Z6092,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6841,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u69 Z281 69),Z3528,Z7075,(R u69 Z281 69)⟩,⟨Z1255,Z5030,(R Z7727 u119 119),Z1255⟩,⟨Z1950,Z5575,Z1950,Z1950⟩,⟨(R (R Z2759 u50 50) u53 53),Z6418,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z532,Z3760,(R (R Z7332 u21 21) u85 85),Z532⟩,⟨Z1409,Z5152,Z1409,Z1409⟩,⟨Z2144,Z5748,Z2144,Z2144⟩,⟨Z2985,Z6572,Z2985,Z2985⟩⟩,⟨⟨Z735,Z4769,(R (R Z7505 u21 21) u85 85),Z735⟩,⟨(R u32 Z1573 32),Z5270,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2287 112),Z5956,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3145,Z6746,Z3145,Z3145⟩⟩,⟨⟨Z1017,Z4935,(R Z7623 u119 119),Z1017⟩,⟨(R (R Z1763 u66 66) u97 97),Z5429,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u48 Z2461 48),Z6152,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3331,Z6887,Z3331,Z3331⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z38 1),Z3341,Z6932,(R u1 Z38 1)⟩,⟨Z1023,Z4940,(R (R Z7633 u21 21) u85 85),Z1023⟩,⟨(R u51 Z1782 51),Z5459,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u48 Z2467 48),Z6168,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z289,Z3553,Z7088,Z289⟩,⟨Z1281,Z5036,Z7745,Z1281⟩,⟨Z1960,Z5580,Z1960,Z1960⟩,⟨Z2769,(R Z6434 u119 119),Z2769,Z2769⟩⟩,⟨⟨(R Z538 u9 9),Z3787,(R (R Z7338 u21 21) u85 85),(R Z538 u9 9)⟩,⟨(R u32 Z1414 32),Z5161,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2164,Z5762,Z2164,Z2164⟩,⟨Z2993,Z6590,Z2993,Z2993⟩⟩,⟨⟨Z740,Z4780,(R (R Z7511 u21 21) u85 85),Z740⟩,⟨(R u32 Z1578 32),Z5277,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2305,Z5974,Z2305,Z2305⟩,⟨Z3153,Z6769,Z3153,Z3153⟩⟩⟩,⟨⟨⟨Z146,Z3395,Z6961,Z146⟩,⟨Z1134,Z4960,(R (R Z7651 u21 21) u85 85),Z1134⟩,⟨Z1845,Z5503,Z1845,Z1845⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z6290,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩⟩,⟨⟨Z336,Z3617,(R (R Z7110 u21 21) u85 85),Z336⟩,⟨(R u74 Z1339 74),Z5064,Z7790,(R u74 Z1339 74)⟩,⟨Z1997,Z5645,Z1997,Z1997⟩,⟨Z2786,(R (R Z6459 u21 21) u85 85),Z2786,Z2786⟩⟩,⟨⟨(R u74 Z593 74),Z3848,(R Z7373 u119 119),(R u74 Z593 74)⟩,⟨(R u96 Z1457 96),Z5195,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2189,Z5810,Z2189,Z2189⟩,⟨Z3029,Z6636,Z3029,Z3029⟩⟩,⟨⟨Z777,Z4843,Z7544,Z777⟩,⟨(R u32 Z1627 32),Z5307,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2340,Z6020,Z2340,Z2340⟩,⟨Z3184,Z6804,Z3184,Z3184⟩⟩⟩,⟨⟨⟨Z186,Z3446,Z6982,Z186⟩,⟨Z1191,Z4985,(R (R Z7670 u21 21) u85 85),Z1191⟩,⟨Z1873,Z5534,Z1873,Z1873⟩,⟨(R u51 (R u49 Z2591 49) 51),Z6332,(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z380,Z3665,Z7135,Z380⟩,⟨Z1372,Z5094,(R Z7828 u119 119),Z1372⟩,⟨(R u48 Z2048 48),Z5683,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u116 Z2879 116),(R (R Z6485 u21 21) u85 85),(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨Z647,Z3873,(R (R Z7423 u21 21) u85 85),Z647⟩,⟨(R Z1514 u85 85),Z5224,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2230,Z5846,Z2230,Z2230⟩,⟨Z3075,(R Z6698 u119 119),Z3075,Z3075⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4902,(R (R (R Z7574 u21 21) u85 85) u119 119),(R (R Z908 u17 17) u50 50)⟩,⟨(R u96 Z1649 96),Z5355,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2362 48),Z6058,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3236,(R (R Z6824 u21 21) u85 85),Z3236,Z3236⟩⟩⟩,⟨⟨⟨Z261,Z3493,Z7054,Z261⟩,⟨(R u96 Z1229 96),Z5013,(R Z7693 u119 119),(R u96 Z1229 96)⟩,⟨Z1925,Z5559,Z1925,Z1925⟩,⟨(R u113 Z2713 113),Z6390,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3706,(R (R Z7308 u21 21) u85 85),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1397,Z5138,Z1397,Z1397⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5723,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2959,Z6538,Z2959,Z2959⟩⟩,⟨⟨(R Z694 u10 10),Z4742,(R (R Z7489 u21 21) u85 85),(R Z694 u10 10)⟩,⟨(R u96 Z1546 96),Z5259,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2261 48),Z5871,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3128 u57 57),Z6732,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4924,Z7603,(R (R Z983 u67 67) u81 81)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5389,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2405 48),Z6118,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3318,Z6851,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3355,Z6936,(R u1 Z45 1)⟩,⟨(R u116 Z1031 116),Z4944,(R (R Z7638 u21 21) u85 85),(R u116 Z1031 116)⟩,⟨(R (R Z1812 u97 97) u115 115),Z5470,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2478 112),(R (R Z6246 u21 21) u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z305,Z3560,(R (R Z7095 u21 21) u85 85),Z305⟩,⟨(R (R Z1301 u73 73) u81 81),Z5051,Z7752,(R (R Z1301 u73 73) u81 81)⟩,⟨Z1969,Z5584,Z1969,Z1969⟩,⟨Z2774,Z6444,Z2774,Z2774⟩⟩,⟨⟨Z557,Z3817,(R (R Z7342 u21 21) u85 85),Z557⟩,⟨(R u32 Z1426 32),Z5173,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2169 74),Z5785,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2997,Z6598,Z2997,Z2997⟩⟩,⟨⟨Z744,Z4784,Z7520,Z744⟩,⟨(R u32 Z1582 32),Z5284,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2311,(R (R Z5982 u21 21) u85 85),Z2311,Z2311⟩,⟨Z3157,Z6778,Z3157,Z3157⟩⟩⟩,⟨⟨⟨Z153,Z3424,Z6968,Z153⟩,⟨Z1140,Z4969,(R (R (R Z7656 u21 21) u85 85) u119 119),Z1140⟩,⟨(R u116 Z1850 116),Z5508,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 (R u113 Z2552 113) 116),Z6298,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨Z346,Z3632,(R (R Z7115 u21 21) u85 85),Z346⟩,⟨(R u74 Z1343 74),Z5068,Z7795,(R u74 Z1343 74)⟩,⟨Z2016,Z5651,Z2016,Z2016⟩,⟨Z2796,(R (R Z6464 u21 21) u85 85),Z2796,Z2796⟩⟩,⟨⟨Z618,Z3861,Z7395,Z618⟩,⟨Z1476,Z5199,Z1476,Z1476⟩,⟨Z2204,Z5814,Z2204,Z2204⟩,⟨Z3037,Z6646,Z3037,Z3037⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4868,Z7550,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1633 32),Z5311,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R Z2344 u111 111),Z6032,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3201,Z6808,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3452,Z6993,(R (R Z190 u66 66) u67 67)⟩,⟨(R (R Z1198 u85 85) u119 119),Z4994,(R (R Z7679 u21 21) u85 85),(R (R Z1198 u85 85) u119 119)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5541,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2670 116),Z6348,(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨Z398,Z3671,(R Z7141 u119 119),Z398⟩,⟨Z1377,Z5104,(R Z7849 u119 119),Z1377⟩,⟨(R u112 Z2064 112),Z5700,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2924 113),(R (R Z6490 u21 21) u85 85),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z654,Z3877,(R (R Z7427 u21 21) u85 85),Z654⟩,⟨(R Z1518 u85 85),Z5230,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨(R Z2237 u111 111),Z5855,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u116 Z3086 116),Z6707,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z927,Z4906,Z7578,Z927⟩,⟨(R u96 Z1653 96),Z5362,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2376 112),Z6066,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R (R Z3261 u111 111) u119 119),(R (R Z6828 u21 21) u85 85),(R (R Z3261 u111 111) u119 119),(R (R Z3261 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3503,Z7058,(R Z268 u5 5)⟩,⟨(R u96 Z1238 96),Z5017,Z7707,(R u96 Z1238 96)⟩,⟨Z1931,Z5564,Z1931,Z1931⟩,⟨Z2748,(R (R Z6402 u21 21) u85 85),Z2748,Z2748⟩⟩,⟨⟨Z517,Z3716,Z7313,Z517⟩,⟨Z1402,Z5142,Z1402,Z1402⟩,⟨(R (R Z2131 u73 73) u97 97),Z5730,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R (R Z2970 u50 50) u57 57),Z6552,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u74 Z703 74),Z4752,Z7494,(R u74 Z703 74)⟩,⟨(R u96 Z1556 96),Z5263,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2274 112),Z5926,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3133,Z6737,Z3133,Z3133⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z4928,Z7609,(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1750,Z5403,Z1750,Z1750⟩,⟨(R u48 Z2409 48),(R (R Z6124 u21 21) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3322,Z6855,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3378,Z6949,(R u1 Z92 1)⟩,⟨Z1095,Z4948,(R (R Z7642 u21 21) u85 85),Z1095⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5480,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2482 112),Z6262,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z320,Z3572,Z7099,Z320⟩,⟨Z1307,Z5056,(R Z7765 u119 119),Z1307⟩,⟨Z1976,Z5597,Z1976,Z1976⟩,⟨Z2778,(R (R Z6450 u21 21) u85 85),Z2778,Z2778⟩⟩,⟨⟨(R Z563 u67 67),Z3828,Z7355,(R Z563 u67 67)⟩,⟨(R u96 Z1440 96),Z5185,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2176,Z5794,Z2176,Z2176⟩,⟨Z3005,Z6612,Z3005,Z3005⟩⟩,⟨⟨Z749,Z4805,Z7528,Z749⟩,⟨(R u96 Z1602 96),Z5290,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2315,Z5992,Z2315,Z2315⟩,⟨Z3168,(R Z6789 u119 119),Z3168,Z3168⟩⟩⟩,⟨⟨⟨Z161,Z3433,(R (R Z6973 u21 21) u85 85),Z161⟩,⟨(R Z1145 u85 85),Z4973,(R (R Z7660 u21 21) u85 85),(R Z1145 u85 85)⟩,⟨(R u116 Z1856 116),Z5520,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u113 Z2556 113),(R (R Z6304 u21 21) u85 85),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z356,Z3639,Z7119,Z356⟩,⟨(R u74 Z1352 74),Z5072,Z7811,(R u74 Z1352 74)⟩,⟨(R (R Z2027 u111 111) u119 119),Z5662,(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨Z2807,(R (R Z6468 u21 21) u85 85),Z2807,Z2807⟩⟩,⟨⟨Z634,Z3865,Z7403,Z634⟩,⟨(R Z1488 u21 21),Z5206,(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨Z2210,Z5830,Z2210,Z2210⟩,⟨(R Z3047 u115 115),(R Z6676 u119 119),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4879,(R Z7562 u119 119),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1640 32),Z5327,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2348,Z6044,Z2348,Z2348⟩,⟨Z3210,Z6815,Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z3458,Z7001,(R u69 (R u65 Z225 65) 69)⟩,⟨(R u32 Z1209 32),Z4999,(R (R (R Z7683 u21 21) u85 85) u119 119),(R u32 Z1209 32)⟩,⟨(R u69 Z1901 69),Z5545,(R u69 Z1901 69),(R u69 Z1901 69)⟩,⟨(R u116 Z2674 116),(R (R Z6356 u21 21) u85 85),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z405,Z3680,Z7149,Z405⟩,⟨Z1381,Z5111,Z1381,Z1381⟩,⟨(R u112 Z2073 112),Z5707,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u113 Z2933 113),Z6504,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u69 Z664 69),Z3881,(R (R Z7432 u21 21) u85 85),(R u69 Z664 69)⟩,⟨(R u32 Z1522 32),Z5236,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2243 48),Z5862,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3101,Z6713,Z3101,Z3101⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4912,Z7590,(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1657 96),Z5368,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2386 112),Z6084,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6838,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u69 Z275 69),Z3512,Z7066,(R u69 Z275 69)⟩,⟨(R u96 Z1245 96),Z5021,(R Z7714 u119 119),(R u96 Z1245 96)⟩,⟨Z1943,Z5570,Z1943,Z1943⟩,⟨(R (R Z2756 u50 50) u53 53),Z6413,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z529,Z3756,Z7322,Z529⟩,⟨Z1406,Z5146,Z1406,Z1406⟩,⟨Z2136,Z5744,Z2136,Z2136⟩,⟨Z2982,Z6566,Z2982,Z2982⟩⟩,⟨⟨(R u74 Z716 74),Z4763,(R (R Z7502 u21 21) u85 85),(R u74 Z716 74)⟩,⟨(R u96 Z1560 96),Z5267,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2281 112),Z5943,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3140,Z6743,Z3140,Z3140⟩⟩,⟨⟨(R Z1014 u52 52),Z4932,(R Z7614 u119 119),(R Z1014 u52 52)⟩,⟨(R (R Z1760 u66 66) u97 97),Z5422,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2457 48),Z6140,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3326,Z6876,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3385,Z6957,(R u1 Z102 1)⟩,⟨(R Z1116 u21 21),Z4952,(R (R Z7647 u21 21) u85 85),(R Z1116 u21 21)⟩,⟨Z1833,Z5493,Z1833,Z1833⟩,⟨(R u112 (R Z2487 u111 111) 112),(R Z6280 u119 119),(R u112 (R Z2487 u111 111) 112),(R u112 (R Z2487 u111 111) 112)⟩⟩,⟨⟨(R u69 Z328 69),Z3613,Z7106,(R u69 Z328 69)⟩,⟨(R Z1328 u10 10),Z5060,Z7775,(R Z1328 u10 10)⟩,⟨Z1990,Z5612,Z1990,Z1990⟩,⟨Z2782,(R (R Z6454 u21 21) u85 85),Z2782,Z2782⟩⟩,⟨⟨(R Z586 u10 10),Z3832,Z7362,(R Z586 u10 10)⟩,⟨(R u96 Z1450 96),Z5191,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u74 Z2180 74),Z5803,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u51 Z3017 51),Z6622,(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨(R Z772 u111 111),Z4821,Z7536,(R Z772 u111 111)⟩,⟨(R u96 Z1606 96),Z5303,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2327,Z6012,Z2327,Z2327⟩,⟨Z3179,Z6797,Z3179,Z3179⟩⟩⟩,⟨⟨⟨Z165,Z3439,(R (R (R Z6978 u21 21) u85 85) u119 119),Z165⟩,⟨Z1167,Z4978,(R (R Z7665 u21 21) u85 85),Z1167⟩,⟨(R u116 Z1860 116),Z5528,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u51 (R u49 Z2587 49) 51),Z6316,(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩⟩,⟨⟨Z366,Z3656,Z7128,Z366⟩,⟨Z1363,Z5083,Z7815,Z1363⟩,⟨(R u48 Z2039 48),Z5669,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2864,(R (R (R Z6478 u21 21) u85 85) u119 119),Z2864,Z2864⟩⟩,⟨⟨(R Z642 u5 5),Z3869,(R (R Z7411 u21 21) u85 85),(R Z642 u5 5)⟩,⟨Z1504,Z5214,Z1504,Z1504⟩,⟨Z2219,Z5834,Z2219,Z2219⟩,⟨Z3052,Z6688,Z3052,Z3052⟩⟩,⟨⟨(R Z904 u17 17),Z4896,(R (R Z7569 u21 21) u85 85),(R Z904 u17 17)⟩,⟨(R u96 Z1645 96),Z5342,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2352 48),Z6052,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3226,(R (R Z6819 u21 21) u85 85),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z3467,Z7029,(R u69 (R u65 Z238 65) 69)⟩,⟨(R u32 Z1216 32),Z5004,(R (R Z7687 u21 21) u85 85),(R u32 Z1216 32)⟩,⟨(R u69 Z1912 69),Z5554,(R u69 Z1912 69),(R u69 Z1912 69)⟩,⟨(R u116 (R Z2678 u115 115) 116),Z6370,(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨(R u74 Z504 74),Z3699,(R Z7163 u119 119),(R u74 Z504 74)⟩,⟨Z1390,Z5128,Z1390,Z1390⟩,⟨Z2084,Z5714,Z2084,Z2084⟩,⟨(R u113 Z2939 113),Z6524,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z680,Z4733,Z7446,Z680⟩,⟨(R u32 Z1532 32),Z5248,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2254 48),Z5867,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3115,(R (R Z6719 u21 21) u85 85),Z3115,Z3115⟩⟩,⟨⟨Z953,Z4919,Z7598,Z953⟩,⟨Z1725,Z5376,Z1725,Z1725⟩,⟨(R u112 Z2390 112),Z6094,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z6844 u119 119),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u69 Z282 69),Z3530,(R (R Z7083 u21 21) u85 85),(R u69 Z282 69)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5031,(R Z7729 u119 119),(R (R Z1275 u9 9) u17 17)⟩,⟨Z1951,Z5576,Z1951,Z1951⟩,⟨Z2762,Z6420,Z2762,Z2762⟩⟩,⟨⟨(R Z533 u9 9),Z3761,(R (R Z7333 u21 21) u85 85),(R Z533 u9 9)⟩,⟨Z1410,Z5154,Z1410,Z1410⟩,⟨(R Z2158 u10 10),Z5749,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2988,Z6574,Z2988,Z2988⟩⟩,⟨⟨Z736,Z4773,(R (R Z7507 u21 21) u85 85),Z736⟩,⟨(R u32 Z1574 32),Z5271,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2295,Z5958,Z2295,Z2295⟩,⟨Z3146,Z6765,Z3146,Z3146⟩⟩,⟨⟨Z1018,Z4936,Z7624,Z1018⟩,⟨Z1765,Z5430,Z1765,Z1765⟩,⟨(R u48 Z2462 48),(R Z6154 u119 119),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3333,(R (R Z6889 u21 21) u85 85),Z3333,Z3333⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40872 ok40872)
