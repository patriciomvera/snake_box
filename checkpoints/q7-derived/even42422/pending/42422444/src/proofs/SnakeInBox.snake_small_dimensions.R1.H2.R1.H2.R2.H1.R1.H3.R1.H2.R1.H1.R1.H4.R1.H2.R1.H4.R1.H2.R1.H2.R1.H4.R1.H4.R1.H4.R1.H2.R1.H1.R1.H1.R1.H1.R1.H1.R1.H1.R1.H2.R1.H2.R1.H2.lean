import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s20826 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 8043600157037493141532) (lf 286731) (lf 286731)) (node (lf 8560118005452542083208) (lf 1319022) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 135804116164807) (lf 3227943)) (node (node (lf 113809185431691) (lf 7527082324569524437036) (lf 113809185431691) (lf 113809185431691)) (node (lf 11437260579666835849238) (lf 135249326424076) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 761945) (lf 3211631)) (node (node (lf 84628054252200188107210772) (lf 9298276018015710412876) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4228341807) (lf 135250265948186) (lf 4228341807) (lf 4228341807)) (lf 139104933028053) (lf 837756396606275614)) (node (node (lf 8191210140627843104918) (lf 1044923633766301710) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 12175256455500754599946) (lf 1056889) (lf 7600833256674315042832))) (node (node (node (lf 40134926082057) (lf 9150566931048665137180) (lf 40134926082057) (lf 40134926082057)) (node (lf 11142112670088899641358) (lf 17247879242) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 8120901657) (lf 3408193)) (node (node (lf 82209907429036952849072140) (lf 8855419034664868462636) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825655849) (lf 9530359822) (lf 3825655849) (lf 3825655849)) (lf 2105553) (lf 3473785)) (node (node (lf 10404369013426366930954) (lf 9372026973210245202010) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 17114325167) (lf 11140956198) (lf 17114325167) (lf 17114325167)) (lf 140204444672215) (lf 1080959575597105187)) (node (node (lf 1315079681179164706) (lf 17248206870) (lf 1315079681179164706) (lf 1315079681179164706)) (lf 122059751022734) (lf 3416479) (lf 7895909108658213191704))) (node (node (node (lf 5033385995) (lf 9297996769550045495326) (lf 5033385995) (lf 5033385995)) (node (lf 7583703057) (lf 7748272096877392019464) (lf 7583703057) (lf 7583703057)) (lf 999920078253867162) (lf 3244363)) (node (node (lf 14161240211) (lf 9372062977818008420398) (lf 14161240211) (lf 14161240211)) (node (lf 16711622825) (lf 884756) (lf 16711622825) (lf 16711622825)) (lf 16644907176) (lf 684626310546522128)) (node (node (lf 8043618171440365453450) (lf 141296371580936) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 2105529) (lf 901194) (lf 2105529) (lf 2105529)) (lf 113643749955257345633878072) (lf 963886874261880867)) (node (node (lf 100067236446375) (lf 1157533966220705818) (lf 100067236446375) (lf 100067236446375)) (lf 1522266157846519874) (lf 3178773) (lf 9372026936926361485336))) (node (node (node (lf 112710479126669) (lf 9298275992726942973982) (lf 112710479126669) (lf 112710479126669)) (node (lf 12483739828) (lf 891787497976676360) (lf 12483739828) (lf 12483739828)) (lf 6376087631) (lf 3473761)) (node (node (lf 87421443301523) (lf 9298140900131284402234) (lf 87421443301523) (lf 87421443301523)) (node (lf 8389107765) (lf 891795194558070806) (lf 8389107765) (lf 8389107765)) (lf 13503584177088541343790) (lf 981868287690563608)) (node (node (lf 1302559) (lf 141296640294924) (lf 1302559) (lf 1302559)) (node (lf 1468220762355195970) (lf 16509747310) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 68727329366109) (lf 8043465042451602014224)) (node (node (lf 92919941079177) (lf 17248337958) (lf 92919941079177) (lf 92919941079177)) (lf 16443482325) (lf 3277083) (lf 9297870667660967264284)))) (node (node (node (node (lf 1204363) (lf 8855274910680699322396) (lf 1204363) (lf 1204363)) (node (lf 59926403915789) (lf 16510099574) (lf 59926403915789) (lf 59926403915789)) (lf 135804116066455) (lf 3375401)) (node (node (lf 113810124955787) (lf 8043618180232095678508) (lf 113810124955787) (lf 113810124955787)) (node (lf 16577405111) (lf 82472901722126) (lf 16577405111) (lf 16577405111)) (lf 1827037) (lf 3375473)) (node (node (lf 972865490711134344) (lf 9150548944137946316878) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8523341879) (lf 108862657576996) (lf 8523341879) (lf 8523341879)) (lf 138555110105300) (lf 963862685005709347)) (node (node (lf 270367) (lf 141297579147284) (lf 270367) (lf 270367)) (lf 59928551710733) (lf 2105593) (lf 9371864802941729341456))) (node (node (node (lf 92919001391241) (lf 9372026939125384740892) (lf 92919001391241) (lf 92919001391241)) (node (lf 855780697969049742) (lf 141301337931858) (lf 855780697969049742) (lf 855780697969049742)) (lf 16711885013) (lf 3522881)) (node (node (lf 97316511015053) (lf 9372026947921477763116) (lf 97316511015053) (lf 97316511015053)) (node (lf 8120639541) (lf 7748524301755060109326) (lf 8120639541) (lf 8120639541)) (lf 1908841) (lf 3219847)) (node (node (lf 120407060603027) (lf 9372081032898448162936) (lf 120407060603027) (lf 120407060603027)) (node (lf 96718788214909369626001440) (lf 1044926379994988582) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 139654621749462) (lf 963870381587218467)) (node (node (lf 99517413499013) (lf 1044923634303172630) (lf 99517413499013) (lf 99517413499013)) (lf 5436416017) (lf 3547567) (lf 7895918115857467949080))) (node (node (node (lf 84671925944459) (lf 8855355976573503766558) (lf 84671925944459) (lf 84671925944459)) (node (lf 16174686383) (lf 84671522357256) (lf 16174686383) (lf 16174686383)) (lf 6241820701) (lf 3162451)) (node (node (lf 46732801155093) (lf 8855364995867386429492) (lf 46732801155093) (lf 46732801155093)) (node (lf 1414164371881811994) (lf 84672461881366) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 62129722466349) (lf 702645107102547992)) (node (node (lf 33537051025429) (lf 141296371875848) (lf 33537051025429) (lf 33537051025429)) (node (lf 9445588753034933305504) (lf 14093746258) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 9445854497302812360888) (lf 1144031961552699427)) (node (node (lf 1384489) (lf 88521021702170) (lf 1384489) (lf 1384489)) (lf 119861130461395) (lf 3293461) (lf 6420178592157042720796))) (node (node (node (lf 7526974222789667537028) (lf 9297933724652820332584) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1482805) (lf 7748272099076415275020) (lf 1482805) (lf 1482805)) (lf 6376054815) (lf 3162467)) (node (node (lf 118209782161559) (lf 1080977167783411784) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685107381) (lf 1107967979624677398) (lf 12685107381) (lf 12685107381)) (lf 62129856913457) (lf 1143997876691820568)) (node (node (lf 34636696870927) (lf 141296773791758) (lf 34636696870927) (lf 34636696870927)) (node (lf 14362984647) (lf 115456103563338) (lf 14362984647) (lf 14362984647)) (lf 114852675792886373586534460) (lf 6420169578360718196752)) (node (node (lf 101716168335497) (lf 1157559255793827878) (lf 101716168335497) (lf 101716168335497)) (lf 65427317907539) (lf 3490077) (lf 8043537106642709839900)))) (node (node (node (node (lf 1122437) (lf 981870486714122268) (lf 1122437) (lf 1122437)) (node (lf 846773498580074636) (lf 945864784204152902) (lf 846773498580074636) (lf 846773498580074636)) (lf 9076770979996205891734) (lf 3359023)) (node (node (lf 927837190414786698) (lf 8855355984270085161004) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 16577454263) (lf 90169483231246) (lf 16577454263) (lf 16577454263)) (lf 1826977) (lf 3309941)) (node (node (lf 1269787) (lf 9298276019115222040654) (lf 1269787) (lf 1269787)) (node (lf 12819325111) (lf 11006738468) (lf 12819325111) (lf 12819325111)) (lf 1135043461982617780) (lf 918828887084204067)) (node (node (lf 1319071) (lf 10805133332) (lf 1319071) (lf 1319071)) (lf 1695823) (lf 3219847) (lf 9371909838938003128336))) (node (node (node (lf 92369178402948) (lf 8043555122140730982430) (lf 92369178402948) (lf 92369178402948)) (node (lf 104465350049934) (lf 1157560359734657128) (lf 104465350049934) (lf 104465350049934)) (lf 52232909905947) (lf 3227975)) (node (node (lf 7674566190327676371080) (lf 7896134300734210031662) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12416639157) (lf 10334978068) (lf 12416639157) (lf 12416639157)) (lf 66527500509225) (lf 3441021)) (node (node (lf 120407194820755) (lf 1157502079175065608) (lf 120407194820755) (lf 120407194820755)) (node (lf 1564833) (lf 127556637229126) (lf 1564833) (lf 1564833)) (lf 139654554370230) (lf 1080966172666970147)) (node (node (lf 98967322140804) (lf 1098966829831716886) (lf 98967322140804) (lf 98967322140804)) (lf 14027448465) (lf 3293453) (lf 7527046284777389129752))) (node (node (node (lf 42334217707533) (lf 9371873817837565493278) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879653521) (lf 108860778528776) (lf 11879653521) (lf 11879653521)) (lf 14832853149) (lf 3293523)) (node (node (lf 1243039680132513813) (lf 9372026953419035902006) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 1564859) (lf 108861718052886) (lf 1564859) (lf 1564859)) (lf 1639371844329504812) (lf 774702703288090648)) (node (node (lf 85837127663781805736280076) (lf 1157509776025010188) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14295867525) (lf 15570141288) (lf 14295867525) (lf 14295867525)) (lf 2089213) (lf 1135039055815114819)) (node (node (lf 57727112224777) (lf 11006148641) (lf 57727112224777) (lf 57727112224777)) (lf 1744981) (lf 3277079) (lf 711654507863588892))) (node (node (node (lf 7527046286980976582788) (lf 1144006672785145896) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16443187381) (lf 90169349013516) (lf 16443187381) (lf 16443187381)) (lf 14967070927) (lf 3309923)) (node (node (lf 963870386017198226) (lf 1144046255204073544) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12685058221) (lf 91269800181786) (lf 12685058221) (lf 12685058221)) (lf 140753663492304) (lf 819740897712562204)) (node (node (lf 52228882882575) (lf 738678859104550926) (lf 52228882882575) (lf 52228882882575)) (lf 12101532535098593320968) (lf 69826975227967) (lf 9371648630159615164432)) (node (node (lf 128104984289445) (lf 1318986) (lf 128104984289445) (lf 128104984289445)) (lf 65426780905495) (lf 3490079) (lf 8855211860285916020764)))) (node (node (node (node (lf 1122313) (lf 9371864809538799108124) (lf 1122313) (lf 1122313)) (node (lf 103365704188044) (lf 1107994370789785670) (lf 103365704188044) (lf 103365704188044)) (lf 5973401625) (lf 3359035)) (node (node (lf 9346855575561) (lf 8855364991469339918380) (lf 9346855575561) (lf 9346855575561)) (node (lf 105015642742935) (lf 9530064910) (lf 105015642742935) (lf 105015642742935)) (lf 1810593) (lf 3309943)) (node (node (lf 50031738724379) (lf 9372026971011221946454) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819292335) (lf 108862791794726) (lf 12819292335) (lf 12819292335)) (lf 66528440148023) (lf 1080958476085649452)) (node (node (lf 303139) (lf 141303619682324) (lf 303139) (lf 303139)) (lf 61028197523471) (lf 3293443) (lf 5829873772398985314328))) (node (node (node (lf 1812045835) (lf 8043591150937750011934) (lf 1812045835) (lf 1812045835)) (node (lf 3288719377) (lf 141303753916526) (lf 3288719377) (lf 3288719377)) (lf 14832853147) (lf 3408201)) (node (node (lf 10403111059) (lf 9150666020136072118318) (lf 10403111059) (lf 10403111059)) (node (lf 12416622761) (lf 13288128532) (lf 12416622761) (lf 12416622761)) (lf 136905372803241) (lf 3383707)) (node (node (lf 6862900449933387776138) (lf 10805641224) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1548449) (lf 135253218738246) (lf 1548449) (lf 1548449)) (lf 66528440295481) (lf 1117004865827602467)) (node (node (lf 1324083581899038754) (lf 1157516374034399258) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 1728595) (lf 3440913) (lf 7600842268271616311320))) (node (node (node (lf 95117487743115) (lf 9298140884738121613342) (lf 95117487743115) (lf 95117487743115)) (node (lf 12282405011) (lf 9127690248) (lf 12282405011) (lf 12282405011)) (lf 16980353229) (lf 3318163)) (node (node (lf 1252030385236410391) (lf 9298077849736501100602) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 4094124077) (lf 10067214358) (lf 4094124077) (lf 4094124077)) (lf 62129856700463) (lf 837753097467224088)) (node (node (lf 990879889489084556) (lf 88520081883148) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14228750468) (lf 901228) (lf 14228750468) (lf 14228750468)) (lf 17114554555) (lf 5756068777307456864272)) (node (node (lf 89464347826474012186542088) (lf 1107975679092113444) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 14832804051) (lf 3473689) (lf 7895918118056491204636))) (node (node (node (lf 43433863667727) (lf 9298239969427482083368) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702591025317) (lf 115458116829196) (lf 134702591025317) (lf 134702591025317)) (lf 17114587351) (lf 3260777)) (node (node (lf 13745439023113) (lf 8855419052257054507084) (lf 13745439023113) (lf 13745439023113)) (node (lf 16980091053) (lf 127553684439066) (lf 16980091053) (lf 16980091053)) (lf 68727597867093) (lf 1144000075715076124)) (node (node (lf 86441664369572614550798358) (lf 17248141326) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12175256455500821782594) (lf 1153061708849987774) (lf 9371657637358869921808)) (node (node (lf 128104984289417) (lf 15570575464) (lf 128104984289417) (lf 128104984289417)) (lf 135804250415303) (lf 3309861) (lf 7600842270470639566876))))) (node (node (node (node (node (lf 141841429446666) (lf 7822257242551085383708) (lf 141841429446666) (lf 141841429446666)) (node (lf 8560118009301034123400) (lf 2105454) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 118211661586583) (lf 3260711)) (node (node (lf 113810124972175) (lf 8855247897879028072492) (lf 113810124972175) (lf 113810124972175)) (node (lf 11437512784544570728486) (lf 891789696999931916) (lf 11437512784544570728486) (lf 11437512784544570728486)) (lf 1056857) (lf 3244399)) (node (node (lf 84628054252200188107210760) (lf 9372062994310682837068) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228341791) (lf 891797395997245466) (lf 4228341791) (lf 4228341791)) (lf 139104933028021) (lf 963857187447529502)) (node (node (lf 8191210140627843104910) (lf 141296774529038) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1679437) (lf 1056881) (lf 8855211853688846254096))) (node (node (node (lf 1188989886728962057) (lf 9298140883638609985564) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11142328850567662002214) (lf 134151224066122) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 14564384981) (lf 3440961)) (node (node (lf 82209907429036952849072136) (lf 9298140892434703007788) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825655833) (lf 134149948997646) (lf 3825655833) (lf 3825655833)) (lf 1712289) (lf 3506553)) (node (node (lf 10404369013426501148682) (lf 9298276037806919712880) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 17114325151) (lf 11140972582) (lf 17114325151) (lf 17114325151)) (lf 140204444672183) (lf 1116988373152940067)) (node (node (lf 1315079681447600162) (lf 891801246972297238) (lf 1315079681447600162) (lf 1315079681447600162)) (lf 5436465225) (lf 3449251) (lf 8043483061248158040088))) (node (node (node (lf 9597722763) (lf 9371783745845017919518) (lf 9597722763) (lf 9597722763)) (node (lf 11879702701) (lf 693629111150739464) (lf 11879702701) (lf 11879702701)) (lf 6241869909) (lf 3260747)) (node (node (lf 1728659) (lf 8043618184630142189620) (lf 1728659) (lf 1728659)) (node (lf 16711622809) (lf 901140) (lf 16711622809) (lf 16711622809)) (lf 136355549880488) (lf 1080943082922598416)) (node (node (lf 8043618172539877081226) (lf 945844441561317384) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1450145) (lf 16375513162) (lf 1450145) (lf 1450145)) (lf 136905775554793) (lf 1117009263874179107)) (node (node (lf 11678318759) (lf 88521021407258) (lf 11678318759) (lf 11678318759)) (lf 120410953392339) (lf 3195157) (lf 9298275989428408090648))) (node (node (node (lf 112711552868493) (lf 774711499716657192) (lf 112711552868493) (lf 112711552868493)) (node (lf 12215287954) (lf 74774173270024) (lf 12215287954) (lf 12215287954)) (lf 8523604059) (lf 3490145)) (node (node (lf 100615582834835) (lf 9371927876426256826426) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094009373) (lf 945838390623420438) (lf 4094009373) (lf 4094009373)) (lf 1648386740299874350) (lf 1080947480969109528)) (node (node (lf 17044242358287) (lf 1107974028415385612) (lf 17044242358287) (lf 17044242358287)) (node (lf 1468220762757849154) (lf 1044943972181033030) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 68727329366077) (lf 9371630615761105649680)) (node (node (lf 128104447402149) (lf 91270270238758) (lf 128104447402149) (lf 128104447402149)) (lf 1098999269854716114) (lf 3391773) (lf 9371657643955939688476)))) (node (node (node (node (lf 9799024772) (lf 9150422815860589019164) (lf 9799024772) (lf 9799024772)) (node (lf 11068316686594672459788) (lf 17248993398) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 9076798002144061571270) (lf 3424553)) (node (node (lf 113811198697611) (lf 1144008871808401452) (lf 113811198697611) (lf 113811198697611)) (node (lf 135802102669479) (lf 675618016813301774) (lf 135802102669479) (lf 135802102669479)) (lf 1827033) (lf 3482023)) (node (node (lf 972878685320454294) (lf 9150666037728258162766) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 4228243487) (lf 11006459940) (lf 4228243487) (lf 4228243487)) (lf 138555110105268) (lf 1080956277062172707)) (node (node (lf 270365) (lf 1318932) (lf 270365) (lf 270365)) (lf 14027432077) (lf 2105585) (lf 7896134284241535614992))) (node (node (node (lf 756688309946753156) (lf 8043537107742221467678) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 104465417232550) (lf 1108000967859552338) (lf 104465417232550) (lf 104465417232550)) (lf 14564368537) (lf 3547567)) (node (node (lf 97316511015049) (lf 9298276000423524368428) (lf 97316511015049) (lf 97316511015049)) (node (lf 3825541145) (lf 945833992576909326) (lf 3825541145) (lf 3825541145)) (lf 66528037642313) (lf 3375485)) (node (node (lf 102814874558603) (lf 10805583892) (lf 102814874558603) (lf 102814874558603)) (node (lf 1564861) (lf 1098969576328740902) (lf 1564861) (lf 1564861)) (lf 139654621749430) (lf 1116992771199516707)) (node (node (lf 810742502202318980) (lf 1157552657650221078) (lf 810742502202318980) (lf 810742502202318980)) (lf 7583965201) (lf 3383707) (lf 8043492068447412797464))) (node (node (node (lf 1155085) (lf 9298077834343338311710) (lf 1155085) (lf 1155085)) (node (lf 11879686313) (lf 693629116787933192) (lf 11879686313) (lf 11879686313)) (lf 8389369885) (lf 3195219)) (node (node (lf 46732801187861) (lf 9372026952319524274228) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685107355) (lf 693636813369327638) (lf 12685107355) (lf 12685107355)) (lf 68726792233005) (lf 711652306357305368)) (node (node (lf 51129237069845) (lf 725157614727577612) (lf 51129237069845) (lf 51129237069845)) (node (lf 581699) (lf 14093762642) (lf 581699) (lf 581699)) (lf 9445854497302812229816) (lf 1117024657037197347)) (node (node (lf 22542605918217) (lf 1157559254988521498) (lf 22542605918217) (lf 22542605918217)) (lf 117661972979858) (lf 3326229) (lf 6641539521041959993372))) (node (node (node (lf 7527046280383705464964) (lf 8855220874082240544808) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 64325524299797) (lf 9395404812) (lf 64325524299797) (lf 64325524299797)) (lf 8523604047) (lf 3195235)) (node (node (lf 118209782210711) (lf 1117005965339246664) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685107373) (lf 8560235088593331830806) (lf 12685107373) (lf 12685107373)) (lf 62129722499121) (lf 711654505380560924)) (node (node (lf 52228882915343) (lf 725162012908371982) (lf 52228882915343) (lf 52228882915343)) (node (lf 57729259986953) (lf 127550731649098) (lf 57729259986953) (lf 57729259986953)) (lf 16980549821) (lf 6862891436130552741904)) (node (node (lf 128105521160359) (lf 1157560355305472038) (lf 128105521160359) (lf 128105521160359)) (lf 65426781003847) (lf 3522845) (lf 6862963500321660567580)))) (node (node (node (node (lf 11074117765) (lf 1144000075715379228) (lf 11074117765) (lf 11074117765)) (node (lf 103365905588388) (lf 141300532609094) (lf 103365905588388) (lf 103365905588388)) (lf 9076798002144061472918) (lf 3457327)) (node (node (lf 927837191354318991) (lf 9150503889449974857772) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12282290327) (lf 91268994875406) (lf 12282290327) (lf 12282290327)) (lf 1810649) (lf 3211639)) (node (node (lf 32437673631771) (lf 9372062995410194464846) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819325103) (lf 11006754852) (lf 12819325103) (lf 12819325103)) (lf 2023543) (lf 927836086473162787)) (node (node (lf 1319069) (lf 115459526115348) (lf 1319069) (lf 1319069)) (lf 61028197556295) (lf 3227907) (lf 9150666003643397701648))) (node (node (node (lf 92369178460297) (lf 9371720695450234617886) (lf 92369178460297) (lf 92369178460297)) (node (lf 1450033) (lf 17247879276) (lf 1450033) (lf 1450033)) (lf 52232909840411) (lf 3260743)) (node (node (lf 7674638256168252850316) (lf 8855364992568851546158) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416639145) (lf 84669777526804) (lf 12416639145) (lf 12416639145)) (lf 1621361844068098088) (lf 3473789)) (node (node (lf 102815008776331) (lf 725157614459142152) (lf 102815008776331) (lf 102815008776331)) (node (lf 2105535) (lf 13288439878) (lf 2105535) (lf 2105535)) (lf 2039929) (lf 1116994970222805027)) (node (node (lf 98967590576260) (lf 1157559254720086038) (lf 98967590576260) (lf 98967590576260)) (lf 16174948557) (lf 3326221) (lf 8043555118842196099096))) (node (node (node (lf 42334217805837) (lf 8043744273325080887326) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686377) (lf 9127411720) (lf 16174686377) (lf 16174686377)) (lf 14832804045) (lf 3342675)) (node (node (lf 1237015) (lf 9372062982216054931510) (lf 1237015) (lf 1237015)) (node (lf 1532059) (lf 10066935830) (lf 1532059) (lf 1532059)) (lf 1639378441399271468) (lf 783709901133471768)) (node (node (lf 85837127663781805736230924) (lf 1157515273583230988) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1736908) (lf 15570157672) (lf 1736908) (lf 1736908)) (lf 2072795) (lf 1144046255204073507)) (node (node (lf 89462576903014139050622984) (lf 11007172644) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 64327135158293) (lf 3293463) (lf 7526983236581629083676))) (node (node (node (lf 1171471) (lf 8855355982071061905448) (lf 1171471) (lf 1171471)) (node (lf 12685058213) (lf 91268860657676) (lf 12685058213) (lf 12685058213)) (lf 17114587355) (lf 3342691)) (node (node (lf 963870386419859607) (lf 1144052852273938504) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12685058205) (lf 108861986488346) (lf 12685058205) (lf 12685058205)) (lf 140753663295664) (lf 963856087935901724)) (node (node (lf 52231030431767) (lf 747686058359308302) (lf 52231030431767) (lf 52231030431767)) (lf 50033081294923) (lf 14093889002893308837950) (lf 6346391609265000529936)) (node (node (lf 101716168319113) (lf 2105418) (lf 101716168319113) (lf 101716168319113)) (lf 119311441748167) (lf 3178789) (lf 9297933718055750565916)))) (node (node (node (node (lf 22541666230281) (lf 7896134290838605381660) (lf 22541666230281) (lf 22541666230281)) (node (lf 846773498580074636) (lf 115459526115402) (lf 846773498580074636) (lf 846773498580074636)) (lf 5973385241) (lf 3522875)) (node (node (lf 26939175854093) (lf 9150512896649229615148) (lf 26939175854093) (lf 26939175854093)) (node (lf 135802505322663) (lf 115458251046926) (lf 135802505322663) (lf 135802505322663)) (lf 1777873) (lf 3408249)) (node (node (lf 50031738740763) (lf 9298276023513268551766) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819292319) (lf 11140677670) (lf 12819292319) (lf 12819292319)) (lf 69826975031351) (lf 1116987273641295907)) (node (node (lf 319523) (lf 135250735710228) (lf 319523) (lf 319523)) (lf 114912858267791) (lf 3318163) (lf 6346382606463792283672))) (node (node (node (lf 5033271307) (lf 8043600158137004769310) (lf 5033271307) (lf 5033271307)) (node (lf 3288703017) (lf 1108019659557224564) (lf 3288703017) (lf 3288703017)) (lf 14967070931) (lf 3539273)) (node (node (lf 1237139) (lf 9298239972726016966702) (lf 1237139) (lf 1237139)) (node (lf 12416622745) (lf 606228) (lf 12416622745) (lf 12416622745)) (lf 16644964585) (lf 3441023)) (node (node (lf 8043492070650799079562) (lf 17248092168) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 2105533) (lf 14093533258) (lf 2105533) (lf 2105533)) (lf 66528305946681) (lf 1080977167783411747)) (node (node (lf 1324087979945549858) (lf 10805788698) (lf 1324087979945549858) (lf 1324087979945549858)) (lf 12470404365078758056002) (lf 3457297) (lf 8043618169236979400728))) (node (node (node (lf 112709673787531) (lf 9371927861033094037534) (lf 112709673787531) (lf 112709673787531)) (node (lf 12550840467) (lf 9127706632) (lf 12550840467) (lf 12550840467)) (lf 14832738461) (lf 3375457)) (node (node (lf 1252047977422454807) (lf 8043735281518988918842) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 4094124061) (lf 10067230742) (lf 4094124061) (lf 4094124061)) (lf 69826438094895) (lf 83567715835928)) (node (node (lf 990895282853224602) (lf 945844441829752844) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1630279) (lf 16375513196) (lf 1630279) (lf 1630279)) (lf 1794235) (lf 6346364587667236257808)) (node (node (lf 89464347826477860678565896) (lf 11140382753) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 134705007206611) (lf 3490073) (lf 8043492070646436053020))) (node (node (node (lf 9961448981879765196810) (lf 9372026945722454507560) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 1098981675520925860) (lf 127552744914956) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 14967038111) (lf 3178861)) (node (node (lf 31337759301653) (lf 9298140910026889052236) (lf 31337759301653) (lf 31337759301653)) (node (lf 16980091037) (lf 10335649818) (lf 16980091037) (lf 16980091037)) (lf 68727597867061) (lf 756691601501478942)) (node (node (lf 86441664369572614550798350) (lf 891801246435426318) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 99739700883462732043010058) (lf 2105473) (lf 8855193839290336739344)) (node (node (lf 6789194545579406164104) (lf 17248878696) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 122609976631495) (lf 3326245) (lf 6862999529118679597084))))) (node (node (node (node (node (lf 1138821) (lf 7896044218846057807900) (lf 1138821) (lf 1138821)) (node (lf 8560118009301034107016) (lf 16375881844) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 135804116164759) (lf 3309863)) (node (node (lf 113811198713999) (lf 8855256905078282829868) (lf 113811198713999) (lf 113811198713999)) (node (lf 12416639143) (lf 891789699415851020) (lf 12416639143) (lf 12416639143)) (lf 729121) (lf 3285391)) (node (node (lf 84628054252200188107194376) (lf 9372081008709192351820) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8523341883) (lf 84669643702298) (lf 8523341883) (lf 8523341883)) (lf 136905641074869) (lf 1116979577059827742)) (node (node (lf 8191210140627843072142) (lf 1098966829294845966) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 59928820162635) (lf 2105599) (lf 9371720687753653223440))) (node (node (node (lf 92918464454789) (lf 9371927859933582409756) (lf 92918464454789) (lf 92918464454789)) (node (lf 97318524477583) (lf 135250735710282) (lf 97318524477583) (lf 97318524477583)) (lf 16711885015) (lf 3473729)) (node (node (lf 82209907429036952849055752) (lf 9150666019036560490540) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8120639543) (lf 135249460641806) (lf 8120639543) (lf 8120639543)) (lf 9445732885817342951584) (lf 3539321)) (node (node (lf 87421711769747) (lf 9372063014101892137072) (lf 87421711769747) (lf 87421711769747)) (node (lf 516153) (lf 134151559610406) (lf 516153) (lf 516153)) (lf 136905775308983) (lf 1144009971319816227)) (node (node (lf 99517413531813) (lf 88520752971798) (lf 99517413531813) (lf 99517413531813)) (lf 5436448841) (lf 3482023) (lf 9371648634557661675544))) (node (node (node (lf 10403029131) (lf 981871586225750046) (lf 10403029131) (lf 10403029131)) (node (lf 11879702697) (lf 9126969352) (lf 11879702697) (lf 11879702697)) (lf 8389369947) (lf 3293515)) (node (node (lf 29139004497941) (lf 8855355988668131672116) (lf 29139004497941) (lf 29139004497941)) (node (lf 1531963) (lf 16375513108) (lf 1531963) (lf 1531963)) (lf 68727060930637) (lf 1116971880478433296)) (node (node (lf 1286173) (lf 1157552656710696968) (lf 1286173) (lf 1286173)) (node (lf 2105521) (lf 16509747274) (lf 2105521) (lf 2105521)) (lf 136905775456473) (lf 981902372551442467)) (node (node (lf 12215189671) (lf 141297579540506) (lf 12215189671) (lf 12215189671)) (lf 118211795902611) (lf 3227925) (lf 6198817663272125448220))) (node (node (node (lf 112711552966797) (lf 7527046293573482151976) (lf 112711552966797) (lf 112711552966797)) (node (lf 12483723410) (lf 78074720927756) (lf 12483723410) (lf 12483723410)) (lf 6376087583) (lf 3514795)) (node (node (lf 100615985504407) (lf 9372026955618059157562) (lf 100615985504407) (lf 100615985504407)) (node (lf 8389107757) (lf 1044917583901966358) (lf 8389107757) (lf 8389107757)) (lf 1974385) (lf 1116976278524944408)) (node (node (lf 34636696870935) (lf 1157560353560641548) (lf 34636696870935) (lf 34636696870935)) (node (lf 1687751) (lf 108859033731142) (lf 1687751) (lf 1687751)) (lf 14020102025498824769596) (lf 5829873768000938803216)) (node (node (lf 97318121824393) (lf 1157540564095877158) (lf 97318121824393) (lf 97318121824393)) (lf 1761367) (lf 3440925) (lf 6346436651858344083484)))) (node (node (node (node (lf 9463472261) (lf 9297996768450533867548) (lf 9463472261) (lf 9463472261)) (node (lf 97318390243469) (lf 108862456283206) (lf 97318390243469) (lf 97318390243469)) (lf 8191327264458147414166) (lf 3457321)) (node (node (lf 783713206245908618) (lf 7600977387255553949740) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12819292327) (lf 6125012664882062114830) (lf 12819292327) (lf 12819292327)) (lf 1827025) (lf 3178869)) (node (node (lf 7969822190145161576584) (lf 9298239990318203011150) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8523341871) (lf 115459727441956) (lf 8523341871) (lf 8523341871)) (lf 136355885252788) (lf 1116985074618007587)) (node (node (lf 270361) (lf 2105364) (lf 270361) (lf 270361)) (lf 14832738445) (lf 3162371) (lf 8855364976076177129488))) (node (node (node (lf 83572548509828) (lf 6862963501421172195358) (lf 83572548509828) (lf 83572548509828)) (node (lf 96768768655502) (lf 1157560358258262098) (lf 96768768655502) (lf 96768768655502)) (lf 16711884953) (lf 3162439)) (node (node (lf 114910844559501) (lf 9372080991117006307372) (lf 114910844559501) (lf 114910844559501)) (node (lf 8120639529) (lf 945833994321805326) (lf 8120639529) (lf 8120639529)) (lf 66528037642281) (lf 3391869)) (node (node (lf 120407060603019) (lf 2105377) (lf 120407060603019) (lf 120407060603019)) (node (lf 1564857) (lf 13288161350) (lf 1564857) (lf 1564857)) (lf 136356019486902) (lf 1144014369366392867)) (node (node (lf 98967590600869) (lf 88520753250326) (lf 98967590600869) (lf 98967590600869)) (lf 14027448525) (lf 3326217) (lf 9371657641756916432920))) (node (node (node (lf 24740957921293) (lf 7896134291938117009438) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879686289) (lf 90169080578056) (lf 11879686289) (lf 11879686289)) (lf 14832853197) (lf 3227987)) (node (node (lf 1243022086335823893) (lf 8043618185729653817398) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 1548475) (lf 90170020102166) (lf 1548475) (lf 1548475)) (lf 1639378441600868428) (lf 756688302966595608)) (node (node (lf 33537051025421) (lf 141296639574028) (lf 33537051025421) (lf 33537051025421)) (node (lf 614467) (lf 134154512400466) (lf 614467) (lf 614467)) (lf 9445854497302006923448) (lf 1117024657037197379)) (node (node (lf 57727112241189) (lf 1107974029354909722) (lf 57727112241189) (lf 57727112241189)) (lf 119860996235410) (lf 3162391) (lf 6715326497336932417564))) (node (node (node (lf 7527046286980976582794) (lf 8043618178033072422952) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 64324987297813) (lf 82472767504396) (lf 64324987297813) (lf 64324987297813)) (lf 8523603999) (lf 3228003)) (node (node (lf 819742003801809042) (lf 1144031961552699464) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12685107357) (lf 9076743922658138800150) (lf 12685107357) (lf 12685107357)) (lf 111225898279995991730552880) (lf 774704902311346204)) (node (node (lf 52231030431771) (lf 725164211931660302) (lf 52231030431771) (lf 52231030431771)) (node (lf 57729796874249) (lf 1108013059601662026) (lf 57729796874249) (lf 57729796874249)) (lf 1153060609204125884) (lf 7600761199080276983824)) (node (node (lf 128104447402121) (lf 13288874054) (lf 128104447402121) (lf 128104447402121)) (lf 47834326425623) (lf 3359007) (lf 7527046286976412385308)))) (node (node (node (node (lf 1155205) (lf 8855355975473992138780) (lf 1155205) (lf 1155205)) (node (lf 96768634421388) (lf 108862456578118) (lf 96768634421388) (lf 96768634421388)) (lf 9076798001593970114710) (lf 3359031)) (node (node (lf 927837191354310794) (lf 9298077842039919706156) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 16577388711) (lf 747675608435441678) (lf 16577388711) (lf 16577388711)) (lf 1810641) (lf 3252619)) (node (node (lf 50029859676187) (lf 9372026969911710318676) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325087) (lf 134151425392676) (lf 12819325087) (lf 12819325087)) (lf 69827109511255) (lf 954857684640227372)) (node (node (lf 1319065) (lf 141301337702420) (lf 1319065) (lf 1319065)) (lf 43435743043599) (lf 3252619) (lf 9372026932528314974224))) (node (node (node (lf 1138699) (lf 7600842271570151194654) (lf 1138699) (lf 1138699)) (node (lf 3288719405) (lf 141303619682412) (lf 3288719405) (lf 3288719405)) (lf 50033349713947) (lf 3293511)) (node (node (lf 7674638256168252850312) (lf 9150512897748741242926) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416639129) (lf 11006148628) (lf 12416639129) (lf 12416639129)) (lf 1621357445551554600) (lf 3506557)) (node (node (lf 120407194820747) (lf 88519813005320) (lf 120407194820747) (lf 120407194820747)) (node (lf 1548473) (lf 13288456262) (lf 1548473) (lf 1548473)) (lf 66528440393833) (lf 117653516124195)) (node (node (lf 1368103) (lf 1107974029086474262) (lf 1368103) (lf 1368103)) (lf 14027432081) (lf 3244303) (lf 8855211858086892765208))) (node (node (node (lf 9887797112474236461066) (lf 8855419026968287068190) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 16174686353) (lf 115457848393736) (lf 16174686353) (lf 16174686353)) (lf 16980353237) (lf 3391829)) (node (node (lf 30238650343447) (lf 981886979388538938) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548349) (lf 115458787917846) (lf 1548349) (lf 1548349)) (lf 69826572574799) (lf 810731499300347928)) (node (node (lf 121506572230797) (lf 10805673996) (lf 121506572230797) (lf 121506572230797)) (node (lf 1671300) (lf 134155988795496) (lf 1671300) (lf 1671300)) (lf 2072763) (lf 1135043453861691427)) (node (node (lf 89464347826477860678582308) (lf 11006910500) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 102762974726248130400632852) (lf 3408153) (lf 7600770212876601507868))) (node (node (node (lf 25840603766799) (lf 8855364989270316662824) (lf 25840603766799) (lf 25840603766799)) (node (lf 16443220149) (lf 108861046964236) (lf 16443220149) (lf 16443220149)) (lf 14967070879) (lf 3178857)) (node (node (lf 963870386419851410) (lf 8855365009061525962828) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16980091061) (lf 10335371290) (lf 16980091061) (lf 16980091061)) (lf 1153054011328954544) (lf 1116978477548199964)) (node (node (lf 86440483642843358226989070) (lf 1157516373229092878) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 50032947060747) (lf 14093889002892771967038) (lf 7895918111459421437968)) (node (node (lf 128105521160357) (lf 14094180434) (lf 128105521160357) (lf 128105521160357)) (lf 135804250415315) (lf 3195173) (lf 9371720694350722990108)))) (node (node (node (node (lf 40133852274697) (lf 8043735265026314502172) (lf 40133852274697) (lf 40133852274697)) (node (lf 1433647) (lf 127554154201162) (lf 1433647) (lf 1433647)) (lf 8120901705) (lf 3350935)) (node (node (lf 44531361898509) (lf 9371900847131911159852) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076653869361651826838) (lf 127552879132686) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 2105561) (lf 3424633)) (node (node (lf 10404224882845128286218) (lf 9372062999808240975958) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 17114325175) (lf 115459861659686) (lf 17114325175) (lf 17114325175)) (lf 1684412239320891446) (lf 1135001672419401772)) (node (node (lf 1351717) (lf 1157509776696098838) (lf 1351717) (lf 1351717)) (lf 122059751022790) (lf 3326211) (lf 6862891440528599253016))) (node (node (node (lf 1812062219) (lf 8043618172535514284062) (lf 1812062219) (lf 1812062219)) (node (lf 3288702993) (lf 76974940848136) (lf 3288702993) (lf 3288702993)) (lf 14967070875) (lf 3162443)) (node (node (lf 14161207443) (lf 9372026949020989390894) (lf 14161207443) (lf 14161207443)) (node (lf 16711622837) (lf 14093533204) (lf 16711622837) (lf 16711622837)) (lf 136355549880488) (lf 3506559)) (node (node (lf 8043618172539944263826) (lf 891801246032773128) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 1515697) (lf 15570108490) (lf 1515697) (lf 1515697)) (lf 113643749955258445950812216) (lf 1117005965339246627)) (node (node (lf 1324087980348203042) (lf 17248239642) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 1522263958689046594) (lf 3490065) (lf 7896134288639582126104))) (node (node (node (lf 112711552835723) (lf 9150666011339979096094) (lf 112711552835723) (lf 112711552835723)) (node (lf 12550856851) (lf 134149546344456) (lf 12550856851) (lf 12550856851)) (lf 16980353181) (lf 3408225)) (node (node (lf 1252047979033067543) (lf 8855419042361449857082) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 8389107771) (lf 134150485868566) (lf 8389107771) (lf 8389107771)) (lf 1648386740367253550) (lf 954846689523687448)) (node (node (lf 8117414157133615939724) (lf 1157540562351046668) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 47834058006599) (lf 16509747308) (lf 47834058006599) (lf 47834058006599)) (lf 139654889947322) (lf 7526956208386795044880)) (node (node (lf 97318121824421) (lf 11141390374) (lf 97318121824421) (lf 97318121824421)) (lf 16443416787) (lf 3162395) (lf 8855148809891132719132))) (node (node (node (lf 9961593105864873598986) (lf 9298275998224501112872) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1499191) (lf 9396142092) (lf 1499191) (lf 1499191)) (lf 14966972575) (lf 3244397)) (node (node (lf 31337759301641) (lf 9150666036628746534988) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564735) (lf 10335666202) (lf 1564735) (lf 1564735)) (lf 1675405039931916340) (lf 783713199668355102)) (node (node (lf 87421577519247) (lf 88520216100878) (lf 87421577519247) (lf 87421577519247)) (lf 12175202411205714526218) (lf 1056895) (lf 6420241635954756255760)) (node (node (lf 8560118009301034123428) (lf 1319020) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 135804653068499) (lf 3162407) (lf 8043591149838238384156))))) (node (node (node (node (node (lf 1204357) (lf 8043618171436002656284) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 17248977012) (lf 1417261) (lf 1417261)) (lf 135804653068487) (lf 3326247)) (node (node (lf 96217938911371) (lf 7527109346167288709164) (lf 96217938911371) (lf 96217938911371)) (node (lf 12416639127) (lf 9529622542) (lf 12416639127) (lf 12416639127)) (lf 106390194915959185433296928) (lf 3309935)) (node (node (lf 828750302635278472) (lf 8855401038958056620110) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4228309023) (lf 91270471270436) (lf 4228309023) (lf 4228309023)) (lf 139104664330421) (lf 1144001175226703902)) (node (node (lf 1318945) (lf 1157559254183215118) (lf 1318945) (lf 1318945)) (lf 59929625469003) (lf 2105597) (lf 8043618164838932889616))) (node (node (node (lf 92919001325701) (lf 9150666010240467468316) (lf 92919001325701) (lf 92919001325701)) (node (lf 105015105872015) (lf 1157552661676752978) (lf 105015105872015) (lf 105015105872015)) (lf 14564384921) (lf 3506497)) (node (node (lf 79724190736521) (lf 9298239971626505338924) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825639449) (lf 891790796511559694) (lf 3825639449) (lf 3825639449)) (lf 23757078562) (lf 3187075)) (node (node (lf 102814874558611) (lf 9372081028500401651824) (lf 102814874558611) (lf 102814874558611)) (node (lf 516145) (lf 135251071254566) (lf 516145) (lf 516145)) (lf 140204310192311) (lf 963869282075574307)) (node (node (lf 99517145063557) (lf 945844442500841494) (lf 99517145063557) (lf 99517145063557)) (lf 7583965257) (lf 3514795) (lf 6862900447727854010392))) (node (node (node (lf 10403045515) (lf 1144001175227007006) (lf 10403045515) (lf 10403045515)) (node (lf 11879702673) (lf 74771756908552) (lf 11879702673) (lf 11879702673)) (lf 8389369941) (lf 3342667)) (node (node (lf 46731190542357) (lf 9371864822732938641460) (lf 46731190542357) (lf 46731190542357)) (node (lf 172627486801979) (lf 16509747220) (lf 172627486801979) (lf 172627486801979)) (lf 68727060930605) (lf 1143993478645309456)) (node (node (lf 15944730714125) (lf 141296371859464) (lf 15944730714125) (lf 15944730714125)) (node (lf 2105505) (lf 127557442535506) (lf 2105505) (lf 2105505)) (lf 136905775456441) (lf 1117010363385823267)) (node (node (lf 12215238823) (lf 1157552657918656538) (lf 12215238823) (lf 12215238823)) (lf 120410819158163) (lf 3277077) (lf 6346391615862070296604))) (node (node (node (lf 6346382602072256233604) (lf 8855211866882985787432) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12483739794) (lf 639588117866725388) (lf 12483739794) (lf 12483739794)) (lf 8523604055) (lf 3539297)) (node (node (lf 118208171548823) (lf 1144026463994478664) (lf 118208171548823) (lf 118208171548823)) (node (lf 8389107741) (lf 1098960780235718678) (lf 8389107741) (lf 8389107741)) (lf 62129856946281) (lf 1134990677302861848)) (node (node (lf 52228882915351) (lf 88520215658510) (lf 52228882915351) (lf 52228882915351)) (node (lf 1753287) (lf 108859034009670) (lf 1753287) (lf 1753287)) (lf 14020102025498287898684) (lf 6346382602065745772560)) (node (node (lf 128104984289447) (lf 141298385141798) (lf 128104984289447) (lf 128104984289447)) (lf 48934106587159) (lf 3473693) (lf 6862945485923151052828)))) (node (node (node (node (lf 11074084997) (lf 9371783744745506291740) (lf 11074084997) (lf 11074084997)) (node (lf 103915460010125) (lf 141300532330566) (lf 103915460010125) (lf 103915460010125)) (lf 9076798002144061571222) (lf 3457325)) (node (node (lf 927828394321764490) (lf 8043699245025388494892) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12819292311) (lf 84671925010446) (lf 12819292311) (lf 12819292311)) (lf 2105567) (lf 3277173)) (node (node (lf 972878685320454280) (lf 9372026966613175435342) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8523341855) (lf 127554355527716) (lf 8523341855) (lf 8523341855)) (lf 138554908508340) (lf 837764093187670060)) (node (node (lf 270353) (lf 108862456250388) (lf 270353) (lf 270353)) (lf 120960239378572) (lf 3195139) (lf 9371900831738748370960))) (node (node (node (lf 92368641532036) (lf 7527046288075924013086) (lf 92368641532036) (lf 92368641532036)) (node (lf 104465417232526) (lf 141302814310504) (lf 104465417232526) (lf 104465417232526)) (lf 1794139) (lf 3211591)) (node (node (lf 114910844559497) (lf 7600977388355065577518) (lf 114910844559497) (lf 114910844559497)) (node (lf 8120639513) (lf 10066509844) (lf 8120639513) (lf 8120639513)) (lf 62129453998121) (lf 3416479)) (node (node (lf 102815008776339) (lf 141303753916449) (lf 102815008776339) (lf 102815008776339)) (node (lf 1564849) (lf 115462009143366) (lf 1564849) (lf 1564849)) (lf 1144050661371592886) (lf 963872580610506787)) (node (node (lf 94569275629700) (lf 88520753266710) (lf 94569275629700) (lf 94569275629700)) (lf 16174948559) (lf 3178765) (lf 8855193843688383250456))) (node (node (node (lf 42333143965709) (lf 8855364983772758523934) (lf 42333143965709) (lf 42333143965709)) (node (lf 16174686381) (lf 91268592222216) (lf 16174686381) (lf 16174686381)) (lf 16980353243) (lf 3277139)) (node (node (lf 1243039680132481045) (lf 1144014369366540342) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12819325083) (lf 91269531746326) (lf 12819325083) (lf 12819325083)) (lf 1639378441600868396) (lf 774702701744513048)) (node (node (lf 51129237069837) (lf 1157507577001721868) (lf 51129237069837) (lf 51129237069837)) (node (lf 680003) (lf 135254024044626) (lf 680003) (lf 680003)) (lf 9445854496202495295672) (lf 1135039055815114787)) (node (node (lf 57727112241161) (lf 1157560354500165658) (lf 57727112241161) (lf 57727112241161)) (lf 119861130453138) (lf 3211543) (lf 6862900449926877265948))) (node (node (node (lf 7527046286980775231620) (lf 927833887450136616) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416622757) (lf 84671790792716) (lf 12416622757) (lf 12416622757)) (lf 14967070935) (lf 3260771)) (node (node (lf 963857191877664914) (lf 1135039055815114824) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 16980091067) (lf 90170288537626) (lf 16980091067) (lf 16980091067)) (lf 132506789224625) (lf 810733698323603484)) (node (node (lf 34636696838159) (lf 1157509776159227918) (lf 34636696838159) (lf 34636696838159)) (lf 12101460473106039095304) (lf 2089087) (lf 8043483056850111528976)) (node (node (lf 97318121808009) (lf 17248600134) (lf 97318121808009) (lf 97318121808009)) (lf 65426781003799) (lf 3408159) (lf 8043555121041219354652)))) (node (node (node (node (lf 1351813) (lf 9298077833243826683932) (lf 1351813) (lf 1351813)) (node (lf 103365905588364) (lf 141300532625478) (lf 103365905588364) (lf 103365905588364)) (lf 8120901719) (lf 3424567)) (node (node (lf 1187857) (lf 9371864818334892130348) (lf 1187857) (lf 1187857)) (node (lf 16577388695) (lf 108861181181966) (lf 16577388695) (lf 16577388695)) (lf 2105565) (lf 3277175)) (node (node (lf 50029725442059) (lf 9150666042126304673878) (lf 50029725442059) (lf 50029725442059)) (node (lf 17114325179) (lf 135250937036836) (lf 17114325179) (lf 17114325179)) (lf 69827109511223) (lf 1080958476085461027)) (node (node (lf 1319057) (lf 141302814277652) (lf 1319057) (lf 1319057)) (lf 61028197556239) (lf 3260675) (lf 9298275985030361579536))) (node (node (node (lf 1006739467) (lf 8043564129339985739806) (lf 1006739467) (lf 1006739467)) (node (lf 3288719401) (lf 141303619682414) (lf 3288719401) (lf 3288719401)) (lf 14832853203) (lf 3342663)) (node (node (lf 7674638256168252833928) (lf 9298086850338686091310) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711622839) (lf 11140382740) (lf 16711622839) (lf 16711622839)) (lf 1621361843598065704) (lf 3359103)) (node (node (lf 120409073901723) (lf 141296371138568) (lf 120409073901723) (lf 120409073901723)) (node (lf 1548465) (lf 134153707094086) (lf 1548465) (lf 1548465)) (lf 66528440393785) (lf 136347495497763)) (node (node (lf 30239724216359) (lf 1157560354231730198) (lf 30239724216359) (lf 30239724216359)) (lf 16174948497) (lf 3408145) (lf 9371720692151699734552))) (node (node (node (lf 9887797121270329483274) (lf 9150566932148176764958) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12550856885) (lf 127552476479496) (lf 12550856885) (lf 12550856885)) (lf 14832803997) (lf 3424597)) (node (node (lf 47830836387863) (lf 8855355991966666555450) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094124085) (lf 127553416003606) (lf 4094124085) (lf 4094124085)) (lf 69826572574767) (lf 819738698689306648)) (node (node (lf 846764701413228684) (lf 17248124940) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1736836) (lf 135255500439656) (lf 1736836) (lf 1736836)) (lf 2089147) (lf 1144050653250650147)) (node (node (lf 89464347790445215167578120) (lf 17248321572) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 14564368595) (lf 3424537) (lf 7822131141761518780444))) (node (node (node (lf 43432789811215) (lf 9150512894450206359592) (lf 43432789811215) (lf 43432789811215)) (node (lf 16443154597) (lf 9395847180) (lf 16443154597) (lf 16443154597)) (lf 14967038159) (lf 3211625)) (node (node (lf 1253401) (lf 9298086866831360507980) (lf 1253401) (lf 1253401)) (node (lf 12684992669) (lf 115459056353306) (lf 12684992669) (lf 12684992669)) (lf 2007157) (lf 1134992876326117404)) (node (node (lf 86441664234464075638292494) (lf 10805690382) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 50033081278475) (lf 17114783935) (lf 8043492064049366286352)) (node (node (lf 128104447385737) (lf 17248698450) (lf 128104447385737) (lf 128104447385737)) (lf 119311441748119) (lf 3227941) (lf 6862972507520915324956)))) (node (node (node (node (lf 40134926016521) (lf 8855419025868775440412) (lf 40134926016521) (lf 40134926016521)) (node (lf 61026049777679) (lf 10805428298) (lf 61026049777679) (lf 61026049777679)) (lf 5973286937) (lf 3375425)) (node (node (lf 82209907356971112272592904) (lf 9371909854331165917228) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1515577) (lf 9530343438) (lf 1515577) (lf 1515577)) (lf 1777825) (lf 3449251)) (node (node (lf 10404368998033204142090) (lf 9298239996915272777818) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12819226783) (lf 127554489745446) (lf 12819226783) (lf 12819226783)) (lf 1684415537855774774) (lf 927837185984806947)) (node (node (lf 1315075283132653602) (lf 10805755926) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 999913480378695822) (lf 3350935) (lf 7526974227183351070744))) (node (node (node (lf 5033287691) (lf 9150422816960100646942) (lf 5033287691) (lf 5033287691)) (node (lf 3288670225) (lf 78074452492296) (lf 3288670225) (lf 3288670225)) (lf 14698569883) (lf 3195211)) (node (node (lf 1269907) (lf 9298276001523035996206) (lf 1269907) (lf 1269907)) (node (lf 12416524441) (lf 15570108436) (lf 12416524441) (lf 12416524441)) (lf 16108036264) (lf 3539327)) (node (node (lf 8043618172539944263818) (lf 88519813447688) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1515681) (lf 884810) (lf 1515681) (lf 1515681)) (lf 113643749955258445145505848) (lf 1144027563506122787)) (node (node (lf 100617059377319) (lf 891801247240732698) (lf 100617059377319) (lf 100617059377319)) (lf 1522266157712302146) (lf 3522833) (lf 9150666008041444212760))) (node (node (node (lf 112709673787525) (lf 9372026940224896368670) (lf 112709673787525) (lf 112709673787525)) (node (lf 102266796671122) (lf 135249057988616) (lf 102266796671122) (lf 102266796671122)) (lf 6376087639) (lf 3440993)) (node (node (lf 1252047979033116695) (lf 9150566947541339553850) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4094074909) (lf 135249997512726) (lf 4094074909) (lf 4094074909)) (lf 1648379043718479918) (lf 963853888912646168)) (node (node (lf 990895282853224588) (lf 1157552656979132428) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1468216364308684866) (lf 16375513198) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 2072701) (lf 7895891089861657165840)) (node (node (lf 101716168335525) (lf 11141128230) (lf 101716168335525) (lf 101716168335525)) (lf 16443449557) (lf 3244315) (lf 9150296715071022415900))) (node (node (node (lf 96216999387275) (lf 8855220876281263800364) (lf 96216999387275) (lf 96216999387275)) (node (lf 65424633159703) (lf 134149814779916) (lf 65424633159703) (lf 65424633159703)) (lf 17114587295) (lf 3162479)) (node (node (lf 48929945346057) (lf 9372026965513663807564) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228341815) (lf 134150754304026) (lf 4228341815) (lf 4228341815)) (lf 1675407238955171892) (lf 819741997224189982)) (node (node (lf 7010483411371519295630) (lf 945844441963970574) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 12175256454401242972170) (lf 1056893) (lf 7527046280379342618640)) (node (node (lf 8560081976655523119240) (lf 2105452) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 122609976631447) (lf 3211559) (lf 6863008536317934354460))))))
set_option maxRecDepth 524288 in
private def p20826 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1836345860c936f063460249618b0a16242c58925093a123c4db840f12c1305e2c4858707ba142260ac0b91827011400545d78d3e175a608c4a1068e0d1404280b4981b2414603cb9f1717123c1a38333017602fc0c045e39052112c06281530bc604024bac623065124161a380431209049624b8347067604940ad48ad802a301c5c5858b0b0a0d1c1a28333008601144ba822917ba22f442f80750f2a016c02c8897115a27fa603c5850b161e243e089a1180e25d400a800b0b0e249c2c48925092e0d1c19d8c0b119613ec6068999018a02fc607c15b105130363c489a10b0a162c3e08c0712ea00540058c0b0b12161c2854c0b8b16161424783470666096405f88cf0302035442f4c0981aa233a4bac043008a2e244ba4c07934216142c587890f82123c1a3833300e6061442f80d502c6233c6038b9f008a26f2603c58b0b0a125c1a3833b04b202fc465815b131203144144a35831a041405289c18bae1a7c2dc4789920602ec51a890301a6162c2c28347068a0d0419d83330016010c022878917ba20a442f890f0502233c5c4829313c10a0618385850b12162c49282a50b0e249c173844b0af62e242b282810d56185635c861492df161c2c2858b124e0b9c225834717ba217c0698589124a15ec4e5898702d22e242b289e90d560a4c2d588cf0c2a0a94140490f8b0a162c1a38bdd10be161c4938589124a127424b84f709f213ec48a88cb07c6243c07a829304ae23945c481131371243e2c2858b068e2f7442f84a1091e0f0c2018921073e0454487896f138a0e544e04a35893a0d1c1a0800d021d1e2624b834706761e22481c3470682127408546638cc605422edc6650bb5054e173815291a713ec46948718b16161443884ab146921c62c5858510e223c2358c4ad120516ee2eb869f0cbd16962d285ba8caf1ac432b4c05820a178c0a946938d521a4a601c1e1036110262c48585081124160228bdc8813102429448ad8b16161c2c28905115a249a51ac4b110f521c6256887092c3146448c48ad899222b2482c58b0b0a24124a2c58b0b12130c2c289250f8221ec47884b100422512482c4c5099622a247fc0d50a3226da44bc89706a916a62d485be912f0054357c3450d5e16142c389050b1623fc19d821b112e131c4ff490380362512357c6af00260d52473c3e3118f011440cc0c300151e26022815a8d5f16142c489030b1623fc35784ab11cd1abe60185850b12162c24b83470676057c40c84bd0b0a1abc4638c030b0e24142c588ff09420d1c1a281a5034e07dc44b80b712c21e22357c5890b0a240c2c3890509f61abc5cb8a348d5f16142c389050b1623fc1a2833b0d5d300e19d83450b0a162c47f8587120a28bc357c4c7042e225a334c669094d178e2f186af0ba930061a0833b09ee09ea4b0c145040e131c026807112c12ffe006800a97fb005c0054bfb802e2fe6008820497ef067413d4bf583ee06ba5f9c1a504252fc605d8ba897df01740054bed893a0d1c1a0810e91a70b842b448d18d5e1ab2358c69f0d61233e2c2858911a6162c46888cf09762fae25589fa97d30b4c05f826697cf0d3401f837c8c9f011c0a145978006193c342859697670b4c09c46078c0e2ecc1b04be588060da25f1c0c117c3011c00541a384da068a3f9c3150266060a3f5c7eb05ba0b643f947eb8fd60b944064bdf8b02105c22f848697bb0ccc247818297b704ac093800a97b3064c0ad4bd7890e15cc35b865a97ab064c094815a97a7064c176831106912f461e58440827f090c10b413d827e002409e44f58b1613d25e7c62106512f3627384de97970114033469d8b52199a2d1c5a30d39198e24385e30d5e197232ac6af0ca9169e2d38663090d1ade35c86b68b9f1aa42e745df8d2a177a5e4c2d1051a09825e3c2d1051a099a5e2c24b05e206941084bc3832a043424e8348820f06540834bc188b215b24f0c9dd13c20d225dfc98b131a0d22086c195021905fe0c8831502fd2ef6320864c8c7f2dd431f4bbb8d2a16d230cc6b90c312ee635785e28cf71a9c33d466b8cd6129a301c6030ba31a142e84bb7868a0cec00b8015043518d632c86348b3f167c3034bb58c0e0d8c5d9c59f0c6d2ec620180f4975f162c2c484ba975b00441aa4bab8b2e000a5d4c011001518be31786a90c95190634a86408b1b163400145fb8b3e17ea1dfc34f077d2e1e0018b870345048601c8147024203442eec5dd0b831a9c2e04ba78072051c09041bd833606f2328c6590ca119be33784a6974b129c1df866f8cde2e8e342864e8bff129c2ff86a90cd506f610f81bc974307340dd4b9f802a002a5cec14701a12e6e33784a68be71a9c2f945af8d4e16ba2c9c6950b252e66053804301212e5e2c4858704ee142a5becb7d0701191632c8644972b00545c1459586fe19042ca8b938b26000a5becb7d0c812e465bf863e971f16242c284010a512e361a684a68b2316442ff4b8993e62e244de459b894e19c42ccc59b0b32000a5c4c041069a066c25386710b3616645c44b8b8176002a5c4c19b00052e1e2f986a70b192e160068b838086002a5c0c3630c5e16462c8858f8b1e000a5bfc6a90c5d2df62ca8b7b8cda129a5bcc529052e10325bbc403079d247e26484cb123d2dd635485fe96e7066c4f04b7193f607344eb4b6f833606f21ddc34f0775) (ReplayFast.packedGroup 6 0x283a337c39514410d7e1a5835e8c630d2c1b184df0c7618c22cbc0410b2d19b61a58bb516dd18ee34a86828c73244c45a84d7121518862c485850052247425588ec8c0f0a4c07a45bf8b1616242c385be8bff0d2c5c045ef8cde0f022f6c5ff037517a643a8877095621ba2f1c6a90d01175633984a68b7f248c43c84b111dd16f626d84d9005116ee3368b8c8b6f162c2c28851109e135c41a45b591f623e4263888e8b57225c2c5858711ea168626a888d098e23da2c9c9050b16161c459884f121a01d43c6805b00b223d426588988a2314d450344ed82c601f400185930b69130e26f837d0c8a1a1a239c4730af111a61478267062a03b205ac3b704aa02d220bc58309d90fa62c382bd0a06152a0afc19302bd0dc606183ce81d303a415a82a486df1224246838e868f0abc21084870b760402152c427021502ae05581ef005d0a0630381ba82eb2ebc0ba41db855a076a108c421075609040c784ab003a02941b885bf0c5618ea0bcc6650b7905de12083ab014105d62c285870b1224a40148beb11e504a620180ee81cf19942f440e581ca2094407811b0fc503960728843022a238a072c1190226216a04ec3a106c900a62c58585092e0d1c19d81290052057c4144029825216142c584a1068e0d141a0833b066600a406980e5016e2f0c3ca87c1013a225c027893101f22532072c1290942125c070838f0d5d0386008809f87060d5204dc9c507122542014c12912ae00a42c2858b02520cec1a2809b043622a410489d6805316142c5809b005216843568587124e0b9c2258589124a15ec46985691802232a04dc09b001e0d5404ec1290942125c1c7409b813a16142c583470682127408787c1018a232c2508345025202dc3ca88f1128a026c0d2804d115102762c2858b11e216142c584a1068a0d1c09480b70f2a12741a0810f126e00743e0409b8b0a162c2508345068e04a405b8795093a0d04498801d021e1f02014c5850b16062c0948589124a12841a383450baa00a43e08421055e040c00c80b70f2a00744784029893a0d1c1a0810b0d3604a42c285890b1624942bd84a1068e0d140738919082e026c3ca80b701ca00a443d84c3055a257c4cb853f028e027204dc5850b12162c49280e71232026c465809f02ea0ab4070887a82eb16142c5809b1196039c48c85850b1615ec34d8589124a105c04f849d068e0d0419d810f01c205d4007828104f613dc2a04175868e0d0424e810f02b7025c01740e1868e0d0424e810f003216142c4858b124a105c32e85b70b0e249c225818b0af6009c47883a9090e2f7c0518469124201cc42f80e117ba04d400540e78b0a162c3108587124e0b9c0c58589124a15ec07380e910be233c1528307065216142c5809b119617bc0c581290b122494250849d068e0d141a0810f013e1e5401480b301ca130c039899712be051c0ba409f8252162c2c2823f047a21ec5e288a8813716142c58589124a026c20e88f0813716142c58589124a17540ad87c10552161c49384fb04d21a6c2db818b0af612741a383410a82043c00c8281013603943ca8177013e02920bbc58b0b0a0ea4478409f803204a42c58585068a0cec199823d047222a445e88f104220ea4601809f00e608a2072c02910e1026e1a383410b0a162c2c489250baa056c3e0849d02f2042c1548587124e13ec2bd869b0a7a18842f782e7031604a42508345028e027448c80e701d2217c467830702ea0ca4039809b06dd027632e85ef0b0e16142c589270896062c0948589124a15ec2508347068a146446780e510be11a4243817700e602741b7c0b30f2905e62c285890b1624941548587124e13ec2bd869b0a7a15042ea815b0f8209a40bc89988503009c43841798b0e162428883470682127408780190a26197431c85850b16249c225818b124a15ec24783dd132a23c443880290f2a0ea4243836f07d20d6c205891882b70aa40c58421018a0402094c5870b0a162c4938589124a012c3c487c1031a10841578281119622b42f188ad002a16142c58c0d10be1e243e0818d092e0d1c19d815b022201145ed88ff001623943558129060616ac49085ed08ca05e247fc5870b0a162c4938589124a0a0446584fb05c200542bd8045001604a449084450ac922b62c585850f121f04606885f01ae2464069828111960054456849d092e123c1a3833b1832103c061800b0086011460780c51312058c4b44281802a16142c58c0d10be22b42c489250f121f0415784210096161c493849d092e123c1a3833b175e306447f8b97121e002c0218045180a056c414844b05ce26dc06389150502034c06b80d51232233c20783c304ae1572140c5850b160cec24b8347002a1e243e088ad183223fc487800b008a056c41484f7181a217c14088cf0526095c4ce811311c9243e05d80c304b2302c4b088ce91ff00542c2858b181a217c3c487c111fe243c00580bb04b230244d9490f8b0a162c606885f092e0d1c19d8043008a261c0ad89cb02c620a44b789b291ff22b460c8baf002a16142c58c0d10be1e243e08587124e1624492849d092e0d1c19d84f9122a0f8c061800b172a01140ad8829121e271c089811511ca248412b83c3119e23fc48c49c7938e14d44e74c198b12161414a852a980b162c2c284a1068e0d141a08019040a02d443d801b0f29)) (q (ReplayFast.packedGroup 6 0x16fa0c5c4b1095627cc1a686630baa2e6c33485cb174619ec26882e50316112c4c6418b93e60d342558029083a12c42bd8663185a17545cd84a70082172c5d1864506f211ac0c5898d8ea20f441df89f707a2305c503898d09f60342331c4a90b160004385837f17f2190c1e88ba3077e27dc5b98c17183214420c5c18b185a0de401d83a30cc51d46250849706ae0d4c3a7c015071d16fe2c58355176e30d443344cd8b7e1d443a786690cf630dc2664c3986d62eb44a34c37870630d61aa8bfb868a0d045fd49e9971227a2619c1cd037121f62c485870b7e12bc255887c986309b40d04c2f872219b2616c34d0b2930ae13e8c2984d2098a434c58b0b0e21a425688a6984f127424780c30176103a612c38306a522b64568362984730644f24c21843e06e260fc03d0b3106a600381a904c9307646886268c732ebc4fd45bd8b7a162c2c485850c7122ee26a88ba97830d3c5e04c1b83362dea5fcc34506821fcc5fc8356981f103c1b34057806e015a2fac5f511832dd40dd45ad8b5a18da45cc39313dd16f62de858b0b12161445c84d5118114462888a0a981b0d141a0833b06662782605c1cf1275302615b854c816302cc05882510061301600b835498070bdc10b4c0186ce109425d484b849213ca40bc84b0226205a116c22d045e09140e24beb87be2f7e00a8356928b139c4a284d097bb10fc06083cc979f14d425941ab84b206aa5e2c0bb04c92f0e1c9837c93570fac1b149a9935626a41a44bc187de22a22d9c5b30c8d2ef62b288d1179d2ed61f783bc974309fc0dd4b9f887e03041e748cb840e232a5c6c24b042d257617882430691256e4ae895b06912e0627984bc96f309cc22e4b778856042a509c24f09e5273e2b184450c51272e1d78364938f078c0e149c584ee098a438c8710cb126de1f283689367093c0d7499d80262e0a4ccc3e506cd265e0618266932b100c1b34071875a0d4a036c071000a01b24c4c3cd07960fcc21d4987856e152a4b7c0c304c9027e1ca809e92d30f741ab4961885e0f941e7492992520f3221dc437087612924a8c01506a9251633d8668926f0f741e58929800e0d62493c63511ed16ee1be86410b7524961d984f292430ebc279491d977a0efa48cc8e30ab9245627384b49227079c0e1490f8276064c0aa84a4920b0f4c1de485f886a217a47fc35907a20efa47dc1cb033d23e6008835691ef0e4c1b148f58ba20372479cb9107011a2e345869891e30e0c1e8835891df00541ab83550846114c25248ed897e12ec475c2c111cb10942a548e3885e0f02469c3d106ad1e3617a878c919f0dac1b048cb839206ba45ec53509f922d634584a691670e541be8b9106c522b631783bc915303e406e85d117551176166826484f309e40ef81b085f7117417d815e911b07740e1438d871a0d6202bc09900ad21ee1ca85fe90ef07440cf487187ca0e441b4486f886a0d941b3839107ca217e1c08bbd0cb1216e0e481c290a319442fc484f87220d92421c293038d20a605d829304cd20961498be8901f19c426946a9808a2e7a353c2eb042d1a7e13b868c8c27184c2ce4695802e0d62347c34f00051a3616980bf04c91a2e32883bc8d0b005c0d9409f813e0df233ec38906f919de0098c148ccb02ec133461b8c36121a32cc435078118ae1ca836289870d342614347831a0d1a234c0bb08d11876008802e82a7062c0a945418b02150229fc5810a7d05460c581508ae715f42b945758afa15d229ec5810a79067e0cc819e86c30d2c1b041a183320682052c18f014902860c780a0820b06340824101831a0402081c18d020515962bf85648ad315fc2b445678afe159a1bec34d06f90dfe1a6837e86f70d341bd4379869a0de21c0c34d0701186e315861a8bd718ac2f545f18cca17c2001c61d0005172e30e85ca8b6718742d945ad8c3a16b22e9c6590ba5172632c85c88b6319642d846138d16184a307c68b0c1d185e34f86168ceb1a1434745e18d0a17822e3c6850b8d19c634a867c8ccf1aa433b46618d4e1a3232fc6a70ce9129e33884a6890f199c243465d8cc2121a32dc65f090d189e32e84868c4b196c24343298c4e0ca22cec6250651000e2ce8002877b0d3c1de43c1869e0f020bdc18902f5028e0c780a28377066c0dd41b9833606e21b1c34b06c511ce2c28472854b065415247f3802e0d5a09fc2eb027d02ae00780aa82ef063c0bb47c1801e300a0d1c19903451e560c887f28f1b161c5e040b7832e02da058c197016102ce0cb80b282b3064c0ac41578326055a0aec19302b906160c88184830306440c044f38b1613ca278c58b09e1043e0ca810e82130654084410b832a042a2b6c5870ad9153e2c4854e8af316142bc454d8b1215322a5c5890a9515262c485488d3b02f45bb41838322060a05ac197016903a60ca80e88c470ca4311860b8d3e182a314c329090e1a74314461f8c3e0ca23c4c3290c5618a235cc0b902fa193a118c19b174108b6116832f04611abe10f839909d9184635c86108d3716242c2849d091e1a6a356c3f106c51a6e5bc852a89db00f42764697942e139c50946838a6a14722f4c58b0bd21a0c25884ad11d11a0e2c58589121612bc475463386960d8c28e86330d031a1434b45e98b1616242f446738d02282a337c6730cde285a340c9f707d627ba339c3970732) (ReplayFast.packedGroup 6 0x5bc0b882110ac20b9c225815101ce2ee419484eb0c4d15863fa80630ee108460b8816f13e600fc21082af031a128424b89ff0f060e3c02585e902ea00a41a685850af609041d5821100ee0df432385610c520b9c37c80028ac3112c4094173809620cc03187790422211a02ec06106a2128424b89ff0f060e3c025802902ea131c2c2805d10661f8c03182e708961de40a881770b4a179a02ec421055e0634250849713fe1e0c1c78015009600a40ba89f3069a16142bd80d501ae1e1402e80630bca09041d581770b7216942d181730a7a144c28f86811736002c613874882e7158c2b0859d02e619722f2c421055e128424b89ff0f060e3c00a804b02ea27cc0fe834d0b0a1b1c3c8877105ce112c0058151184e17942898b8f0b4614f43da84f911691e16250849713fe1e0c1c78015009600a40ba84c70b0a12743fa889f05ce112c0a885e701ce169435a81770aca1e1427b84f900b6227400583c507c50186250849713fe1e0c1c7804b005205d4263858500ca01843db87850422222a1a8c9ff0052219c60b83510c7214d42738a3686a307f45c783b913fe2ebc0148a3109ce0d42433c7b513e6010443781fc8f6b27fc5d78029144e139c51447838bd2225a2dac58b0b0e16d444788a3098a22822dac2070b16161c48f85b48bdb066c2f6477b802e06ba3a6ca2f13e60e245ca895e83fb07f431c428183360fc413f82808d37238408988228cdf19bc47e4697822a20ba2dac58b0b0e16d231ec67b0c7919fe5ec806c8ce70a4c076466f8b12161c48084c71125198e02083808c43254c0e889308c3b168c32d460797aa002a2f7c1750b16161c45d88b68bd300a426281748b7f139c0e48bce8b5702ec30344c387de17ba205c4c9098e2362204c4a10706123c1d0858b007e18e4273898c874b128424b83450676085c1c78957071216ac501436d872e280a1a8ca39171e28a2184c38312a108e61c4895683fb1284247839d13e627fc01281fc824b04945ca41fd93de162c50184e7072623a20c5c94f129a22a44984025847212840c5848f03fa0e740618025092e0d141998a0f14420dac2de894106a216fa11cc18b0942123c0fe839d018600942c585890612242c1b68a1706d608e21b6c5890b1622e448543098942062c24781fd073a030c01284a9092e0d14199869706d608e42f4830909ce16f461c894706a308bc5c2838e8613161c2c489110942125c5198949098e30d45d4889b00ba0e3a11cc4a1092e19bc1c9898312922e54008838f06a907f6247818b093a1a6c20580250b161624250839d0ce618844848917036f1354501418f8b121614295418b940627cc4ff80250b12162c273874b109e0d340c58b7b0cd618ec3338bcd096608740e481c3181a0724254849d06822dc46058a0b001e00c4204810a8317162c2c4834506820cec19984e7109e1d2c3a68b7b0cd618ec333869306ce2f3425983e5043a072428e81c3036e2782012c18f004a0d440c5842f0b0e16142ae89f303fa2e3c1698b89137210d44f241fd85a62e244f58b970a6a27a20c7c35106ca12ac01284a9068a0d040fe84b10b160cec109886710fa0b9446480290942123c19983a1045621ac1868235031e029c30e418f925a062c43e8445095600a423184b1083a162c2bd893b06da18a45f682af0f5d00961a884ab0052062c231841d096212a42c5857b0942123c1a2834106760d940128239040a084c43e81c310ce111460888c90ef6012c0c783a9047a121c2d480a100e60e8211cc35106ca128424783a113e6161c0c5842f0b0a157411c835106ca022c0128c11043a0e4425584a1092e27fc50184df180a005c33f8383071e19ec26184d10082081c4de8bdb00cd08e61a883650942123c1d0801706a2071c1b3818b085e161c2c2855d183202061a2833b184e095c00581b3004f010c10b4025804e12ac1a883670cc60d940c5841d0942123c18481c3004a00b404080a70741020619d8345042600a4231858b0b0e15ec2508497071e232405988a710fe1ed44488081088a0c340c683a50016169c61386bd0a2615ca012c33b068a084c0148463083a162c2c3857b092e0034012815f11921e0c453887f0f6a1fc40c783a90472111418682af05ce18a2184c4ab09620d441b3866306760d1410980270052062c231841d0b16161c2bd84a1092e2264006838f1192229c43387b5112211140df818d074a169c44286bd0612145c2b94899804e0d441b284a1091e00b404283a0804f0d441b38365113207140e380271832309c43a800a919327fc4eb820912ad22661a880e906cd057624b833b0086011c0ae48758942123c04583a08cc713340f080e903890d460c5842f0b12161c2c286630aba14ac1a882570a150d4624e849706a20f8c3a84351831610bc4ff8a0706a221ce06183cc86a3198c2c285890a520f144f784a1091e16140c58663073a162429483e5096212ac25489f30b16161c1a2833b06a221cc1b9890d10ea13ec26588c917e62262439c58b186a21ca1a8c4a1092e0e0c1c78351120e00d400549078b1622cc4838393131b1cec2dd4907972a260a331c9ef095600a450585150a6a1284247839d0b1612744f98a03140e0e4c60b840b120d16fe5d68940899b003c0f08030831727fc25584a90b16161c26684b1095612a40c583830996))) (q (q (ReplayFast.packedGroup 6 0x2e2403080839086279a030c0490666123c1a2822f09420e844ff81270b2625e202ec059025e25e44f989ff0312280a02cc0bb005326844ff858b0b12161c1a2833b01a6017401480830142246c49184c91156085c109801300b2002c05f818a80b3017405085890b0e01844308345067627fc014858b1246132445582170666010c02c817b045e1e5c4c18075117d018606985870b1201740508345067627fc014858b1246132403088aa814300a41c18bad01a6017401489ff093a0d0408680a1127606342c4805d0106162c01489ff098a245c1a2833b0996229410b8213002627cc1c38389070a17a42bd80f901fe04b442e846d061e04942d384870a261af42f58c270aea054c005817b02ba209a096c0d30b1201742c5802913fe13141a2833b09962294030c061042d0496236830f17ad02862c585890b0e1efc26287c28107020c1f789f713fe00a40fe83e506d201742c485870942123c1a2833b0742049426284c9014222aa092c9ff005201742c585890b0e0d1419d892309962294050c0c3172a085a041c3e500520e0c02e80d313fe07f42c58589093a0d04041841907ce02845c78baf175a280c518810d09ce1efa050c1251459020e1f2812d03fa0da44ff80290bd2119c4f9838707120e1402e85890b0e15ec250848f0b4e197435e85a50ae60c9c187830d074201cc0508083098a22fc04287968107162c2c4885d01061e4a096c92f024b16242c285288053280c4ff802909ce18e2014c4a1092e05cc096838f02f62e540698013005204940c5c5890b0e161424e8497091e062c220840f0aba0974295418b801220620bdc05d0942123c1a28333074208bc2de402980521624069812d0942125c0b9838f00c2162c02e885d061e11b400989ff13e6127424783410222231c08587bf01ae245c20785130ae61af42f8817b00e606261cb840882e73014096c0d300ba05cc0fe85890b0a1274247836706ca1d440c583c5081e14ac05f85870b0a04b40c4418b8942123c5ca83a0831309742ae417393fe162c2c484a1092e0d1419d838f043619ba02ec0d30942127424b8345068201745d78bb7002a004400b816f02160e3c05b81731192162c3d8877f11221ac4432417380ba00540b9416f975e2fea092c36703f9017602e800b103202fc092412b8fb203543d041258b12161c2c28497091e11042ae825d04b6063c2858baf0a2227ea073c48f088205bc2da4081878e0d6202ec12501ce0174069812b0102062421782d302790626069805d01ce04940958081068a0cec10b84a1092e0e3c01a89f313fe16d421f817306fe190c5d188ff13ed05d6250848f074225e44ff89f306da0e920b9c9ff047227ca040c3450676085c2508497071e27fc4f98081137a08e40b8c58b0b0e05c40b9840b11ad05ce2c58587102e131c4248113102905c644387ed022620ba040c04917120d1419d82170942125c1c78035001227fc199855b0b6a05c41f28081045621d460c89bd068a0cec10b84a1092e0e3c4f9818902e60dcc389817483130d1419d82170942125c1c789ff13e6162c2c38a030312132c2648373121906262c585870b42212408a881481030d1419d821713fe128424b838f0b6a07f44f989bd010210d45c78c2281030d1419d821713fe128424b838f0b6a27cc1a0833312ae27841c481c702e6020446441758942125c1c789ff13e60d341c48965175a145c0c541738d2e1fb20b8c3450676085c4ff84a1092e0e3c2da89f3079e05be4fb8435137905463e38831023220b2095c12b140504b624b848f07861102095c043068a0ccc11784a1091e0e8402280e7024e16dc4bc81631379049e4f9839712f1049624b833b024a049c0968bd8824f161c2c28497067615740958bd8824b161c2c281250aba002c24b833b024e2f62092c4970676181a073c0e701a6123c1998181030a011c5d7812500162e545db8bfb002e23240978587112a21a43a64131814e00b2073c0d3091e0ccc0c08185008e27fc2c580e705ca0b9c5c5800b026204bc5db87ed098a1fc2073c0d3091e0ccc0c08185008e12741a080e71716002c098810b0b1612841a28baf176e00540088bfb002e02dc46487e50ece1fc4358879a8263034c2478333030a125c19d8b9502bd04be2508497172a0e3a073c0e7002e034c2478333030206140238b8b001504962c38585025d039e069848f0666060409284a1092e0e3c225811100ba27fc4f983450676086c09885650d561ad430c80e702a20e2416988c9110e0c1416441318b160d0419d84f709f609ec098888309962312098c4c5098e2202092c0d300c3123c1998181030a011c603405d81a6123c1998175120601740c2818100c20b9c0b740618942125c4ff8783071e00540148175098e161c2c2812500ca0184097c131025e1572092c585024a1fd20b7c4a1092e27fc3c1838f022201cc00a804b02ea00a40fe8145089605442f380e70b4a1ad40bb856509ee13e40b78063010626dc3c2416f8b0a127424b88e70f1d01865f787f480bb128424b89ff0f060e3c025802902ea131c2c2857b06a2018402e87ad0f4a1edc0c482e70896054403185e701ce2ee43b185a50d6a09041d581770aca05bc0b883290a76189a02ec06106a2128424b89ff0f060e3c025802902ea131c2c2857b031a0abc210805d02e6) (ReplayFast.packedGroup 6 0x148c24f83e90ab9148e24883310a4615e227ac23d0226064427a830105fe20dc41d86a5837e0d0c198822a8baf128c1a184f289eb08f4089819703221ddc251834309ea09042c0c4f310a913d611e81130606065c0c8877705b6190c0c389750652175c0bc8845075300741d4810509b7051c05243038322160c2c088550c72215a11ec643032e06440c38193067212643ed876f060608f4411856d09b6140c28087fd103a0b5c15380c9083624ac27587e90c72207c12089750bae1ac408244eb803608fc275810489b7064c1a184a3047a208c3218821055e108426d84f5103e14fe50089f909ce27f226dc1931042160424c83390ada13dc0c887db0606065c3b7818709460d0c254854109e61a9440f82410f120b6416b87ef0ffa2fcc25e423d8322064c3ed8303032e1dbc32184a305ba136c41086b9095214fc11e82410fde284c40f453f8abe157421082af0afe12440c383310f121a9429f46b98abe0abc210855d0afe064c0cb876f0922061c2518343066213d440f82410f121a9435c853f8a7e144c2bc46b983260d0c25184f5103e12ac40845278186099c293837089b7157c26d855c8d63007440844db89220cc42bc819103261f6c32181950a46148440080f309b51aae0c88193107e045440540618322064c03046978322064c0ca879d022a1e9a339c177028e0402337c11308962162321c191032606543d581130f4518762c082af0842187429f463989460d0c25c84f480c30184420462d87d62412228c45117b10b2e05f82cb04c918862ef811e8c370aec215810e8c0f03ac23d818080cb019420445f1857a14142a745ef807a000a2f5c3df07c202822f4c19b0005179e020885e8bcb00fc1a6839716f916f632383808b6f09dc287438d802a0e321a0c31103660d040d845b587ae0d5a2d0c2d10522265a2cec28904e209822c9cb7b0c762f32294c34f17490de621785290a7613c401a8193032e005403380690706064419c8343042627c4047839106f2190c5d183bf0b170f443f94589817e2eca2c3c209033d161613b81b08af7024c4bb456387d60fb44da4561832e064404745298a5214ee4f8803f12ed14a628d84f113ea03045ca41298322065405e81288a3727c402089ba8a23150c28544f192aa00ec4f844eb8bae25d2271c25701d9136e06a899e882b00544aa408587620212158c2b9056102e6023817d0d7202e409c821988a2057a10ac77501aa1d7a081c215066e0862051c2af0842040c4e080a2882310542458410830711fc0c2417f8186138c133817f062a060c1ff84da89c7030c18d833b0306136e23a83ce89b3071c0e2826304ce0c4c12282b904ea026a26ac5310a560fe42a7420f841a083c04d44c9863a11e429385788903120460284530fe512d61f683bc85630ac40e242998532071a252c3af09e112860e283190562009224ec6150c11069e0d381c2868b1b0c1a2870a892f0dac07c86da856f078c15b81c4810b091c04280b2891f123c24b872109b61cea24bc4d709aa1c7a247c73f0ea61364392448588521fca241c3050c360b1a240c4770fe6108c050443b89ce1342216c2e90135102e60e85648813116c0af405587060152201c45702bd017602e88bc87cf003c0f981b0878f108c20943c58c5a197c48a43a588a602821c3c1af05e206c21c2c1e303890dce2958531084a153a1b6c72b0e8e146c3ab435185f2026a0e9c62303a50d261cb8380868b006c371434185660cca19dc31b01d611ec0c2433384960bac04d42e583c61302164c33f032e06440c9833906860cc40ca81990592002417282a9177e274c4cf8281127203e436086c90d960ccc4dd8047008a25dc04c89548667051c0b18955008625da186c163028e1baa172c19b13b90b260cd82c9017e030c05d89dd09220cfc0c88193067212641a18331032a06645df89d31376267c140893901f21b24365811508821b82164c19917fa274a140c197032a003c14042a983220654339428183c200aa12ac1c9006508e60cb8191032a1ef43af80770f5108461a5828083fb092427a41b7862a11d409b8180831f0d345be418d96ea2dfc1b085190375062e13b8260831314944c3417b884a15320bac4230786103a0b9c481090612141828bbc82e30aa427d853c82df095405b415d885a042a0a9c44d08a60f32097c1eb05160712012c02512b904b601288ee824f0094487410d804a262207fc0250875039e0128bd281430094252409b804a0d22041c51b09c5018608a880c80bb19443484059896a232c268402983c20712012c029004a128424b874e804b00a400a83450676085c014802513e6255c01d8059002e232202cc9ff0b162244388878313e606dc2dd402593fe27cc2c5858707122ebc5d68bb7002e05bc4af8621004a218c26584c910f100a602e802900b227fc4f98497091e0d141a0833b0666002c0308043008e085c041838901362eb4050844112b610d42da40a183fa12741a0840317ca022408780ee810707f402c800b00c2011c1a2833b0086085c0ae89ff00ba00a40418be50d3a02242ad81711379020e02c800b00c2011c1a2833b0086085c4ff805d13e6125c073406180b2002c02e802913fe1284247834506660e8411780a117120184041878309ae135445784c50bdd028660a817480c300a41a28333045e)) (q (ReplayFast.packedGroup 6 0x1ac22d8bd888330104547440b85e2084a1f4c2bd0a9d0ec60c9819700cd0eae1748996875307240d043478ce217da194c63706c10c9e0f681c4864b0c4418142ed85da2f62185c85b03410c1607c88f486070c4c0e341e983d2071215ac2b502150bfe1cf847108ee0dc2170c0c305c10b8e21a837e85c30a5413142df83da00c216ec29302290b5e14a80bf04c50b0e0618262855f0fcc1b342ab87d6086a154c5f903410a9e15186530cb10a8e0208002848309f408a423f886a01042ca423d8306175204fc03f013d086e1a788b48403010443741ff807e21ea093c045024d076e0cc8b9a831b06642cc4189807e22ca0c3c3ad06a9060e1a585e882630034098417986961ab20bbc201067a07fa0bac46f02e905ce05d82a881cb02ec07241718636181a032c2f700c905be21485f082db0c8c0c1416b884a06220b4c3b702dd059606183ca82bb0b0c0ae4151831a12da0a7c2bf021505361d880b28293001c1ab41258732087c33641158176098a082c3d30a5104061f8836081cb0a5c13140a5973a17042c640a38a8612ea030c191032604f44dd80a303260404030811b032e064408c87650bae1f741d582410b0606543cc8339093204542b687e1088a0b7405280e5060a04140c8819503261e6424f81870c4a18a435b82a3055e15cc3e687df0a26261a052c1930202018408d8191023204943e58499067215b43f082dd088a028c0cb87650bae1f741d582410b0606543cc818709460d0c0a486270cba23442d28567098a131c3e98151071e084c02581a5014a006c3e2412580c20644080811b0232064c24c83390ada1f8416e84450146065c3b285d70fba0eac1208583032a1e64248818706620a9c09285790a26052432d86290b460bfc0b887cd0a461f7a0a4c193032206543cc841908421f640ed87de824b126419c856d0ab9045605181930202018408d8197032204643b285d70fba0eac1208583032a1e640c384f7022a1f8422282dd0aca1ad42d3841b083210843eb87d90fbe14140ed87cb01ca0a9c0b9411589ee028c0c9810100c2046c0cb819102321d942eb87dd0756160c0ca8799030e045428185070fbe1f5c15784210886196c2d18541095214fa08ac4990672028c0c9810100c2046c0cb819102321d942eb87dd0482160c0ca8799030e128c1a183310f960b5c153855101ca0c14194878902f21afc2ba84d70f9208bc039817700960e3c10b87d300a20542051c10100c2046c0c9819102321244198845f08c610cc21884610fb2039405187d4820b107c3e840618322018408081930f9e045c38082c90b35028e2bc849109460e742008a1a80c3040434b81970322061c0c9833909320454232876b00c203942be85d710120eac051856d09ee041435585010a06200c3fd84430836032431389910caa10d41ea41058326040408a85d7101214fc29984ba81471574030c19302020454251834300c213cc40440618146040408a849103260cc42bc8513020a1aac03084450aa22032030c1010d2e10841578197032604543b583ab0482160c0518465030e0ce424c83430c3a18a42d384ad0d461f9c29e84f70ada01843f582e117e61fea082c491066215e40cb8193022a1dac1d582410b06119434b833f0322061c19c84990686065429181db0ffe03cc40280d5054626b420c89af09ce26a42a1856d1362273c03040a3832e064c08081150ed61a5c0c88327061e05a40b2830b060e03943fb87ff0bae148c40486ab0756028c00d86a50fcd040608284a30686040427988dc8203065408287bb024a237c21082af047a064c40381970f0e064441e818706720d0c12083ab02da1a6c0a7810105be0b8c0a4814d1186222451a801b17e621b20a7c191107a064c187855101c904060b583ab048218a4194814b029e05e42ed817702c604020b5c24102d505b61208421055e0b9c10d816b82da05ac0b3832902f2176c339421b85ce112c1d5824108420abc314848702d205942d48177028e0d1a092c23d020a06543dd8193100e065c3c38191107a127c19f81870672126411f821b05560a8c153886d119a230c31c852311ba03941d5846d060615b42a5869b0a262354225841f02490c0e0ca87bb0326201c0c8883d030e13dc282850311b61a6c224841b081508f60828191107a064c2be857f01ca154434d421b820a0c0c11f821b032a1eec0c98807032e1e1c0c38329047a2352181c191107a064c187830701ca148c466423f832604144038191107a0ce424c82df05ce230c358869a847b176c0bc841f0751086e0cb8787047e0904436863911b904160c88643047a044c082841f1089076e24883310a4215e2082c191047a044c0cb877705b6190c19f818703260ce4181882b003608fc155832501ca175c42a858307560fa417f883b0a46215c2568105146a029406285b91072168c305854103b613dc5fb4105855608fc00d819103260ce41a1804b009a051c0a88105043617640ce860d03b50fa6155823f00360ca4275817909b50c9632182ab032e06440898777047e006c16d818709460d0c2be830509d60ca40a38179014a0eac2c04303832208f408981970eee190c0c381930672126418184f5064a0a8c15782a71076215c41c863910aa0eac29180e507d2144c292885308ce15cc35e85a70cde1ac6281856c87d3) (q (ReplayFast.packedGroup 6 0x74e14982a881fb06640148b110b7a2c3c119832f03322c5c4ea89d10532097c16485db0526095c56680fd038600941248247162611cc27387310ea61d2c38b870b068a15c429c82d903a503f6119819913aa27440cd824504a6092c0f28a4d01fa14e42be80f90d9e1b8c36982230db103f60cd86e50e661c8c3a5871b01fa088e18084e705b2184c11142a985320b244cb82a9038d1d8e04d85db838a09140e345bd833216f4584884f0bb518ce29a87048bb706644b78b1703322c3c2aa850b16222c4c58a84e70a6a1cf4252874a8b7b066416e8acd162e2c3c1f885bd03322c4c1c98b0a8b7b0b0c13e81990c6614d458a83dd0a1911ce2bc847308f20dc214cc28505860ae40e2425f84be0a1415d82c284bf030c2a4810f018615240858293132e0b74174825f0592079414c809a8a93109c21583ca856b10ac15a444983322c2458b8acd162a2c3c1f8841f8a6a1d1a12fc1c505262ddc0748164805306640cd8b1d161a097c13782730a920784007802b00520b2414682930136107c12381c28057003c0f0827304de0b2401580290892070a2a4c199161a097c55e827304ee09bc0cd8b1d059229542ed8ad5020e03e42de81dd03c6026c2a4828d0e421d7e19081c68e4314ac3618707884a0fa22deca5503322c3412f8abd0bb62b5407c826f020e09cc13b819b163a0b24383828d052a026c2a481c30e4216f42248a9b00261b0404c8a788e0f066c0e28b1c8bb7066c58e8293038a02ec0cd8b1d05260664586825f04e609bc16481dd013611a4133810f062a109c07a425f83322c340cd8b1d0bb6077c0f082dd15aa2af412f8a55020e03e436a429986260a6213cc0d50e0d097e13c826903322c340cd8b1d157a1d7c0f181df03c2295412f8ad5020e03e400b81b30a920a543b14549968e2d345a785490a6a1b9212fc199161a066c58e875f03be09a416480d30526097c0e383130ecf0ccc342475f84d2176e0cc8701161909e60cc8b0d002e0664586819b163a09a43e08a5505ba2b5455e80f905921d7c0d88279094206cc0ee81070dba0f7c3b1828d052a30242ed47638592098418183328d5f0b24357475f87a206643f98b0c84bf066c4b78b1d15aa1314149825e816f094405b475786321d4618982668e9f301413d474d8d7a03c40c044498632112239fc3110539177624482ec823f177408f434184ee0d0239dc24b18051cb612681ae88af0934015421985e6100a0afc15f0432115c43943db87b60f32108c1cf06d60842392c34f0b311c86112888c8e3f0a5426c45d9858625bc0d881b3050e0a3c19941f9818622a45d5827d0b8e176413140af815e07e40194713826e05fa388c1630e0f1bfc38285170e0d1c0600b81b08df3001c0d946e1875e212a363c26f05120b0a28cc2770359145614b853086db0db428a85190e591b0e14a85308d7f0d9420846bd817e02ec0c04139817e04e435cc31b04cd11f6046847d01211ade22b8bd88d6b0a4c0e041d38332066c0e946b18dbe1ca406a87028d5f098c1a0c34104c91ab618c824901351aae08780ec8d4b0f741e543a586ae0d5421183a48b23066c01b85908cbb004c32e46a3869a1752281c03f0a051a6e1a684a688c7066c23145a3869616622cac5a30b291a3e0cd868e883300fc20c4697802200b2345c42f028519ce1b2836703da11dc2608425081d19be0fb800f036119b605d8ae08cc702ec572461d81762b420dccb750c3a06e21d4c269075119760d881b303be083a32dc29b044e071a321c3b30c851956260864384a613ca31cc3eb077907ce13b8585036607cc10782d10522062a317c4350cc518a601d8a6e8c4f10d4329864710e2198a312c19b159d18760e484be8c170c8c2bc45918b2206f2303c0f901b917de0f181ae8beb010401e8aaa885b10d448e82e285530c4c216419f8552067a2f8c0bb15d117a60618b3a8ba300f40b180df1755048e01e816302462eaa2d4c0bb0b51037e2e880de8bc300fc549405989ce01622edc3510a15176607c8269019d175e00381e3038a09640d845bd963a27d4250c9c703c606c425081ae8b730ac401245b1807e2a6a15ec50f0a120af40bd4597833207342cb45a9817e2b2a268c0c309a101f610f807c8b2b165458245a781f2033a2d2c0411685168e0208b3e8b2f1644610459580822bea270c56f09c1160e01c8a668b0302fc579457f817e2ac22bec1991569048e2f081228aeb1a2c341456787de086a1fcc3f906cd0b8e02082e28a03165c280453f87a60efa29ec041072a0f142de452381762b4a281c39511e618aa1bbc3ed0696129c31a865106c60f041bb859a8a030fb432c44f58c8e2f0a275c5b10bf1136e1f68ad289a302ec575446182c61182262c0bb15a911f623e8180814b00e40cc826d014912b605d80bf1591121e10481a2886310c431784b488db0f4c25a4467964208245394465817e2bda231c34b0d5d11861f880de88bf072c0adc5f5034101ee03d81c902b511161c8844488b70d2c60f43c5869617ba102c1c3038e0acc102435f839a30c21a3c3c506bd0aa61a384d0831b063415442a787da0d2c1534131814e001c098814f829e00ba224c2470135111610e8b9886c70fb41b1444381762aba219c11701a10eee05d8acc854710d41518653077510c61f68360883f00bc083406780ce) (ReplayFast.packedGroup 6 0x21c132826f0156022407e81f7006204d62a4810a823f00a416480ff06e103f60cd808503322c1c0148087156e02ac3128a4f01f2030c132826f020e03f458c808904ce09f413480010db60d5c60283d10706169c2e185c50b9e190406e835d06fa2c6a07ec08503360664075cb0705920d9c1b28481075a3012044c19b03320222055c0850336066458380170156066c0cc8085160e00a4061808704ca09bc1398267051e27840f8829704ee06bc126824f01d6239425e40eb879603bc017861a8157066c0cc8085160e00a4061808704ca09bc1398267051e27840f88ab704d20b24000816101d60dc41e5842f07a202ac00581af026a083c5788a73173a051c08f40ab833606640428089802e2c1a043c19b0332021458380290156189407e813703ae0ffc0a582c304de09cc110831513c207c400b819b0332021458380290186002c0d78795010e0224127848f164508860cd808503322c1c014814b058609bc09b80fd04ee239411081f7098108860cd808503322c1c014814b058609bc0558625026e0fdc06186aa829702140cd80ab0c4a066458382c9050e0a3c1104137833602140cc8b07059202ac312802901ea005c2ec40f58052030c1e583d106e210bc162819b010a09a412b8ab701ea11d4389813715e204845398b85062a186c3a640fd810a02ac3128029080a03f2055c029029602ac1f28371046615642984233829600a40cd8199010a2c1c36382c90522088612b81d5802e1c0419981b2829700a406180ab07ca0f2c1b8819b033202145838b270ab20754137827704ae08841b640ab833606640428b070052030c055851303aa09bc13b825702960dc41e5855908aa0886214854a8297066c0428199160e075455b825704e609dc137851301a612a401482c911ca0a940eb820b01f2293c11081f701360bf4167831506262bc4388814a8443066c0cc8b07001e2fd40f8845684171b5c37285170dd1075e18b847283ab144c069819b03320214583802905860c4414e8185867a0cd415981b1035a004c10b40ab833606640428b0700522c9c36380ab0522095c0c285250336066458382c90ece13020e9c0f90db9061607e8028815700a405580fd8ab60dc2055c19b010a2c9c05580af8aae14aa055c085033600a40cc8b07164e1b1c16182730952034c15280fd03ae27841fe83f5156e09dc59282690a6614840578185036e21cc1e884fd0d2217242d380ab149d02be042819b005206645838b270d8e0b0c13989e104662adc25480af149e03e436686e90d961b5c15081d5061e074a057c085033606645838029058609cc4f080c3059202bc05081531759075e0cd808503322adc17e82cf062a0c4c578814b02c61b2c37f86fd0df603e407d823703ae074e24e82828297066c0428af103322c1c01482c3156e09cc0618a93029603e45278b8514e6055c0a386f101aa1baa0a5c19903361b3436986d7046e0a840ea82210c22182207ec19b010a0664583802905862adc13986c709520b240f881f7034a026c52782fd062e0b3c18a831301f214ac57886cf0da61ba436584b9046a058c36d86e304420e9c26b86110d12105a042c02905920a6407e808503ce052c04d828d05520b0a0a5c199010a078c0a58b0903ce074c56681ed149a0a6412f83ab162e0fc4105823b12de0b0c073857d019703e436f86c90daa108c06586dc8477066417a82750afa2c5407c86df0dce109421186e509f21b72105c199010a078c0f381d3159a07b4526857d01f208ec061845c829702140f381e305320b24105809b029615f2105c28d064a265a0a5c199010a078c0f381d3159a07b452680f9055e0a6412f82d5075608ec4b782c305961b5407382ef05d606fc57786c90dce1b3c3698147029608d4105860f0d66092427b850b0ad212e426386e28493066458a854b09f61b9211dc19907562c5c16a89d513a20a6412f82e905e209d415486d90d9e2c542a581bf0dca1b4c29b82350602187c30c82c6810b12a414c825f01860b240cc82d9068a27444ea824901360b540e98acd07562c5c26582af038615b45488b1308e602142be80f908ba0bc413a854b047502160618199149a0d945c28085006508ee0cc819b0d9a1b3c37286e9055a08ec2b8862303a915b60e182d9049201cc117401f8d82007c36d44cb868a066458484cb03850eae14a83ab05c1074e0e982dc899708741a28199162607141498295159a2c5c1f88b0b097e0e4c2728630849309240e142d9851a0b644cb434585320b240e181c509420c640098249013609cc4b7813f0359092612484be81fb00a407e834503ba132c12181c28a730dc4439842308ee104a265c34503ba1dea22ac7470e52145c3a4401b8dca1b1400d870c881715b421b845510e50d1600b8345058625bc16482990622026c17581b2868b0b2414c827301360a3415440fd80520a6406180fd04460a5417081fd05510b6618981c0844715340bd8429079507f614a85da81fb00a414c82c901fa0a54170852b132e0ba418b876281fb00a40cc8b0f0532097c1648b170b7a09a458880fd081607f40e482a9051a026c17982f504ea15f458a85350dca1c6c37a8755098e031c25988bd0cea19e20fec19908162c44587829905920aa40e1828d01360bd413a8b150a6a1c6c3aa84c709961d2c39c83b303f9))))) (q (q (q (ReplayFast.packedGroup 6 0x9dc2858157802e1c040d981dd06a1044e14a800102260f941f783ed06ce2ce2089c11301f609f40008157077a192c2e780dd01ee13320abc58b01f5044e01080fb052a09f400d80010226297407c80dd0b9e192c2c583bc8227006c00083d3077a192c2e780dd01f2297c08f8a56804303ec01581e3097a008438040fb80560a54149827d003600040cc8b17159a0fbc0898b0f01f62c541e983bd0c96173c06e80f9149a07b426040fb8332044c5878295162e00041498acd07de00ac1468285059213dc07d864b077a0f4428682750136079c260411981f21b7a07dc19902262c3c14a8b1700020a4c56683ef04fa006c1dc819b0b9e1a4c06e851d01f6108407c8541149a1a8433981ed0c1a10440ec87088227066413e8295162e00041498acd07de047c58a802b050a006c0898005000e055c1e8850d04d2095c0088a4d020e03e436c80dd0b9a173c2e0864b019a0f040a28119085e05045774157803600040cc83bd0c96173c06e80f90022293208fc01b00020f4c2ba411386ae066400d8293159a0a5458b800107de09f41e883bd0c96173c06e80f9149a03dc015828d050a0b2401881e5013609d42b5850a81eb0d9c1b280b588ee103a015c295052609f400d8001033214cc0158b17159a0fbc28e86990ba6194406e83bd01f20f4447c8a4c80570a541468285059200ac13b80b503c607742a6809b0852143c17782f90df2099205ac2c9051a00ac13b865d0b0a146408f81a880570a5414284850a9500861468285059209cc07a401b80020b240cd857d156e02d4137827704e6006c089828d05260a540b5809b155e057456381dd07de00ac38487350dbe008452241138226066c55b801b0afa02d413b815702bf12141f4415783c607042eb87508037066c55b801b064a02d400d8257022715f40cd8ab7059202d4139826f0ec5006e2be80b504e609bc0cd8ab70592044c55f801b0ec60b242be80b504de044c55f801b04ce066c55b8273003e071c2bf844304ee0c841138721150e1c44563413787d6107a00dc57d016a09dc562827304de066c55b800105920a34149829501362abc56381dd07de14d43a380e9038600ac123801b1489044e2be80b504e609bc0cd8ab70592078c25e85d704ce0a3407ac6ad0136069c4d940b581ea055c09b8ac7016a066c55b857d00020b240038443017e15fc25083ef157e1c040d981dd02be09741468bbf05ee0be42858ac50a6a1d1c39986f502e2044c382415f84c215f405a819b156e0b2419281d482af02d40cd8ab70afa0b2414a82610297071c18981d4826f02d40cd8ab70afa0b2407a8007094204d6242854c81eb03d400b857c823f04fc0e140f58d5e15f205ac19b156e15f4055c285010f077c0e2408586da1152014cb0f0a6a2c5a00fc5db038e0c7c04d4001833602140cc8b07000209bc0148185058500060cd8085005202d400083dd1649000605a83d10002007c0cd8085010e2c7c0cc8b07015609a4139816f13c22adc07a8b270a6a22f434885c9019e1cdc07b819b03322c1c0198a4f003a008436282510e1903d60148297080a03d44cb40b583360214044c1990fe62c1a000c01f033606640428b070052030c04482c304e6278409a819b010a0664583802905862adc13486250186000405a8371079610bc1e88c0500660e0c5278b1b0b4e0dfc32085c4816b066c0cc8085160e005c55b8277164a021c1ab816f033602140438b1f03322c1c0148033149e03e437286db0a6a0dac5938401163102260428625003e066c0438b1f03322c1c014829d01122adc05a837108022c64055827313c200cc24b8a4e816b066c0428199160e00a405a83c30fe503f613b850c816b066c042801f01122adc312808703322c1c01480c307961a941eb854f015609cc4f0802901860f2c1eb819b010a021c58f8199160e30140198a4f01f21b9436d84ab023e0ecc37140ab833606640428b07003e00a416481d512dd00ce00b81ef0e5a00ca044c029018604d200fc0290186007c07e828f0269007e042801f08d2189200fc32b033606640428b070052030c044814b132e0b3c55b801f026e293c5c2800f14e602ac05a414b81120cac0cd8085010e2c7c0cc8b070052030c188829104ca2c9c1118277156e2c9400f81370a6a293c5c286e5001e29cc5f180ab8156055c0a54089805205340cd8199010a2c1c061815f06220a44132808904ee2c920afc029029a0cac0cd80850186265c1678ab7003e04dc5278b8514e6055c05586ea829b030c18a86b88297066c0428087163e0664583802901860b2406a80d70de21bcc148834102f62c9c59285350de904de197832b033602140438b1f03322c1c01480c3152604dc0a582cf04ca099c13b831905220c6c5928b270446022429a872300ea01e4362814d0e79052e0cd808514e62a4c0148af102fe055c1864137810a066c5498199160e007c527800f0052030c16488c715e205fc0b180fd05220d040448b2481fb00a416889968113066c0428087163e00a40618b27044618ca00fc32f010a021c00c80f904061b34044801e816b0cac0428029033629cc055815f0d9102ae042819b028a051c57882cf008e04e2044c19b010a021c58f801903322c1c01480c3015626740b48088815702d4044c6e3095e1b6a043c19b0332021458380290186) (ReplayFast.packedGroup 6 0x7c583801700562c9c01080010592032c13b83410a1606cc05d855f040e18941f78c05077a0e0c326880f164100c600f819b011100ae015801f00420a5c312829103360664583801b00020b2400b870103660754125820f04ca27845398c03017e0be457881470dde1bdc0188b1907da1bcc29286f50a1613ec59240318336007c015802105220b240cc8b0703aa099405f8af10002080458d402b803e008414b8625052209f40cd8199160e006c000826904ee09cc12c8257164a27841e98033163200c452781070056169c07c85c30b821b642e7864901b20efc0b0842f02362bc409e8143008a0862018c19b0332007c583801700420d9c0f780e9006100ce000801b003e066c0cc8b0704ee2c941e982690c4a11b432485c10fe6169c5bb8033149d00ae00f86250036066c527810703a500860cd801f00360004010853301922c640628b2507a60214134806f0d22172432880cf077a11b407b83e500550216010819b0332007c58380d5003e066c0cc8b0704c6001c0d881b30592021413040c5803e066c0108199160e0b2413b818b04c6001c06285848193066c0cc801f160e162c06440dd8496080a064c0210336066400f8b070192062c06d40c981920d9a06dc19b0332007c5838001077212143f9811f18090326010853300020f941de86490cc201bc06440d585821c02064c0210336066400f8b070592098c0038701018b06cc160808585a20cca037c19b0332007c583826904ee13f4592402180de0084043852c80df00840cd8199003e2c1c057818a8043066c0cc801f160e006c010826f07ce293c03780f9022a1892037c01f03362c9c0cc8b07004209bc38082bf03ea2c7c037832d041611e42bc406f803e0004037819b0332007c583801700361d1c39386df0a6a03240628b250e821bcc0c583e117b60bb2010c19b0332007c5838b2700360004010826904ee09cc59283d301aa2c6431686490b82198406788bd01ee2c7c04384bb0982021412981f713c2293c19185a701e6189206ac01f03360664583802104ee032e1b380878336066400f8b0700020ee43f9813718090086010819b0332007c07540218336066400f8b07164e00041dc82c90042045413081d50cde18942088315020e03ea014cbe915e1008600f819b164e006c0008b1f00422c941e985350e8600a413488bd0d22172432880cf077a03dc1f2806f87de00ae078862480531cac0cd8199003e2c1c164811504c207543128b77062a0c5c13c86e48043066c0cc801f160e0b2413b818b05a2075200fc2c9004200a400f808704ee052c0c5401f8042007c015836507220f94000819917d22c2c2f38aee805700ac069801f004200041dc841100de11e4295815d033200ac069801f00020ee42088029004201bc23c852b0a862c3c1648b090196293400884d906ae0d5405f83d1070605c457740cb892e006a037c02b01a6007c00083b90822103424d801f059200a41d280070e3d00ae0148199159a0b7413882750776008416485db038e1d5c04d401f80520084164819900562b3416e85ab04ea09c400f402b833200ac1b38b088057034c014801b000206641f6802b04e201bc52680f90dbe057408483df0a1901be01081e9005700041f680d3005200ac008806f0dbe042c1ef835680df00ac00880210e52034c00d80d50e0601bc05f80cb04c21c9c18a80c50d7a177437940cb805200841648275003d01be01080010332002c13381b702661d145778435161500ae069801b0332293408381188053036c03781990056032c5668b150042006c0f481c5149a0b040f582bf01f21b94296802881b701bc0cc802b01962b3458a8021003607a452680f901b62c5c0e282c103d60afc3728535161d036e1f281990056032c566800100362c541e983bd0c96173c010806f03d2293407c80dd01b60c1c32485c10b4e09ac13485e3053e27544e8819b0a260b5c1418aef0c2a185c0b381c7025e187c35d8b13043a2c3c274857309b901be0cc802b0002006c58a83d30042044c134827b05d20bcc178816907ca0ef432485c104ce002400380bf15de2e74538806f070605c62168b0a82d3044c13481990056032c566800100362c541e9802102d22c5c296853309fa0d9c3488b090ca212d20b4c11304d205c40cc802b01962b34000801b162a0f4c01083ef077a1b7c32480f90cc2293445e8327161d044e164816902262f2404d4171819600ac0108107054a0574193852d06ce11220b4c0210bb5044e01082cd04c1032e01580210176044c06541378846047e22983e282270ac401081148197098c13d82e90cc901963af852a80571fcc01080ab005610a41c2854e80570f44010802b00ca108c21582e506ce14b426680f10002032c042832301f62b74568813715ad03ee00083ef0d61032e0008adf1672297c5ab836b086101960158065065600041dc83e308a61d3a032c06508a63012032c00107721c040f08017036600841f18423085630141b380650a5a032c078c0bb01e1032e01080cb0ebe0212065c01b00022b7c59c8a5f07da032a015c021059200ac0ea82608057005c01082c904e6026c0ee81af004a0702010c00104fa0a4c14a811315be00ac0108add15ae047c1f283eb06ce2b42015c0fb00560a3414282c902d1044e07d802b051a0a14164811302d3)) (q (ReplayFast.packedGroup 6 0x25f40a38163023a007c12e425f87de01e212ec1630c42035211bc391046d092600d8343066208bc021824884b3065c0c88043011d09362518499071d092600a83b0847f17ec065422980362f2a10dc027133d044e21a8112842f02fc5f0420b807619f20b9c5f3186104a601c802a81df0e0c60240ed83960682018c3970c5d009e4f8803102e6010c2518491004e127c0c880bb024e065407783e5006a03b409489ed023225da076c9bb01da27d2018c03112a905ce018801b02e60ec44aa417380621052076c43500f100c60b980ed17e205cc0768005006103b60c88195017603b413e804b09e2082c19f833906860cc44f889e11272274c1a681cb0349082e00d8017036602ec01380610322065427141f9805618120fbc0010c0902360fb8a0080f30d3c03c4027817606440ca802703ca03bc1f28379085e01e44fa402793e204a400d80bb02e60de4217819109460d0c198819513da023417f822912ee009c10b81f8804f065c0c98383004e01b44aa408d86620cfc19c81730686278409489ed017606440ca80ef01da0f941e1827d0416065c0c8808d0436023a11dcb7f010d01e603c83c0846b2e9c2ef80d483ff07fc4f14227803601b203bc34b00ed085e1f280ee841700141ab41f9872a18ac5c8837a83af072c0c641a59182036a03cc0030ca501de001832880d310041b3404f869a0e24034837c804f065c0c88027009e01dc029877300f21df203bc1970322064c3b480790ec9013e0c8819300a201dc02787c6804f009c027820a804f065c0c9878100a61db200dc3430662124425181a5073a009c117801b03ae0a540e34027832e064419c8343004e023a0d2c01b03ae07e419f8295038a06940f182d705c209840f285570aaa1b0c26a83e50b6e0f444f889f5026626ea0ebc22703ae07e419c83430186085a119c0470b11089e248849f003605cc207836703ae0ce41a180270041085e4ce821683af006c24f8491094605cc11981d7081e0e841b441d780360d0c19881d7045e070a0ebc0c3046a006c0fc8281067e0ce41a18331044e0dc41e683e507a22efc29d89f1069a075c49c4233803605cc29d8233047625ac4d289a3134e0e542b1806e847707e400d81730466127c248841309460e7c1408193047608f411f893f1266250c49a83950472206c06388ac847f08f429d823f1322259c1ca806e847f08f407c823912ed08f61f683f1145508ee49e897b1432263c50880f907de08e2119c9ed046608d41f88a08846f01a41c04235803605cc4cf4233803605cc4cf81f9093e006c0b98491082605941b8853b03c2128c1cf842f07a20a0411982390a0607ae49f80f9132101d624884a3073e065c0c88343066208bc0f58074846724cc0eb896680eb21343c580751161089e0fc81a50ab625ba110c96b044224ca111c28116fe1a4c28e8533044624cc1b0836b05ca2602111c2810c560d8449f836b05ca2872110c0e912cd07fe1ca897281931a0c34080c8824b0b4c21f80608037006c0ff82210012088c09289dc844700d406b822083d7088c50681eb1429088e1ca8399143d035e1a1833104561244251839d032206544f88a0113da267c1ca81f70f7220d406b806e824b06440ca80ed01de09f41f28a01024a27b2110c19703221244251839d06860cc4115857a84370874617420b8322064c3fc80750fa901a632080d480370d0c0fc8339042e004c00581f906720d0c10b8013032e064c03483830922128c0ff839d0ac20cc411589f10176006a0ffc3390686082c01381fe8243262c4dd812112a907fe0ff8976841707fc1a183310456065c0c8808d12ed07fe24884a300e602720fbc33f06720d0c19881f683f30ce41a1821283ef087c4f041eb87260e5c4bd41e5869e0d3450d41e186960d3450641d9805617e2000c0010e49075e00081f883ab000415541d3800214020e0c001047906de0008566834f0004351419b8002130a0ccc0010ba1063e000869a830b000429e417b80020dda0b8c0010bdd05a60008b8682cf000422d415d80020f120a5c0010b4504de000823e82670004151412380020a9a082c0010209046e000859a823300040ff411580021792089c0010a51042e0008592820f00040c740fb8002086a07bc001185903ce0008bc081e300044a240eb800216ea074c0011151036e000858e81b300042c640d580022e4a067c0011755032e00085d4819300045cd40c5800219a205ac00116f5022600084a6810f000433540038002000a042c00109d901be00085fe806700040914031832e0654016402b80021662010c491032e0644251839d011d007e21782c500c1006e4f6833f03220ce41a18331032a28044f08977133e0e5c10f81890f72035c41a40018336066400f8b070042000413781848003008413e819b0332007c583800100562c9c00b803107a200cc58c83eb077a22b4325864d16fe1a4c33883610a3a147c20e83a30a6611ac602838300de021c00f819b164a00041de86490cc2170432686710042276c4ef801b16420214134825701a213fc39782e70896120a042c19b0332007c58381b30e4e081c27d84d280df0e0c0cd8199003e2c1c13b850b0366157c10384d3164100ce0cd8199003e2c1c00b802b004200041dc82c90066121406d834106ce0d9405d80b4806700c41e8819b0332) (q (ReplayFast.packedGroup 6 0xf743f94203852a2fa204dc35701460ecc04d4081802a02020ffc3dd10e507ce1a580888357196c2ed80508353030c00d402583520c840f98025035506a619080ab004a06a41398051035709143bd41a984c209940df81aa804b0c84055824300a2026409f8025035209840df838683e70b3402880ab045506ae00381aa83db00fc0a5402f83da00ba0f5c03f0691079601c834b046907862b2865707a9074e23883ad00a506965248af306d62be20c3c01106ce23e45d683650846114c23b818700a5040618881b303620acc04540b387a2030c5a480bf15f6044c59f407f830e0d9202dc00700670d940808366805f070c00888f9175a00cc01783b5001601fc02d80b2811b0d941b383ad0119008e2d68022833f13f40cbc661018906561958337045d02ce12380b28327010401c8a76832312ec25f82c111ca0d9a00dc01b13890626003835482eb2f1414e416f96122ccc1048a7482af2cc459984e7166904de1d6838e82670ff41e7412d8606022a095c2090712139c0cf40ff802e070c0e28701035e0c6407f412787ae014a092c8eb097d04861a6811a823b2bbc537820915f5043623a847b06e1040623b8355075a03a2040c35507160202004c0090121006e00d834081ff006c2dc40e980360e92071c01b02ad035e00d81f28143006c250409b803617aa04cc01b041d023e00d84d8811b006c240408b80360cca012c01b0049020600d812c80eb006c0864061803603fa029c01b0141014600d809a809b00fc0014033864e0b7c07182b4804f0a5c133400d801a304a00ec43501ed006e00e8193032e00cc24c801b09460e3a010c4eb00ad006e4aa8195032e1a5c49c801b0042086c04c802701f2262a013c197032a04740298050804325dc00e80470322064c13c842f004e0074023835b004100ce00a8228804f009c4cc89ec804f00740c881930466009c019853b00f2264a019c1250039009e00d801d032e0654019834d03ca1a5c060843f043607ac0134033843614ec00e8197032a04945f4827d01d21a5c03c8942804f007424f8491032e06440c984a3032a049c3d187610f6601344ac401f869a08da00ec06103c2007c00a8227070601d4040801d12fa010408d401d810201840f0803302e2191c00e8a2514320e545f3401d80c20784040803d01b6173c0b886470c6e1244251839f0066127c0138413003a283409b837f142210bc1b8401d8436065c0c8819508c20fc40808215023208e400e802d127d02060308033043627344df89c312da0fc40c44075802a010c00d83b0803f0184019821b0116007c4e689bf13860fc403783931391007e03081e1004e0204045808d019e171c06d833f093e00cc03a83dd07a2124420983390036007c090808f004200241e7842f025609ec4b782c501ad04ae2518499071e3012090c963024228ea047cb7f043606440c9819507e2023c09989671296051c052812b044625c2099c21b07e218ac4f8408f84360fc4511862b1309007e040807507ba25545028033011a006c03081e1004e022c10d80cf0b8e036c5bf80d50bbe00ac302807507a2065c0ca812107e205e404781ff003e09fc5d0862b04aa0882090c99b014a2e744ec82690d09023e10d819703220d0c1988179072208ac049408d80c227b2040c08b00ea0f4403081e10066086c0408a19142226fc50683ef0265022e14089ba810300cc10d823d00c207840678ba3077a27d203ac033093e009c2488061082602041e489ed0a3601840f0803301b62dfc03a8a090436065c0c8817907220d5c002808e80eb00cc10d823d00c2078403a896d12fe074c4be407580c200cc24f80270922104c03a40818066127c013849100c2104c24c8bd10882128c24c838f01010186046808b00c210bc1bc81210d2a0e0c07b89f0824300cc0458061004e05d41b3408b811a005c0ca81970d2e00cc24f833f09460d0c00d8685035e09dc2a58121011a006c34282570115048610184f30975022e0e38365002e0cc4116801b01161a1412d800a811b02342488027093e00cc607408d8066009c19f83390662023443983dd04f60b0c14e833f093e00cc2a58195032e1a5c251834309e612ec10282490932128c1c783430672084c19f827b066227c44e98a0512aa2efc4fe826d04d5035e19f833906860cc44e98a05177e09b4090408d81860cfc19c855b04ca09ec1ee8357002a09341a94033806601a4019833f0672078428d801b011a05bc13d801701ae06bc2ad81c9132e09f414a81a5050d05be06186a507ba0f342ad85530532265a046c4910066128c1ce851b03c2065c0c8834306620b0c170827d04560a1c01580930c0a25dc0468b6e81af00cc43980610aae1244251839d0036146c01380170d0a095c295816f180a17dc126825901ae25da14fc20910ed00ce4dd89f509221264220851b13e20d3c21a823700c2009c24f8491032e06441a183310066024c115829f06ca103214fc5570d8500ce1a7821b00c20b1421a803312ed08ee11d83628103001c04042998a4a1422143c33f06720d0c19889e085070e5c1be40cd81f2033c2e380cc850300e44aa4279817e04ea029c0530eb501460cb8193032a04743cd80510eb109ae1c482091101089e0cb8193044d09761f6806e823b064c0ca879f032e06543d8804d0eb9007e01c821b1322) (ReplayFast.packedGroup 6 0x47603a82b903be2bd408e8aef15f22bec52481a516062acc19182b30b51047657780e90239069e61885fb034d0ae6577831705722bda194c27d05d5076610481d8863f0dac18f42b983be0ae457e80c315ea2bec57c8327839a139c0958a6f15e62e141218a8e8573077c57c80c305722922191c2b9149506960e68af3034a0c7a187c27d061d0c7e1c98346862f01d40348af683bf0c5c03a81df15e90a5e1c9822883bf0a5c0ef80e505910ba649381f283bf0ee402d81ff048a0d9c0b5826303be099a14bc29701ca2b245798afd07260fb4037803b14de005404d42c9959205ee0bd8af2852f061c11540e581ca009c14b82e905910c5e5778af715ea030c18b41df83be0b2218bc08901da00ac01d8a4914de2e1420c419780561812063c0c7032d076606381d8831b031c0c6410b818e042a151c0c705450136063804c8193031c06440cd818e0332094c0c702510c460638590861b031c2cb4199818e06620b8c0c702e105a60638168814b031c05241db818e076a16ac0c7183503c606380f081b7031c06d40d9818e036206ac0c701a9033e06380ce8197031c06540c5818e031205ac0c7016902260638088810f031c0434003818e000a042c0c701090a1e072829705aa145211bc2bb06e101d603a8af083af073c175407987d601e203ac0751601068e06381d680eb2bbc57a80750346031c1dc808704e22bcc11b8afc8347061c02d811d81da292203acaf715ea01d4063808701962dfc2fd828715622bcc57e8aff1862068c0bc81cb023a2b24524801505b602f45d685b507160b62143c3dd11f22924188827d062d01d60c3828680e301c403a4287861a0c4452441d3850e074a18cc03b029500ae063802a862f031c0438b7f15e62bdc57e899711ee156c1f28370862b0734175431183960baa187c26908bd0c3657b8af1132a09fc564408d811a301216fc01107d60b7a12acbc7058d019612a806500a10c1e14a81fa80ff004403f42b9818e072c06582eb0bf609f4614829885670fb401140e9800e01fe1b3807f080e03a2115c5430456130415982b90a56154428842c9815e150c164430389360e3a180c3ef04fe181c3018ba0847f031c11f827885d7031c2f640ed818e072c04380c516ea17cc0dd8c2b01d9008e07c8022833f031c0cf41d385d624dc15781d306d10a1e20083fb07e60f74143807100a507e606381f903790406161810112dd0bfe21b83da85fb0f4c0ea42f9841e098a0a7c14f0059046e063811a81df031c07780f085ef2c34566869d16110bc605e8bb085df122424583e2821f084c13540c7818e0d9c08742ed95d22b9429a8ae6824f114c093414d829a0602175c3dd0791092e12586a685cf24841b242bd8be6161a143c2bd08b2113c14342e1866e092c33f42db87b20e32102c015006507fe24a849b07c601c2063c34f069a2cec0638437092a043c1f983d902920852063c10f08020fec1f980c700a60d941d783ad11da0d3459e8355002a30141a68b3f16162d0453b820909ce0b9a0b6c16d0ab9078600a815987160d52087c34b069a2cb2063c0c705c2040e1ee8bde818f0b841ee887305c20f740ff8509084a143c5ee8437040a01840ac83570022043c2ad84f70696040c06386ed02de01c60388364818f040c1a6834f05d61c3c38a871d0da20b6c063841b03c107fe2a981fe85d7047453b814715750b9e602810313961c62170c34d069e2cea16fc8d301f501761f7826d07a6017448242d980a601841ff83ce83bf099c174826283bb07740ef8050823f0d5c08f835485af003c0d741658852059216ac7070a550b3e61581a08593151c13d42a1869a0a82163c25305690aee13384c90ab90866061840b05ea1172060c873018225bc10c814083b3076447d41fb83f6098a087c2bb021d0afe15982b9058506fe15981be856b1174131828500a105e61c981788217071c10e810a85632a340208a94855b30c44288904809b01340d3410b909e042a155c4a506c907de0fb8c3285530e2400e42a787a603ea152c0410241045e21a853e81a309b461885f90b9219441e9853f01a2045c00042a3819e171c2d342a1807e00aa14dc4c10c8612ea122c655097507ee107826682a30dac0e7866702a106fe12281bf03f506ae112825503550a660e881a085170a543904139859e04e2143c3dd125104de226813683a711340e940278176009a140c47f0c15035e00980d683830d2c0e040a380a202640f8877a80470dac0e78023119d026e1aa809b0146150c246865484f3082447d405f876a0e3c02f8356816302c40164275875e0e82058c053084e02c2138caf307d62bda135c061079d096e226846f00a5066e1a7819a83c3111c0f0422385c20a541114259872623cc47b4115886a045212ac29b05160142129c27104ea0142126c43f17ba1a341698be90a0e157418e852708e509261a6838901e10076020801c848f010c053847c84870e64610821f0c0218ec26f423d800a25a202bc2090712015a11dc0bd052608e61118262846f2dfc47b4235869a00ec08d415b839a056a119c00508e211d404a422b8a86028c260825303f508a61a7823a844f0b0c111c20f132d08861ee83cc841f0ba419285db041d086e19e88e511da094c2604215879e0f34109c3fb07b2014a0cbc1971179083e1588050840b)))) (q (q (ReplayFast.packedGroup 6 0x2d1405d830115a5026e47c83d101ca026c5a286391746076a072c01f00b62cb205ccb9514f102965ca8048803f00845ca8021003e011c5d480b9014a007c0108047175200c401d81c0814b007c0108047175200c45ca80b90076029205cc30f147902960018647014a068c134868c814b29441b2839104162962024c2d30d1a011c0be80b905e6162200fc05d02c2007c01080490082027c56180e5002223e45c2896907a229f40528b5e80932aec0c18a5301da01220c1c01111f2009c4b483d1014a2d0a0b0c01f00e201741528b2c803f017400f8153854a2cea099c041005607ca076c039004d01e60e580d0804f2e5453b401f804e017421a8041003e060c3298647046201e45af853f158501e621a804100f2060c323823116c2026c072c04914b5007e02e84350082039400f8364804f009c55d805d00422b4c07683ed02660a9c5a14133804201740da811b007229dc5c28a5303960c041158b448137004404d40ed965a07641b281cb0736034418082451686150c5a240e5803a03b40fc402780420174099815300420174013821f02c1009e02e8435008201e401380e503cb2e545404027886a010403c82a903ca0b140138b5c843f0104347862682c3008402e8b9514ea058408941f987060c8a0b0c3d111f22ccc11f8a5082a7008402e8b9514ee00e408d413395762e5453582a9158100ce01f8b3a8043008402e80bf006500de01b8a76824700dc54140e982c21a2a019c03300420174026808302460b4c0748a9a82470134010805d152e0c3c0c38a3e81d32a841c98229010e2a245bf802711ee0fac5524083973e10fc12682d304320aea019ca991682008402e8be904fa07e4188803514ee2ffc018c30f14a5008601080c3010600840748031006502161e88c248063048c0188b4b072a01040c18647086a0ae41bd40318082000c3238031061a0e5c10f808509a103a60748a99168200f4231830d0cc503a654c8b41007a0c3417c813301762b9413f80e916d9020e01080c3004200cc0a980830247048c54d4231872618ba091c123008210d405d8a8b02cf0e4c08341539532020e0a9818501762d2c01e80db08c6059c0418aec82a700f400186530176001c0a983271682118c0b385f082a72b8c2318b6880670084019805b165e0526089810f87a2052203dc39717cd00ce003807b00662a9a03dc03d00f6006402d815280f700f4003802b01aa18145dd803314c219b45b28163043e01ec6104049839600ac18b81a280430084024810f1532010404f8aa0821f01240108231021e2a62136c041031908c60388a96832f065c5d0410f8082063454e4049807a036c5ba810f009208c40e58305034508c601e818d14ad043e087802104da012401e8a5305b22d020a9ca6105b22d92087c02102a601c6034807107ba0f5c0c8810f09de0b9a0a9c049007a2cd416c8a5082672d941868b6282230184099404984620084088804904da09e2024cbad02a600442da8ba902f60e2c0244283831a2cf2136c395007a09b213ccad308c62d020f5c1bd0c7e07aa118cbad0706061c01e8b2d0006191c1418b34840b0e0c47f41d9965a061c529407580ea02220dcc1cd0bf218141184083843e0e545bf8b750bc618ac04181bc804300840dc8a99008207020dcc1d90041059e0b38687007a036c1cc821f05f201bc0dc827d07ca13942708530830b10d40c241d982ce07ca0c6c02b0319008601085f502422cea0c6c6050319008601082a5153100860108205007a0cd20c6c1cd0319008613c833700422aa455681d9030e29020ecc1d914d1008619b8b4914f2044459d8389004201245d48a54866f0cdc5328a9f05522a6219bc279066e061c0018647067229f45ac82a916810ce601882d914a50cde13c80030c8e2cb40188b6705522a120c6c1bb1856063219acb2d0006191c0188b3484f3010401e8582804308240108278861f1a341878be886670fb4037844503ed0cc62438abe864f234c31c4323975a294218bc605060b09a40dd827d04c50be601e81f885bb09f40cb81ba85b3072c0cb8c20859300ec08340f1840e0e0c0784231859e08c2163c2dd07521ad20adc26904fa056a15cc383031108e605e8b9482f702f416c416987d60ba204fc39304d901d6322809e80bb2bd402e816900ea08e4564821b02f508e602e807504462bda10dc05b060d079e05d830682d301d402e80d3095a0c1a047c53503a212da02ecaf502d201d40f682c900ea05a40478b0103da2bbc5648aff07de2ac4156805d03922be40e184bf0dc20d92047c169160201d40f6818715622b2457781e704fa016c04741e787de292418281da82d301d457a816903da2c0457e81f30c6a05e4564416995e601d457b80c306ce08e41f2816904fa074c0f38b0082d30d940b4819104362482149c22512250a1e2a1827a84db01bc121c961020d07b605d829305f220a20f3caf901922bfa0efc17915f906960f681f282d30abc0618bc706ce0bfc1fd836500a60ebc25f81e7058d053e136816880eb01d4578411d806a046a053c667010d01d615c81df00ea2bd40d280a70592009c2ab8286814f069408e81df014e2bd2098c14907be04c2053caf915de0c5c05d8afb15fa073400884e702562bcc1218a6f151e029c0a483df029d0c5e57c8aef15f60c9c57e41a5830e) (ReplayFast.packedGroup 6 0x86c0f68aa1153a2a7c5528a8907de021c08585cf04fa061c07a8a8680cb0a5409781fd038e08b40ca832500ca0a1c130404f809e07b40178023165e2b445288b2d16662cd408a803f072e01742c0805704060b4c5f48a75167209f40228070804707b410d8022809f013c0268b2c809f086c0f680ff00ba02fc3548097009a013a084cb41168a042459d40f58c0e28fa06fc395029103461b58b6a81530fc4037408f86d6023a041c01f013d015e10585b300ad006601582a102450036006821b0106003406f80d1030e00645a38b4b169229540e881ed025629e455e81a7169a2fac07a40678152019a06fc0831675006602d801881a32c34041c00d00b6003410d800d003203a45ca818703da013c05a82010c820174169816301be0e442178183033605f2027c0cb0bf6013a00cc01905260d9c1b2824512420954092404f967e29dc59e829f14a50036006804f1696119459781311675013e0068b4b165e2d2459d8393009e02e2006c00d0282054c55c858101062ce432d81fd052a06240e282610392094c0688b368107187408781b6801b0c1c0a08153166a2ce40ed80c517461a042f98b2d03da2b441f780830cb22cc402e818d0d1a0034134829914a105060a080bf0176017404486510c8a01540d18ad283130a540e381c5059a02bc16081aa82830c1c0a08b61168a022414b864515be08c4412805c8283054c0d080c50be6022432883eb02820622041cbc7052607ec041827d050a095c28f80510ade0bd448c418980ba19640ea81891685068606285f3178e09541128293034203142f980890ca218d41f581b900ba196459e88cf14a6046c123819283731a34134830a8343095411282c682832f1c5f4868d05a6011c1428269034207240e1822500a20bcc47181408347001c17184350409066621d863d1785063e1c9820a831b2ccc0b7824914e906261e98aba83072b641058a6c81bf011c0a080df0c9d05f616481e48277126c2a2824481cf050c073813a82ef1adc43940e981d200840a94161839e0c02074c0e902b70584585402386ce0d9407a847700463002074cb0d02a603a402e8201161503a610b801502b62c2a038c3ef00e203a412f41638d7e0da20b0c04d1521056e11a8a7082a70484584414d839e0c7a027c03b009d02061fe8080829300fc1218118828f010421a82588007000c27a413390e60f1c1b8412984fa089a037c39900dd00160028233029a0252090cb1316160e4c09080c3077602fc58683ed0bce0172090cb0b02520482098c041003d04a601f803b15222e545384109873226aa075c3d704d5039608e8ba8810b00fc07d808501d5037e17d82810ab900060208000816300ec51e4097802200841b3836508ee03d424d8427092602c2010c0c300420d9c1578019042a025c12d835281b300ec539407181be033a034c1ef05ad00860988069132a00845694069804201a406c80c3002e0d5c080827301ca0f441348969004201c4065859f025209fc08441299656031c5944109837a2d0206cc13102520024010806902120084113827d06ce0f9411d80710062074c02e80d915ca0324573406980d22d12098c021153104a60108b0a8213008458d40ff82e2032a072c1fb01fe0a340ee40dd84ce0cec09e4021811a008206ac1b101ba06ca03ec1b10e7606ca010c02100122a4401080e500fa00c40bf802100120ee41ad8acd05ee0bc4217827d03d501f6010803100ba058c01f80d5177601f4072c009162501f601f839700f9008603881d30042039406181fb051a2de40ee80fe80430394018805d018607ec13e836707ca2654034802102122b740648ade8213030c0fd827d06ce0f9403480d915460324552402181ca0d9c061803100ba07ec13e83e5132a01c401040f9807600fc53240e58062039409040ed8026006a072c03f056103661b3822707ca09f40cc40d384a20b82052c0bb014901c602d8070812f0f5c1094083978e0ad2018c0bf0105009e020862880130674004402384ea0d92010ca9d03322b5a00fc031031d00661cd83648013006405f805d018600240a940198032002400f8b3b02b62d1a00cc0230106008402e801904da009a00cc0230106006402e40238106017400f82a51679006609481b880130024076814902c1002607281cd01da2aec00c852307da0ab401180d30042294c5a180bf00ba002401c813080ab0fb408780fa80130fb40118a5301b207dc12e83330b5e08741c88a77001206240a3809700a9006607680e51576007c0da8523026600640bb81cd060203e400c80d3165a2d145a08b3f05560fe427381090f5d04ce07680e50a462aec0b080d3039a03b401080d1026600e42d28a53026304c453b4133839a00ac3028ba1165a294c03f8b44803b0074478811281db03b40ad801f00422e5453d803b02660174023868d175209a40d18a5681db007c0108283006a2ea4529830f01da01720adc18d00820174346815b17d104ce1548b5081cb007c59e40318c8a05f200fc0e5003e00c405f813300b905f615c8bc2820f10d4020810681cb007c02d80e50061058605f805c81cb0a942c0409b808212b203cc05b0c3900c600f85e9003e026c07280790062017203ccabb168601e452940e591f22eb41dc8007053610a408f409b803e17a404d801f036a08ac52981cb1576)) (q (ReplayFast.packedGroup 6 0x2cec5a48b4b169e0b5404486410c6a005c0168b2f00ea05e41c98a9b098a082c05c403780da000400b813b023d00b61aa8191001e2492009c0db17d20b4c14e831b002601ec060802d0279004e1978be9063602fc06d80450272039c0aa843d002500b621c8012803f09dc28880490ad615542ce805103e21c02009c0e500a61214122400f83e206bc12784be800306d40008277003e003c06e801b0b0a06cc05d801300ce04d407e8b7706aa018c0164013803e00040078585039209dc0d980dd0d3e012406b808b004e004a00fc00104ee01b401b801f168a2cf452980d90482075a00fc001003e005c34f8277036a006c2c281b301aa081c16080fd07a202cc0898af901de2bf201bc001002e09dc0da858501aa167414482c1015d007e000827700da2cec5a48b471696139c01b800f003616140d984c50392081c00f8b4f1742027c2fe401f801e006c34f8af7008201fc00f8b2e806f00040368b3b168e1a7c57b804104ee295401b8017039e2d3c00d81970989004e16e818a800306d400080590026003c06e81b303620724033809905a20192009c05900021a340368069010e199c0098b4516822cfc5a18b3d14a6073c03e4013810e199c06580a90d1e004c2ca804103622bfc57c8afd0b7e2c0203ec4e7179d01a604e8b3a80cf2e34125832b02ea0982032c32904c1016600080490d1a00dc00780dd036606c404c81c90116009c16e826080930b441488260806f06d400b80d503620a2416080af04c10006134827304de0004033803700d20124038805915762d0c5a280890ca20f4c0cf8bb505d90166139826f000200dc03480650092019c0078269003a0162038c2d1051e199202cc059156101ae1c4819880cb019400040678002003c137827304d201b401b806900922d3c5a68b4711a6031a024c29100e100de000800f00da03d2000c037157600dc024806b01120004558403780d60124134803715ea032c08d85cb0b4a04141e98432806f01ac024803704de09cc134811b08320104033805915fe0a442bb82a702be0f94297405995fe0f4c056404980b22fa413e804900b200dc035826f17d209f402280bf00260bac04481c9039e19440d78b550a7e083404c842f0636039a02cc037002601ac02c807d148e0074521407d80b201ac52980890ca2297408b8a4880e315dc1b94059948a2fa413e8037002601ac134811b14a6297452b8a5900fa296c1e980b5018a0bac1ba819f0ce2197c2588058806f02a45f4827d006e294c0eb8b3c806f01b40388be904fa01ac05880370093075c55f4037823600dc01d804914ea034453d40b18162046a035c06d167601ac036809d854a2bda035c0f900da02fc04e8013170619dc59d806d008a09a42d88a5500d604e40a28abd019a2b52035c04500262fa413e82d3017e09bc139806d013201440d781c904a206ec035860507061e343228107085e05b40a1409d80da01c600b80c1042e01c404e40f981f201b459d806d16922d1c597814d1695041e2d8837e81f301b452a40f5975a23e408f84530605039624d811e81bb09bc1f340db84de07d40d8407d820a297203dc01700fa0bcc03d40c185de0dbc1ac407b880610241ac406d80da01ec06980c305a62f7421f8b9f0182100c02380dc81a709cc16540ad95f2031c580407b815201b600988c700260404137827301860d5c1eb81a900da01a410c80f505a208da036c013020209cc07c826f06ae0f5c16d807b020e05ec0288099071602b4036407b81a60084009810104d20d5c1e881a901ca042c084807b021e010406d8abf158e0844557410f95f22c041088ac881b70a8c06d8adf02a22b5a085ca5d14be031c52b4109965a2ae45798ad100820a8a069c013020209bc13980c306ae0f5c16d85a100a202643bd80d307160444093410781860a3c168826681f311440bb40678086004c04c806700a103d60ac806081cb004c080826f04e6030c1ab83d70352028c0ac82d10816018415d826a80d3014404c806881b32cec55d8ad302c22cf2068c2b314d902a6013811a813f197c33d84cf0966157c299850a812f0e24001407b94a62cf45a2821115a501de131873f04c9009e0c9802715e900de07c8037153101c601081fe80df0084099405781b22c6a027c0210a71008e0ce802280230674008400d801a00f60748011809e00f4011801104762a2201ec023002200f401980890c6a2a940bc8aa0807b008c54c403380422a5a011c011006200440bf80330046017402b803d00e216ac1f2806e80e3030c04f8ad280af08ec56d404f84460042019c0110446004401880110066008c061805d007a2d8404f8b448067008c008803100ba00f41f8806e80470134008802116590046011804f00662a6c0088075167500ce0278023153607b456a8033040601740b8864714aa2d2c5a48b3b0732015c03d830914f100ce0198b4b01522d3a027c04f002200bc0118071052a07f40f481c7045e0c84189852b06e60984282835680e301c416f8aa480e3032c0ae805d00cb02fc072404f804601c40278aa115320e4c0838076809f01940f3804f00ef080c02e404f807a061426d804e80e3008c0388aa5009a2d12037c11900de2d02038c071154205a454c407187d6046404486350211013e037811900ee03445314023809e2a5c02780231536) (q (ReplayFast.packedGroup 5 0x6c06285f300062d6453e84871585000e062865f0be6067402d82230062009c00180370026059c540842f004900de53b8487157500961b883e502520322001cb5d167e023c00180e114b1006e0ce803316be2d6c02d8a7f00262d0a007c01b001e009200dc05100be00dc5498b1b0036020a028cb23039a0144561405f80aa017c0318b2100262c6a031c1cd00a2031415e8ac080bf29cc0e6805114d5008e5a9802300be048406285f300aa00cc5aa8b51066229ea02fcb51002e085c02a802714f6025c59e4023953a008c090801700ea2cf2011ca9d004600dc58f401180222a4a02dc0550079002e08e800a800f09ec0034035806a002a02cc10d0301003e06585fb001d002e00b800a808f01640f184bf008e284a02cc2b705c9001e0038076801f001c007402d800e00b202bc007170501560038b948017001c005405380660862011c073004501460b980c4809300040048120804b00cc5924007800e030c029800d004a014405d804900aa2abc56f82fd15b9012613b8048800f01e402980c3001a009400380a1015604d4028805b16722ae41f782a701f62cdc1e880fc80a7014402b80bb017e016c5678af116320fb458d81471645014606180531675009602882950049014e061805280af002400080e880a70a94232403995e200e4539403380a6016402b804d0065016602b803307ba2f7407f8af480af040c4b48007047a0f741a982ff00be088409b809117ba015c1c1842f1636009c07b4057844a0952029c021000200240a9404b811202f458d80df152608e418c8a728053012c0468b1b00ae2adc0c38a4f00a62c941158b2700b22b3c06783ef01e62e8c32c827d005101661b3836504020f941c88af1010a0294549405387a60d9c1f280fa80a302ac14a8263038a0984003812d0365012602280ab026a142c5e480e2808f126c2a582e4804b0e1413b828b004a071a022c27703c6175c4e381ad01da04fc132403f814e2f3a01dc8e502ca152a019c033154200ec01e8a99002e0224174864507ca2e7c1aa838308322f0a01dc11b006e178454a4037800200240ad401f803e2c62016c0eb079500ae0238090803f00040048b08803700fc58d401380760824035400f839a0b3c18a4001836a0004007806d003e09dc34f8017011a1a14380801b01b60724033809905a2062c13e81bb0c0a18d4328801300562d141938b2c805718d4015804101362bcc0ef8b0080272cec5a58b4f165e05e4262400f808a06d4000803700da005c016800f002600745a28abb16860bf4596401396022bfc5588271054d003e00b80db01a6004c038800f00a10116000803700da) (ReplayFast.packedGroup 4 0x1603a4000819d001a00245908b1b164600140018089034a1914008818f00aa29ca002c001163a00145398029163e2c8c0c38a4f03a204ac58d4005802a015c549808905422c6a001c0010006003400f4003965a000c02a804d152d000e0008b2d165e005c044801d15e6085c00c8a96800300044cb82c3041e00040078be900922c6c0018af10082020a001c00f00922c8a000c033001e00040908005000e0024001400786560cb41478291000d000e0078005009600140018b1b000200c402e8033164a004c0f0802d010205ac14e833d057e2e02009c041001e0004090800508ce053c0028ab6800300140098001006200e408d40138006005c080827304ae036c2da80530146078418e80610ab900160198223050a00ec0018013007a0a4c146823b004200bc26081bf000a00c402c801b009e11c41ce400580061234037829b09760d5449083b70056001200dc093012a010c05b40138006078c02280470ef5003e0108b2d00620a9457940038042000c0198157166a2cc459b800f163200040628b09157217cc1af400f8066008459b8b3304462ce401f81c9001e016c53a816f04922cb2007c77b01e23012001c0030242022401a814a8007008c007819d00b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20826 : (runProg 6 (evenMask 217) (s20826,get4 s20826 0) p20826).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4337 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5906 := (m.poolC false [20] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h50 h51 h57 h67 h74 h85 h89 h98 h100 h114 h115 h125
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u121 := (R u125 (R u113 (R u89 Z2937 89) 113) 125)
  have u61 := (R u125 Z3105 125)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u117 := (R (R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115) u121 121)
  have u53 := (R u117 Z2681 117)
  have u118 := (R u125 (R u117 (R u113 Z2712 113) 117) 125)
  have u119 := (R u125 (R u117 (R u113 Z2718 113) 117) 125)
  have u101 := (R u125 (R u117 (R u113 Z2724 113) 117) 125)
  have good : Claims4 f s20826 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z5133,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1039,(R (R (R Z6478 u21 21) u85 85) u119 119),Z1039,Z1039⟩,Z2229,Z3501⟩,⟨⟨Z330,Z5434,Z330,Z330⟩,⟨(R Z1381 u25 25),(R (R Z6980 u21 21) u85 85),(R Z1381 u25 25),(R Z1381 u25 25)⟩,(R u48 Z2461 48),Z3820⟩,⟨⟨Z588,Z5814,Z588,Z588⟩,⟨(R u32 Z1574 32),(R (R Z7432 u21 21) u85 85),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2984,Z4211⟩,⟨⟨Z773,Z6146,Z773,Z773⟩,(R Z1897 u53 53),(R u48 (R u32 Z3283 32) 48),Z4805⟩⟩,⟨⟨⟨Z161,Z5184,Z161,Z161⟩,⟨(R Z1169 u21 21),(R (R Z6616 u101 101) u119 119),(R Z1169 u21 21),(R Z1169 u21 21)⟩,(R u48 Z2261 48),Z3615⟩,⟨⟨Z377,Z5499,Z377,Z377⟩,⟨(R u32 Z1418 32),(R (R (R Z7114 u21 21) u85 85) u119 119),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u112 Z2484 112),Z3862⟩,⟨⟨(R Z643 u9 9),Z5865,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1607 96),(R (R (R Z7573 u21 21) u85 85) u118 118),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z3031,Z4405⟩,⟨⟨(R (R Z907 u2 2) u50 50),(R (R Z6248 u21 21) u85 85),(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,(R (R Z2027 u101 101) u119 119),Z3331,Z4915⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5266,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u32 Z1221 32),Z6741,(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R Z2343 u101 101),Z3665⟩,⟨⟨(R u65 Z450 65),Z5585,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1457 96),(R (R (R (R Z7233 u21 21) u74 74) u85 85) u118 118),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R (R (R Z2678 u100 100) u114 114) u115 115),Z3973⟩,⟨⟨Z669,(R Z6000 u101 101),Z669,Z669⟩,⟨(R u96 Z1654 96),(R (R (R (R Z7663 u21 21) u85 85) u101 101) u119 119),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z3078,Z4649⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z6316,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,(R (R Z2109 u9 9) u57 57),Z3412,Z5053⟩⟩,⟨⟨⟨Z288,Z5310,Z288,Z288⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),(R Z6848 u101 101),(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,(R u48 Z2403 48),Z3761⟩,⟨⟨Z539,Z5745,Z539,Z539⟩,⟨(R u32 Z1532 32),(R Z7362 u101 101),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R Z2812 u51 51),Z4101⟩,⟨⟨Z724,(R Z6084 u118 118),Z724,Z724⟩,⟨(R (R Z1789 u3 3) u51 51),(R (R (R Z7683 u21 21) u85 85) u119 119),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,Z3175,Z4746⟩,⟨⟨Z1018,(R (R Z6404 u21 21) u85 85),Z1018,Z1018⟩,(R u98 Z2179 98),Z3446,Z5071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5144,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1114,(R (R Z6486 u21 21) u85 85),Z1114,Z1114⟩,Z2235,Z3508⟩,⟨⟨Z341,Z5459,Z341,Z341⟩,⟨(R u89 Z1390 89),(R (R Z7056 u21 21) u85 85),(R u89 Z1390 89),(R u89 Z1390 89)⟩,(R u112 Z2472 112),Z3826⟩,⟨⟨(R Z613 u74 74),Z5825,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u32 Z1579 32),(R (R Z7503 u21 21) u85 85),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R (R Z2993 u114 114) u121 121),Z4289⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6176 u74 74),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z1934,(R u112 (R u96 Z3309 96) 112),Z4875⟩⟩,⟨⟨⟨Z184,Z5189,Z184,Z184⟩,⟨(R Z1195 u85 85),(R Z6640 u119 119),(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u112 Z2280 112),Z3619⟩,⟨⟨Z382,Z5505,Z382,Z382⟩,⟨(R u32 Z1426 32),Z7138,(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2628,Z3868⟩,⟨⟨Z651,Z5872,Z651,Z651⟩,⟨(R u32 Z1642 32),(R Z7606 u101 101),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R (R Z3046 u115 115) u121 121),Z4489⟩,⟨⟨Z926,Z6270,Z926,Z926⟩,(R u48 Z2048 48),Z3339,Z4931⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z5281,(R (R Z244 u85 85) u101 101),(R (R Z244 u85 85) u101 101)⟩,⟨(R u96 Z1236 96),(R (R Z6781 u21 21) u85 85),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u48 Z2361 48),Z3697⟩,⟨⟨Z475,Z5628,Z475,Z475⟩,⟨(R (R Z1489 u25 25) u61 61),(R (R Z7295 u21 21) u85 85),(R (R Z1489 u25 25) u61 61),(R (R Z1489 u25 25) u61 61)⟩,Z2750,Z4049⟩,⟨⟨Z677,(R Z6016 u119 119),Z677,Z677⟩,⟨(R u96 Z1658 96),(R (R (R Z7668 u21 21) u85 85) u118 118),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z3100,Z4689⟩,⟨⟨Z989,(R Z6334 u119 119),Z989,Z989⟩,(R (R Z2130 u97 97) u121 121),Z3418,Z5059⟩⟩,⟨⟨⟨Z295,Z5325,Z295,Z295⟩,⟨Z1307,Z6894,Z1307,Z1307⟩,(R u48 Z2408 48),Z3765⟩,⟨⟨Z548,(R Z5764 u100 100),Z548,Z548⟩,⟨(R u96 Z1546 96),(R Z7375 u101 101),(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2847,Z4117⟩,⟨⟨Z738,(R Z6104 u74 74),Z738,Z738⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z7799 u101 101) u119 119),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,Z3184,Z4754⟩,⟨⟨Z1023,Z6440,Z1023,Z1023⟩,Z2201,Z3456,Z5083⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R Z5152 u100 100),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1142 u85 85),Z6574,(R Z1142 u85 85),(R Z1142 u85 85)⟩,Z2239,Z3536⟩,⟨⟨(R Z349 u67 67),Z5477,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u89 Z1399 89),(R (R Z7083 u21 21) u85 85),(R u89 Z1399 89),(R u89 Z1399 89)⟩,(R u112 Z2476 112),Z3848⟩,⟨⟨Z618,Z5835,Z618,Z618⟩,⟨(R u96 Z1599 96),(R (R (R Z7507 u21 21) u85 85) u118 118),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R Z2998 u114 114),Z4333⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R (R Z6202 u74 74) u101 101),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z1977,Z3320,Z4893⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),Z5217,(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,⟨(R (R Z1200 u85 85) u119 119),Z6668,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,Z2308,Z3645⟩,⟨⟨Z401,Z5560,Z401,Z401⟩,⟨(R u96 Z1440 96),(R (R (R Z7190 u21 21) u74 74) u85 85),(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2648,Z3876⟩,⟨⟨Z657,Z5956,Z657,Z657⟩,⟨(R u96 Z1646 96),(R (R Z7654 u21 21) u85 85),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R (R Z3051 u115 115) u121 121),Z4537⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z6282,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,(R u112 Z2065 112),Z3378,Z4957⟩⟩,⟨⟨⟨Z263,Z5291,Z263,Z263⟩,⟨(R u96 Z1244 96),(R (R Z6820 u21 21) u85 85),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R u112 Z2378 112),Z3704⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z5704,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨(R u125 (R u89 Z1505 89) 125),(R (R Z7334 u21 21) u85 85),(R u125 (R u89 Z1505 89) 125),(R u125 (R u89 Z1505 89) 125)⟩,(R (R Z2757 u50 50) u53 53),Z4063⟩,⟨⟨Z695,Z6044,Z695,Z695⟩,⟨(R u98 Z1756 98),(R (R (R Z7673 u21 21) u85 85) u118 118),(R u98 Z1756 98),(R u98 Z1756 98)⟩,(R u125 (R u117 Z3133 117) 125),Z4715⟩,⟨⟨Z1005,(R (R Z6353 u21 21) u85 85),Z1005,Z1005⟩,Z2136,Z3427,(R Z5063 u100 100)⟩⟩,⟨⟨⟨Z299,(R Z5381 u100 100),Z299,Z299⟩,⟨(R u89 Z1337 89),(R (R Z6947 u21 21) u85 85),(R u89 Z1337 89),(R u89 Z1337 89)⟩,(R u112 Z2429 112),Z3773⟩,⟨⟨(R Z562 u67 67),(R Z5785 u100 100),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1556 96),(R (R Z7411 u21 21) u85 85),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R (R Z2887 u118 118) u119 119),Z4141⟩,⟨⟨Z742,Z6114,Z742,Z742⟩,(R Z1844 u34 34),Z3229,Z4767⟩,⟨⟨Z1028,(R (R (R Z6462 u21 21) u85 85) u101 101),Z1028,Z1028⟩,Z2209,Z3465,Z5098⟩⟩⟩,⟨⟨⟨⟨Z141,Z5164,Z141,Z141⟩,⟨(R (R Z1146 u85 85) u118 118),Z6594,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,(R u48 Z2249 48),Z3589⟩,⟨⟨Z354,Z5484,Z354,Z354⟩,⟨Z1403,(R (R (R Z7110 u21 21) u85 85) u101 101),Z1403,Z1403⟩,(R u112 Z2480 112),Z3856⟩,⟨⟨Z628,Z5859,Z628,Z628⟩,⟨(R u96 Z1603 96),(R (R Z7569 u21 21) u85 85),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z3009,Z4355⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6224 u74 74),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1996,Z3325,Z4904⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5242,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1209 32),(R Z6696 u119 119),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u125 Z2331 125),Z3653⟩,⟨⟨(R u65 Z443 65),Z5581,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1450 96),(R (R (R Z7229 u21 21) u74 74) u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,Z2672,Z3881⟩,⟨⟨Z665,(R (R Z5982 u21 21) u85 85),Z665,Z665⟩,⟨(R u96 Z1650 96),(R (R Z7658 u21 21) u85 85),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z3061,Z4609⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z6300,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,Z2083,Z3394,Z4971⟩⟩,⟨⟨⟨Z276,Z5305,Z276,Z276⟩,⟨(R u89 Z1283 89),(R (R (R Z6824 u21 21) u85 85) u118 118),(R u89 Z1283 89),(R u89 Z1283 89)⟩,(R u112 Z2388 112),Z3756⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z5723,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1521 32),(R (R (R Z7338 u21 21) u85 85) u118 118),(R u32 Z1521 32),(R u32 Z1521 32)⟩,Z2797,Z4077⟩,⟨⟨(R Z719 u74 74),(R Z6070 u101 101),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u114 114),(R (R (R (R Z7678 u21 21) u85 85) u118 118) u119 119),(R (R u98 (R Z1763 u97 97) 98) u114 114),(R (R u98 (R Z1763 u97 97) 98) u114 114)⟩,(R u125 Z3147 125),Z4733⟩,⟨⟨Z1013,Z6394,Z1013,Z1013⟩,(R u98 Z2167 98),Z3436,Z5067⟩⟩,⟨⟨⟨Z320,Z5413,Z320,Z320⟩,⟨Z1348,(R (R Z6975 u21 21) u85 85),Z1348,Z1348⟩,(R u112 Z2433 112),Z3797⟩,⟨⟨Z567,Z5807,Z567,Z567⟩,⟨(R u96 Z1560 96),(R (R Z7428 u21 21) u85 85),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2958,Z4185⟩,⟨⟨Z747,(R (R Z6124 u21 21) u85 85),Z747,Z747⟩,(R Z1892 u53 53),(R Z3262 u119 119),Z4783⟩,⟨⟨Z1034,(R (R Z6470 u21 21) u85 85),Z1034,Z1034⟩,Z2223,Z3495,Z5107⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),Z5141,(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9),(R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9)⟩,⟨Z1040,(R (R (R Z6480 u21 21) u85 85) u119 119),Z1040,Z1040⟩,Z2230,Z3503⟩,⟨⟨Z335,Z5439,Z335,Z335⟩,⟨(R Z1382 u25 25),(R Z7001 u101 101),(R Z1382 u25 25),(R Z1382 u25 25)⟩,(R u48 Z2466 48),Z3821⟩,⟨⟨Z590,Z5815,Z590,Z590⟩,⟨(R u32 Z1575 32),(R Z7457 u119 119),(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2985,Z4229⟩,⟨⟨Z774,(R Z6156 u119 119),Z774,Z774⟩,Z1924,(R u48 (R u32 Z3284 32) 48),Z4809⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5185,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1170 u21 21),(R Z6618 u101 101),(R Z1170 u21 21),(R Z1170 u21 21)⟩,(R u112 Z2269 112),Z3616⟩,⟨⟨Z378,Z5501,Z378,Z378⟩,⟨(R u32 Z1419 32),(R (R Z7115 u21 21) u85 85),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u112 Z2485 112),Z3863⟩,⟨⟨(R Z644 u9 9),Z5869,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1608 96),(R (R (R Z7574 u21 21) u85 85) u119 119),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z3032,Z4409⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z6258,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,(R u48 Z2035 48),Z3333,Z4916⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5267,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1229 96),(R Z6749 u74 74),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u48 Z2349 48),Z3666⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z5603,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R u96 Z1458 96),(R (R (R (R Z7234 u21 21) u74 74) u85 85) u119 119),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R (R Z2679 u100 100) u115 115),Z4033⟩,⟨⟨Z670,Z6002,Z670,Z670⟩,⟨(R u96 Z1655 96),(R (R (R Z7664 u21 21) u85 85) u101 101),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z3080,Z4661⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R Z6318 u101 101),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,Z2110,Z3413,Z5054⟩⟩,⟨⟨⟨Z289,(R Z5317 u100 100),Z289,Z289⟩,⟨(R (R u89 (R Z1304 u81 81) 89) u121 121),(R (R Z6859 u101 101) u119 119),(R (R u89 (R Z1304 u81 81) 89) u121 121),(R (R u89 (R Z1304 u81 81) 89) u121 121)⟩,(R u48 Z2404 48),Z3762⟩,⟨⟨Z541,Z5746,Z541,Z541⟩,⟨(R u32 Z1533 32),(R Z7370 u101 101),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R (R Z2813 u51 51) u53 53),Z4105⟩,⟨⟨Z735,Z6094,Z735,Z735⟩,⟨(R (R Z1791 u3 3) u51 51),(R Z7770 u101 101),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,Z3176,Z4750⟩,⟨⟨Z1019,(R Z6418 u101 101),Z1019,Z1019⟩,(R Z2185 u74 74),Z3452,Z5072⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z5145,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R Z1116 u21 21),(R (R Z6488 u21 21) u85 85),(R Z1116 u21 21),(R Z1116 u21 21)⟩,Z2236,Z3510⟩,⟨⟨Z342,(R Z5472 u100 100),Z342,Z342⟩,⟨Z1395,(R Z7064 u119 119),Z1395,Z1395⟩,(R u112 Z2473 112),Z3830⟩,⟨⟨(R Z614 u74 74),Z5832,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u32 Z1580 32),(R (R (R Z7504 u21 21) u85 85) u101 101),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R (R Z2994 u114 114) u121 121),Z4297⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R (R Z6186 u21 21) u74 74) u85 85),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u98 Z1963 98),(R u112 (R u96 Z3310 96) 112),Z4877⟩⟩,⟨⟨⟨(R Z188 u67 67),Z5203,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R (R Z1196 u85 85) u119 119),Z6646,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,(R u112 Z2281 112),Z3620⟩,⟨⟨Z385,Z5506,Z385,Z385⟩,⟨(R u32 Z1430 32),(R Z7145 u101 101),(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2645,Z3873⟩,⟨⟨Z652,(R Z5887 u74 74),Z652,Z652⟩,⟨(R u96 Z1643 96),(R Z7609 u101 101),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R (R Z3047 u115 115) u121 121),Z4501⟩,⟨⟨(R Z930 u81 81),Z6272,(R Z930 u81 81),(R Z930 u81 81)⟩,(R u48 Z2050 48),Z3341,Z4932⟩⟩,⟨⟨⟨Z247,Z5283,Z247,Z247⟩,⟨(R u96 Z1238 96),(R Z6789 u119 119),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R u48 Z2364 48),Z3699⟩,⟨⟨Z478,Z5649,Z478,Z478⟩,⟨(R u89 Z1498 89),(R Z7303 u119 119),(R u89 Z1498 89),(R u89 Z1498 89)⟩,Z2754,Z4053⟩,⟨⟨Z678,Z6030,Z678,Z678⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z7669 u21 21) u85 85) u119 119),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z3101,Z4709⟩,⟨⟨Z992,Z6340,Z992,Z992⟩,(R (R Z2133 u97 97) u121 121),Z3420,Z5060⟩⟩,⟨⟨⟨Z296,Z5336,Z296,Z296⟩,⟨Z1326,(R (R (R Z6905 u21 21) u74 74) u85 85),Z1326,Z1326⟩,(R u48 Z2409 48),Z3767⟩,⟨⟨Z557,(R Z5765 u100 100),Z557,Z557⟩,⟨(R u96 Z1547 96),Z7377,(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2856,Z4121⟩,⟨⟨Z739,Z6106,Z739,Z739⟩,⟨Z1828,(R (R Z7804 u101 101) u119 119),Z1828,Z1828⟩,(R u125 Z3191 125),Z4757⟩,⟨⟨Z1024,Z6444,Z1024,Z1024⟩,Z2203,Z3458,Z5091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),(R Z5156 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1143 u85 85) u118 118),(R Z6584 u118 118),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,Z2240,Z3540⟩,⟨⟨(R Z351 u67 67),Z5478,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u89 Z1400 89),(R (R Z7095 u21 21) u85 85),(R u89 Z1400 89),(R u89 Z1400 89)⟩,(R u112 Z2477 112),Z3852⟩,⟨⟨Z621,Z5836,Z621,Z621⟩,⟨(R u96 Z1600 96),(R (R (R Z7508 u21 21) u85 85) u119 119),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2999,Z4337⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6206 u74 74),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z1989,Z3321,Z4898⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),Z5221,(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,⟨Z1201,(R (R Z6676 u118 118) u119 119),Z1201,Z1201⟩,Z2310,Z3647⟩,⟨⟨Z403,Z5562,Z403,Z403⟩,⟨(R u96 Z1444 96),(R (R Z7198 u74 74) u119 119),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R (R Z2650 u50 50) u51 51),Z3877⟩,⟨⟨Z658,Z5958,Z658,Z658⟩,⟨(R u96 Z1647 96),(R (R (R Z7655 u21 21) u85 85) u118 118),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z3052,Z4541⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z6284,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,(R u112 Z2070 112),Z3380,Z4961⟩⟩,⟨⟨⟨Z267,Z5298,Z267,Z267⟩,⟨(R u96 Z1245 96),(R (R (R Z6821 u21 21) u85 85) u101 101),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u112 Z2385 112),Z3706⟩,⟨⟨Z512,Z5706,Z512,Z512⟩,⟨(R u125 (R u89 Z1511 89) 125),(R (R (R Z7335 u21 21) u85 85) u101 101),(R u125 (R u89 Z1511 89) 125),(R u125 (R u89 Z1511 89) 125)⟩,(R (R Z2759 u50 50) u53 53),Z4065⟩,⟨⟨Z697,Z6048,Z697,Z697⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u114 114),(R (R (R Z7674 u21 21) u85 85) u119 119),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u114 114),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u114 114)⟩,(R u125 (R u117 Z3139 117) 125),Z4717⟩,⟨⟨Z1010,(R (R Z6354 u21 21) u85 85),Z1010,Z1010⟩,Z2146,Z3428,Z5064⟩⟩,⟨⟨⟨Z300,Z5386,Z300,Z300⟩,⟨(R u89 Z1338 89),(R (R Z6959 u21 21) u85 85),(R u89 Z1338 89),(R u89 Z1338 89)⟩,(R u112 Z2430 112),Z3774⟩,⟨⟨(R Z563 u67 67),(R Z5788 u100 100),(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1557 96),(R (R Z7425 u21 21) u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R (R Z2890 u118 118) u119 119),Z4165⟩,⟨⟨Z743,Z6118,Z743,Z743⟩,Z1873,(R Z3234 u61 61),Z4769⟩,⟨⟨Z1029,(R (R (R Z6464 u21 21) u85 85) u101 101),Z1029,Z1029⟩,Z2217,Z3488,Z5100⟩⟩⟩,⟨⟨⟨⟨Z158,Z5166,Z158,Z158⟩,⟨(R Z1147 u118 118),(R Z6602 u101 101),(R Z1147 u118 118),(R Z1147 u118 118)⟩,(R u48 Z2255 48),Z3596⟩,⟨⟨Z356,Z5485,Z356,Z356⟩,⟨Z1404,(R (R Z7111 u21 21) u85 85),Z1404,Z1404⟩,(R u112 Z2481 112),Z3859⟩,⟨⟨Z634,Z5860,Z634,Z634⟩,⟨(R u96 Z1604 96),(R (R (R Z7570 u21 21) u85 85) u101 101),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z3018,Z4357⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6226 u74 74),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2010,Z3326,Z4906⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5253,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1212 32),Z6702,(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u125 Z2333 125),Z3660⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z5582,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u96 Z1451 96),(R (R (R (R Z7230 u21 21) u74 74) u85 85) u101 101),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R (R (R Z2675 u100 100) u114 114) u115 115),Z3883⟩,⟨⟨Z666,(R (R Z5984 u21 21) u85 85),Z666,Z666⟩,⟨(R u96 Z1651 96),(R (R (R Z7660 u21 21) u85 85) u101 101),(R u96 Z1651 96),(R u96 Z1651 96)⟩,Z3068,Z4633⟩,⟨⟨(R (R Z960 u3 3) u51 51),(R (R Z6302 u21 21) u85 85),(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,(R Z2105 u9 9),Z3395,Z5007⟩⟩,⟨⟨⟨Z277,Z5306,Z277,Z277⟩,⟨(R u89 Z1286 89),(R (R (R Z6825 u21 21) u85 85) u119 119),(R u89 Z1286 89),(R u89 Z1286 89)⟩,(R u112 Z2389 112),Z3758⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z5733,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1522 32),(R (R (R Z7339 u21 21) u85 85) u119 119),(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z2807,(R Z4081 u100 100)⟩,⟨⟨(R Z720 u74 74),Z6074,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1765,(R (R (R Z7679 u21 21) u85 85) u118 118),Z1765,Z1765⟩,(R u125 (R u117 Z3151 117) 125),Z4736⟩,⟨⟨Z1015,(R (R Z6401 u21 21) u85 85),Z1015,Z1015⟩,Z2168,Z3437,Z5068⟩⟩,⟨⟨⟨(R Z321 u3 3),Z5414,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R Z1359 u74 74),(R (R Z6976 u21 21) u85 85),(R Z1359 u74 74),(R Z1359 u74 74)⟩,(R u112 Z2434 112),Z3810⟩,⟨⟨Z568,Z5809,Z568,Z568⟩,⟨(R u96 Z1561 96),(R (R (R Z7429 u21 21) u85 85) u118 118),(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2959,Z4189⟩,⟨⟨Z748,Z6134,Z748,Z748⟩,Z1893,Z3264,Z4795⟩,⟨⟨Z1036,(R (R Z6472 u21 21) u85 85),Z1036,Z1036⟩,Z2226,Z3496,Z5116⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5142,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1041,(R (R Z6482 u21 21) u85 85),Z1041,Z1041⟩,Z2231,Z3505⟩,⟨⟨Z336,Z5450,Z336,Z336⟩,⟨(R u89 Z1388 89),(R Z7005 u119 119),(R u89 Z1388 89),(R u89 Z1388 89)⟩,(R u48 Z2467 48),Z3823⟩,⟨⟨Z591,Z5816,Z591,Z591⟩,⟨(R u32 Z1576 32),(R (R Z7463 u101 101) u118 118),(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2988,Z4241⟩,⟨⟨Z775,Z6158,Z775,Z775⟩,Z1927,(R u112 (R u96 Z3300 96) 112),Z4812⟩⟩,⟨⟨⟨Z179,Z5186,Z179,Z179⟩,⟨Z1180,(R Z6622 u101 101),Z1180,Z1180⟩,(R u112 Z2274 112),Z3617⟩,⟨⟨Z379,Z5503,Z379,Z379⟩,⟨(R u32 Z1420 32),(R (R Z7116 u21 21) u85 85),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u112 Z2487 112),Z3864⟩,⟨⟨Z645,Z5870,Z645,Z645⟩,⟨(R u32 Z1628 32),(R (R Z7575 u21 21) u85 85),(R u32 Z1628 32),(R u32 Z1628 32)⟩,Z3035,Z4417⟩,⟨⟨Z920,(R Z6262 u101 101),Z920,Z920⟩,(R u48 Z2041 48),Z3335,Z4920⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5272 u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 Z1232 96),(R (R (R Z6752 u21 21) u74 74) u85 85),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u48 Z2351 48),Z3668⟩,⟨⟨Z471,Z5621,Z471,Z471⟩,⟨Z1466,(R (R (R Z7235 u21 21) u74 74) u85 85),Z1466,Z1466⟩,Z2748,Z4037⟩,⟨⟨Z671,Z6008,Z671,Z671⟩,⟨(R u96 Z1656 96),(R (R (R Z7665 u21 21) u85 85) u101 101),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z3086,Z4673⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z6320 u101 101),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,Z2113,Z3415,Z5057⟩⟩,⟨⟨⟨Z293,Z5318,Z293,Z293⟩,⟨(R (R u89 (R Z1305 u81 81) 89) u121 121),(R (R Z6889 u21 21) u85 85),(R (R u89 (R Z1305 u81 81) 89) u121 121),(R (R u89 (R Z1305 u81 81) 89) u121 121)⟩,(R u48 Z2405 48),Z3763⟩,⟨⟨Z544,Z5749,Z544,Z544⟩,⟨(R u32 Z1534 32),(R Z7371 u101 101),(R u32 Z1534 32),(R u32 Z1534 32)⟩,Z2840,Z4109⟩,⟨⟨Z736,Z6096,Z736,Z736⟩,⟨(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115),(R (R Z7772 u101 101) u119 119),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u115 115)⟩,(R Z3181 u61 61),Z4751⟩,⟨⟨Z1021,Z6424,Z1021,Z1021⟩,Z2189,Z3454,Z5073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5146,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1133,(R Z6570 u101 101),Z1133,Z1133⟩,Z2237,Z3512⟩,⟨⟨(R Z347 u67 67),Z5473,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u89 Z1397 89),Z7069,(R u89 Z1397 89),(R u89 Z1397 89)⟩,(R u112 Z2474 112),Z3842⟩,⟨⟨Z616,Z5833,Z616,Z616⟩,⟨(R u32 Z1581 32),(R (R Z7505 u21 21) u85 85),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R (R Z2996 u114 114) u121 121),Z4301⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R (R Z6188 u21 21) u74 74) u85 85),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u98 Z1968 98),Z3317,Z4879⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z5211,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨(R (R Z1197 u85 85) u119 119),Z6648,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,(R u112 Z2287 112),Z3642⟩,⟨⟨Z395,Z5508,Z395,Z395⟩,⟨(R u32 Z1431 32),(R Z7153 u118 118),(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2646,Z3874⟩,⟨⟨Z653,(R (R Z5906 u21 21) u85 85),Z653,Z653⟩,⟨(R u96 Z1644 96),(R (R (R Z7652 u21 21) u85 85) u101 101),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R (R Z3049 u115 115) u121 121),Z4509⟩,⟨⟨(R (R Z931 u81 81) u114 114),(R Z6274 u118 118),(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,(R u112 Z2058 112),Z3359,Z4936⟩⟩,⟨⟨⟨Z261,Z5286,Z261,Z261⟩,⟨(R u96 Z1241 96),(R (R Z6794 u21 21) u85 85),(R u96 Z1241 96),(R u96 Z1241 96)⟩,(R u112 Z2376 112),Z3701⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z5658,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u125 (R u89 Z1499 89) 125),(R (R Z7308 u21 21) u85 85),(R u125 (R u89 Z1499 89) 125),(R u125 (R u89 Z1499 89) 125)⟩,(R (R Z2755 u50 50) u53 53),Z4057⟩,⟨⟨Z679,(R Z6036 u74 74),Z679,Z679⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7670 u21 21) u85 85),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z3103,Z4711⟩,⟨⟨Z993,Z6342,Z993,Z993⟩,(R (R Z2134 u97 97) u121 121),Z3422,Z5061⟩⟩,⟨⟨⟨Z297,Z5368,Z297,Z297⟩,⟨Z1327,(R (R Z6920 u21 21) u85 85),Z1327,Z1327⟩,(R u48 Z2411 48),Z3769⟩,⟨⟨(R Z559 u67 67),(R Z5778 u100 100),(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1548 96),Z7381,(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2865,Z4131⟩,⟨⟨Z740,Z6110,Z740,Z740⟩,⟨Z1837,(R Z7806 u101 101),Z1837,Z1837⟩,(R Z3210 u118 118),Z4760⟩,⟨⟨Z1025,(R (R Z6458 u21 21) u85 85),Z1025,Z1025⟩,Z2204,Z3460,Z5093⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z5161,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R (R Z1144 u85 85) u118 118),(R Z6586 u119 119),(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,Z2241,Z3572⟩,⟨⟨(R Z352 u67 67),Z5479,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u89 Z1401 89),(R Z7099 u101 101),(R u89 Z1401 89),(R u89 Z1401 89)⟩,(R u112 Z2478 112),Z3854⟩,⟨⟨Z622,Z5849,Z622,Z622⟩,⟨(R u96 Z1601 96),(R (R Z7509 u21 21) u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z3005,Z4343⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6208 u74 74),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z1990,Z3322,Z4900⟩⟩,⟨⟨⟨Z194,Z5227,Z194,Z194⟩,⟨(R u32 Z1203 32),(R Z6680 u118 118),(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2313,Z3649⟩,⟨⟨Z404,Z5563,Z404,Z404⟩,⟨(R u96 Z1445 96),(R (R (R Z7203 u21 21) u74 74) u85 85),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R (R Z2651 u50 50) u51 51),Z3878⟩,⟨⟨Z659,(R Z5962 u74 74),Z659,Z659⟩,⟨(R u96 Z1648 96),(R (R (R Z7656 u21 21) u85 85) u119 119),(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z3054,(R Z4565 u100 100)⟩,⟨⟨Z936,Z6286,Z936,Z936⟩,(R u112 Z2071 112),Z3385,Z4962⟩⟩,⟨⟨⟨(R Z269 u2 2),Z5303,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u96 Z1247 96),(R (R Z6822 u21 21) u85 85),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u112 Z2386 112),Z3708⟩,⟨⟨Z518,(R Z5712 u100 100),Z518,Z518⟩,⟨Z1519,(R (R Z7336 u21 21) u85 85),Z1519,Z1519⟩,Z2795,Z4069⟩,⟨⟨Z706,(R (R Z6054 u21 21) u85 85),Z706,Z706⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u114 114),(R (R Z7675 u21 21) u85 85),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u114 114),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u114 114)⟩,(R u125 (R u117 Z3140 117) 125),Z4721⟩,⟨⟨Z1011,(R (R Z6355 u21 21) u85 85),Z1011,Z1011⟩,Z2159,Z3433,Z5065⟩⟩,⟨⟨⟨Z308,Z5393,Z308,Z308⟩,⟨(R u89 Z1340 89),(R (R Z6973 u21 21) u85 85),(R u89 Z1340 89),(R u89 Z1340 89)⟩,(R u112 Z2431 112),Z3793⟩,⟨⟨(R Z564 u67 67),Z5792,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1558 96),(R (R (R Z7426 u21 21) u85 85) u101 101),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R Z2892 u118 118),Z4177⟩,⟨⟨Z745,Z6120,Z745,Z745⟩,Z1880,(R Z3235 u61 61),Z4778⟩,⟨⟨Z1030,(R (R Z6466 u21 21) u85 85),Z1030,Z1030⟩,Z2218,Z3489,Z5101⟩⟩⟩,⟨⟨⟨⟨Z159,Z5173,Z159,Z159⟩,⟨Z1148,(R Z6606 u101 101),Z1148,Z1148⟩,(R u48 Z2259 48),Z3613⟩,⟨⟨Z357,Z5493,Z357,Z357⟩,⟨Z1411,(R (R Z7112 u21 21) u85 85),Z1411,Z1411⟩,(R u112 Z2482 112),Z3860⟩,⟨⟨(R Z639 u9 9),Z5861,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1605 96),(R (R Z7571 u21 21) u85 85),(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R (R Z3023 u51 51) u57 57),Z4363⟩,⟨⟨Z883,Z6236,Z883,Z883⟩,(R (R Z2024 u101 101) u119 119),Z3327,Z4910⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5263,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1215 32),(R (R Z6719 u21 21) u85 85),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u125 Z2337 125),Z3661⟩,⟨⟨(R u65 Z447 65),Z5583,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1452 96),(R (R (R Z7231 u21 21) u74 74) u85 85),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R (R Z2676 u114 114) u115 115),Z3885⟩,⟨⟨Z667,Z5994,Z667,Z667⟩,⟨(R u96 Z1652 96),(R (R (R Z7661 u21 21) u85 85) u101 101),(R u96 Z1652 96),(R u96 Z1652 96)⟩,Z3075,Z4637⟩,⟨⟨(R (R Z962 u3 3) u51 51),(R (R Z6304 u21 21) u85 85),(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,(R (R Z2107 u9 9) u57 57),Z3397,Z5030⟩⟩,⟨⟨⟨Z283,Z5307,Z283,Z283⟩,⟨(R u89 Z1292 89),(R (R Z6826 u21 21) u85 85),(R u89 Z1292 89),(R u89 Z1292 89)⟩,(R u112 Z2390 112),Z3759⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5743,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1523 32),(R (R Z7340 u21 21) u85 85),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R (R Z2809 u51 51) u53 53),Z4093⟩,⟨⟨Z721,Z6076,Z721,Z721⟩,⟨Z1770,(R (R (R Z7680 u21 21) u85 85) u118 118),Z1770,Z1770⟩,(R u125 (R Z3154 u121 121) 125),Z4742⟩,⟨⟨Z1016,(R (R Z6402 u21 21) u85 85),Z1016,Z1016⟩,(R u98 Z2170 98),Z3441,Z5069⟩⟩,⟨⟨⟨(R Z326 u3 3),Z5415,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1360,(R (R (R Z6978 u21 21) u85 85) u119 119),Z1360,Z1360⟩,(R u112 Z2436 112),Z3813⟩,⟨⟨Z573,Z5811,Z573,Z573⟩,⟨Z1572,(R (R (R Z7430 u21 21) u85 85) u119 119),Z1572,Z1572⟩,(R (R Z2970 u50 50) u57 57),Z4197⟩,⟨⟨Z761,(R Z6138 u101 101),Z761,Z761⟩,(R Z1894 u53 53),(R u48 (R u32 Z3274 32) 48),Z4799⟩,⟨⟨Z1037,(R (R (R Z6474 u21 21) u85 85) u118 118),Z1037,Z1037⟩,Z2227,Z3498,Z5122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5143,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1095,(R (R Z6484 u21 21) u85 85),Z1095,Z1095⟩,Z2232,Z3506⟩,⟨⟨Z340,Z5455,Z340,Z340⟩,⟨(R u89 Z1389 89),(R (R (R Z7041 u21 21) u74 74) u85 85),(R u89 Z1389 89),(R u89 Z1389 89)⟩,(R u48 Z2471 48),Z3824⟩,⟨⟨(R Z612 u74 74),Z5824,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1578 32),(R (R Z7489 u21 21) u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2991,Z4249⟩,⟨⟨Z777,Z6160,Z777,Z777⟩,Z1932,(R u112 (R u96 Z3306 96) 112),Z4854⟩⟩,⟨⟨⟨Z181,Z5187,Z181,Z181⟩,⟨Z1191,Z6632,Z1191,Z1191⟩,(R u112 Z2275 112),Z3618⟩,⟨⟨Z380,Z5504,Z380,Z380⟩,⟨(R u32 Z1425 32),(R Z7137 u101 101),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R (R (R (R (R u49 Z2505 49) u50 50) u51 51) u53 53) u57 57),Z3866⟩,⟨⟨Z650,Z5871,Z650,Z650⟩,⟨(R u32 Z1629 32),(R (R Z7576 u21 21) u85 85),(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z3044,Z4445⟩,⟨⟨Z923,Z6266,Z923,Z923⟩,(R u48 Z2047 48),Z3337,Z4926⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z5276 u100 100),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u96 Z1235 96),(R (R Z6756 u74 74) u101 101),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u48 Z2360 48),Z3670⟩,⟨⟨Z472,Z5624,Z472,Z472⟩,⟨(R (R (R Z1488 u21 21) u25 25) u61 61),(R (R (R Z7236 u21 21) u74 74) u85 85),(R (R (R Z1488 u21 21) u25 25) u61 61),(R (R (R Z1488 u21 21) u25 25) u61 61)⟩,Z2749,Z4045⟩,⟨⟨Z676,(R Z6012 u118 118),Z676,Z676⟩,⟨(R u96 Z1657 96),(R (R Z7667 u21 21) u85 85),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z3087,Z4681⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z6328,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,Z2116,Z3417,Z5058⟩⟩,⟨⟨⟨Z294,Z5323,Z294,Z294⟩,⟨(R (R u89 (R Z1306 u81 81) 89) u121 121),(R Z6893 u101 101),(R (R u89 (R Z1306 u81 81) 89) u121 121),(R (R u89 (R Z1306 u81 81) 89) u121 121)⟩,(R u48 Z2407 48),Z3764⟩,⟨⟨Z545,(R Z5760 u100 100),Z545,Z545⟩,⟨(R u32 Z1535 32),(R Z7374 u101 101),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2841,Z4113⟩,⟨⟨Z737,(R Z6102 u74 74),Z737,Z737⟩,⟨(R (R (R (R Z1815 u67 67) u97 97) u100 100) u115 115),(R (R Z7787 u118 118) u119 119),(R (R (R (R Z1815 u67 67) u97 97) u100 100) u115 115),(R (R (R (R Z1815 u67 67) u97 97) u100 100) u115 115)⟩,(R Z3182 u61 61),Z4753⟩,⟨⟨Z1022,(R Z6436 u119 119),Z1022,Z1022⟩,Z2193,Z3455,Z5077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5147,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1138,(R Z6572 u101 101),Z1138,Z1138⟩,Z2238,Z3531⟩,⟨⟨(R Z348 u67 67),Z5476,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u89 Z1398 89),(R (R Z7070 u21 21) u85 85),(R u89 Z1398 89),(R u89 Z1398 89)⟩,(R u112 Z2475 112),Z3847⟩,⟨⟨(R Z617 u74 74),Z5834,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1582 32),(R (R Z7506 u21 21) u85 85),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R (R Z2997 u114 114) u121 121),Z4327⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6198 u74 74),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R (R Z1974 u101 101) u118 118),Z3319,Z4888⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z5213,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,⟨(R (R Z1198 u85 85) u119 119),(R Z6656 u118 118),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,Z2295,Z3644⟩,⟨⟨Z398,Z5551,Z398,Z398⟩,⟨(R u32 Z1432 32),(R (R (R Z7176 u21 21) u74 74) u85 85),(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2647,Z3875⟩,⟨⟨Z656,Z5946,Z656,Z656⟩,⟨(R u96 Z1645 96),(R (R Z7653 u21 21) u85 85),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R Z3050 u115 115),Z4529⟩,⟨⟨(R (R Z932 u81 81) u114 114),(R Z6278 u119 119),(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,(R u112 Z2064 112),Z3372,Z4948⟩⟩,⟨⟨⟨Z262,Z5288,Z262,Z262⟩,⟨(R u96 Z1242 96),(R (R Z6806 u21 21) u85 85),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R u112 Z2377 112),Z3703⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R Z5671 u100 100),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u89 Z1504 89),(R (R Z7320 u21 21) u85 85),(R u89 Z1504 89),(R u89 Z1504 89)⟩,(R (R Z2756 u50 50) u53 53),Z4061⟩,⟨⟨Z680,Z6040,Z680,Z680⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7671 u21 21) u85 85),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z3104,Z4713⟩,⟨⟨Z999,Z6344,Z999,Z999⟩,(R (R Z2135 u97 97) u121 121),Z3424,Z5062⟩⟩,⟨⟨⟨Z298,(R Z5374 u100 100),Z298,Z298⟩,⟨(R u89 Z1335 89),(R (R Z6934 u21 21) u85 85),(R u89 Z1335 89),(R u89 Z1335 89)⟩,(R u112 Z2428 112),Z3771⟩,⟨⟨(R Z560 u67 67),(R Z5784 u100 100),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1549 96),(R (R Z7399 u21 21) u85 85),(R u96 Z1549 96),(R u96 Z1549 96)⟩,Z2885,Z4137⟩,⟨⟨Z741,Z6112,Z741,Z741⟩,(R Z1840 u34 34),Z3211,Z4763⟩,⟨⟨Z1027,(R (R Z6460 u21 21) u85 85),Z1027,Z1027⟩,Z2205,Z3462,Z5097⟩⟩⟩,⟨⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z5163,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R (R Z1145 u85 85) u118 118),(R Z6588 u119 119),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,(R u48 Z2248 48),Z3575⟩,⟨⟨Z353,Z5480,Z353,Z353⟩,⟨(R u89 Z1402 89),(R (R Z7109 u21 21) u85 85),(R u89 Z1402 89),(R u89 Z1402 89)⟩,(R u112 Z2479 112),Z3855⟩,⟨⟨Z627,Z5857,Z627,Z627⟩,⟨(R u96 Z1602 96),(R (R Z7510 u21 21) u85 85),(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z3006,Z4353⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6212 u74 74),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z1993,Z3323,Z4901⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5230,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1206 32),(R Z6692 u119 119),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u125 Z2327 125),Z3651⟩,⟨⟨Z405,Z5564,Z405,Z405⟩,⟨(R u96 Z1446 96),(R (R (R Z7215 u21 21) u74 74) u85 85),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R (R Z2652 u50 50) u51 51),Z3880⟩,⟨⟨Z660,(R Z5964 u74 74),Z660,Z660⟩,⟨(R u96 Z1649 96),(R (R Z7657 u21 21) u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z3056,(R Z4577 u100 100)⟩,⟨⟨Z941,Z6288,Z941,Z941⟩,(R u112 Z2076 112),Z3393,Z4965⟩⟩,⟨⟨⟨(R Z270 u2 2),Z5304,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R u89 Z1281 89),(R (R Z6823 u21 21) u85 85),(R u89 Z1281 89),(R u89 Z1281 89)⟩,(R u112 Z2387 112),Z3710⟩,⟨⟨Z519,Z5721,Z519,Z519⟩,⟨(R u32 Z1520 32),(R (R Z7337 u21 21) u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2796,Z4073⟩,⟨⟨(R Z718 u74 74),(R (R Z6056 u21 21) u85 85),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R (R (R u98 (R Z1762 u97 97) 98) u100 100) u114 114),(R (R Z7676 u21 21) u85 85),(R (R (R u98 (R Z1762 u97 97) 98) u100 100) u114 114),(R (R (R u98 (R Z1762 u97 97) 98) u100 100) u114 114)⟩,(R u125 (R u117 Z3146 117) 125),Z4725⟩,⟨⟨Z1012,(R (R Z6356 u21 21) u85 85),Z1012,Z1012⟩,(R u98 Z2164 98),Z3434,Z5066⟩⟩,⟨⟨⟨Z309,Z5394,Z309,Z309⟩,⟨(R u89 Z1342 89),(R (R (R Z6974 u21 21) u85 85) u101 101),(R u89 Z1342 89),(R u89 Z1342 89)⟩,(R u112 Z2432 112),Z3794⟩,⟨⟨Z565,Z5794,Z565,Z565⟩,⟨(R u96 Z1559 96),(R (R Z7427 u21 21) u85 85),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2946,Z4181⟩,⟨⟨Z746,(R (R Z6122 u21 21) u85 85),Z746,Z746⟩,Z1886,(R u125 Z3250 125),Z4779⟩,⟨⟨Z1031,(R (R Z6468 u21 21) u85 85),Z1031,Z1031⟩,Z2219,Z3491,Z5104⟩⟩⟩,⟨⟨⟨⟨Z160,Z5183,Z160,Z160⟩,⟨Z1167,(R (R Z6614 u101 101) u119 119),Z1167,Z1167⟩,(R u48 Z2260 48),Z3614⟩,⟨⟨Z375,Z5498,Z375,Z375⟩,⟨Z1413,(R (R (R Z7113 u21 21) u85 85) u118 118),Z1413,Z1413⟩,(R u112 Z2483 112),Z3861⟩,⟨⟨(R Z640 u9 9),Z5864,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u96 Z1606 96),(R (R Z7572 u21 21) u85 85),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R (R Z3025 u51 51) u57 57),Z4389⟩,⟨⟨(R (R Z906 u2 2) u50 50),(R (R Z6246 u21 21) u85 85),(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,(R Z2025 u101 101),Z3328,Z4912⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5265,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u32 Z1218 32),(R (R Z6736 u21 21) u85 85),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u125 Z2340 125),Z3663⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z5584,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨(R u96 Z1456 96),(R (R (R Z7232 u21 21) u74 74) u85 85),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R (R (R Z2677 u100 100) u114 114) u115 115),Z3886⟩,⟨⟨Z668,(R Z5998 u101 101),Z668,Z668⟩,⟨(R u96 Z1653 96),(R (R (R (R Z7662 u21 21) u85 85) u101 101) u118 118),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z3077,Z4645⟩,⟨⟨Z967,Z6314,Z967,Z967⟩,(R (R Z2108 u9 9) u57 57),Z3399,Z5051⟩⟩,⟨⟨⟨Z286,Z5309,Z286,Z286⟩,⟨(R u89 (R Z1301 u81 81) 89),(R (R Z6827 u21 21) u85 85),(R u89 (R Z1301 u81 81) 89),(R u89 (R Z1301 u81 81) 89)⟩,(R u48 Z2402 48),Z3760⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z5744,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1531 32),(R (R Z7341 u21 21) u85 85),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R (R Z2810 u51 51) u53 53),Z4097⟩,⟨⟨(R Z723 u74 74),Z6080,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R Z1788 u3 3) u51 51),(R (R (R Z7682 u21 21) u85 85) u119 119),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,Z3158,Z4745⟩,⟨⟨Z1017,(R (R Z6403 u21 21) u85 85),Z1017,Z1017⟩,(R u98 Z2176 98),Z3445,Z5070⟩⟩,⟨⟨⟨Z329,Z5427,Z329,Z329⟩,⟨Z1380,(R (R Z6979 u21 21) u85 85),Z1380,Z1380⟩,(R u112 Z2437 112),Z3818⟩,⟨⟨Z574,Z5813,Z574,Z574⟩,⟨(R u32 Z1573 32),(R (R Z7431 u21 21) u85 85),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R (R Z2971 u50 50) u57 57),Z4205⟩,⟨⟨Z771,Z6142,Z771,Z771⟩,(R Z1896 u53 53),(R u48 (R u32 Z3280 32) 48),Z4804⟩,⟨⟨Z1038,(R (R (R Z6476 u21 21) u85 85) u118 118),Z1038,Z1038⟩,Z2228,Z3500,Z5127⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20826 ok20826)
