import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s40866 : Store4 := (node (node (node (node (node (node (lf 2113540) (lf 3162391) (lf 909809593067159572) (lf 2113540)) (node (lf 86441664369572614550798350) (lf 963870386754863158) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 17114325179) (lf 9372080983420424912926) (lf 17114325179) (lf 17114325179)) (node (lf 50033349713947) (lf 108860308766762) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 42333143965709) (lf 3547567) (lf 7748380190965030502422) (lf 42333143965709)) (node (lf 10920724719606218129416) (lf 6862891436130552741904) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 14027399367) (lf 9372026963314640552008) (lf 14027399367) (lf 14027399367)) (node (lf 663585) (lf 738665108095533064) (lf 663585) (lf 663585))) (node (node (lf 79724190736521) (lf 3506553) (lf 8781397866791225835556) (lf 79724190736521)) (node (lf 3288719377) (lf 9371648634557661675544) (lf 3288719377) (lf 3288719377)) (node (lf 122609439695047) (lf 891789696731193356) (lf 122609439695047) (lf 122609439695047)) (node (lf 1080995317913600174) (lf 639588116256112652) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 119309428007063) (lf 1116982328255512604) (lf 1071967769371164722) (lf 119309428007063)) (node (lf 8120639541) (lf 9371765730346996776988) (lf 8120639541) (lf 8120639541)) (node (lf 14564368595) (lf 82466190925846) (lf 14564368595) (lf 14564368595)) (node (lf 207816154103866) (lf 747675606019375118) (lf 207816154103866) (lf 207816154103866)))) (node (node (node (lf 11208302727) (lf 3490077) (lf 1071946878649925652) (lf 11208302727)) (node (lf 1318945) (lf 954873083104755784) (lf 1318945) (lf 1318945)) (node (lf 1564861) (lf 8855364991469339918380) (lf 1564861) (lf 1564861)) (node (lf 6241869909) (lf 111055640870945) (lf 6241869909) (lf 6241869909))) (node (node (lf 112710479126669) (lf 3391821) (lf 9002902903167637831702) (lf 112710479126669)) (node (lf 1342104577880981547) (lf 7600770206279531741200) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 181425459019851) (lf 9372026973210245202010) (lf 181425459019851) (lf 181425459019851)) (node (lf 9445732885817342951584) (lf 7748308125674411048968) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 29139004497941) (lf 3383707) (lf 9002902910864219226148) (lf 29139004497941)) (node (lf 16174686377) (lf 6420223625954293252120) (lf 16174686377) (lf 16174686377)) (node (lf 1712209) (lf 693632416597884942) (lf 1712209) (lf 1712209)) (node (lf 2007157) (lf 6051207673089068548108) (lf 2007157) (lf 2007157))) (node (node (lf 87421711769747) (lf 900812295390167080) (lf 87421711769747) (lf 87421711769747)) (node (lf 4094124059) (lf 6420223629252828135454) (lf 4094124059) (lf 4094124059)) (node (lf 14564384979) (lf 747686059164614682) (lf 14564384979) (lf 14564384979)) (node (lf 1056893) (lf 6125012664882062114830) (lf 1056893) (lf 1056893)))) (node (node (node (lf 40134926016521) (lf 3506473) (lf 111055640870932) (lf 40134926016521)) (node (lf 3557105701) (lf 1080980469741125716) (lf 3557105701) (lf 3557105701)) (node (lf 14295867593) (lf 9371873826633658515502) (lf 14295867593) (lf 14295867593)) (node (lf 14832803997) (lf 1157555959674814538) (lf 14832803997) (lf 14832803997))) (node (node (lf 9961593105864873607183) (lf 3359063) (lf 747682203894595610) (lf 9961593105864873607183)) (node (lf 12684992677) (lf 7527055287578597376016) (lf 12684992677) (lf 12684992677)) (node (lf 14832738507) (lf 725162012505718792) (lf 14832738507) (lf 14832738507)) (node (lf 1958123) (lf 7453223270889304653832) (lf 1958123) (lf 1958123))) (node (node (lf 47830836387863) (lf 954852740864573456) (lf 1071947978161668134) (lf 47830836387863)) (node (lf 64325255864341) (lf 7379535382582227583000) (lf 64325255864341) (lf 64325255864341)) (node (lf 16174948557) (lf 1157555955648282638) (lf 16174948557) (lf 16174948557)) (node (lf 1117027414004367540) (lf 7305649320498383061004) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 8043618172539944263818) (lf 1116987276527599660) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4094124061) (lf 7379508364282998194206) (lf 4094124061) (lf 4094124061)) (node (lf 1777753) (lf 90162772344865) (lf 1777753) (lf 1777753)) (node (lf 3326211) (lf 747675606287958030) (lf 3326211) (lf 3326211)))) (node (node (node (lf 110512261243017) (lf 3195187) (lf 7305604289999667413014) (lf 110512261243017)) (node (lf 161631833538599) (lf 5829855753602429288464) (lf 161631833538599) (lf 161631833538599)) (node (lf 117661570236615) (lf 9372062982216054931510) (lf 117661570236615) (lf 117661570236615)) (node (lf 14967070927) (lf 7748263089678137262088) (lf 14967070927) (lf 14967070927))) (node (node (lf 113811198697607) (lf 3211631) (lf 1098962979258777626) (lf 113811198697607)) (node (lf 91277957943850287122137102) (lf 8043735258429244735504) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 52232104534087) (lf 1157559253780561928) (lf 52232104534087) (lf 52232104534087)) (node (lf 1957999) (lf 1098953083654062088) (lf 1957999) (lf 1957999))) (node (node (lf 6715326495144419672198) (lf 981874339165716504) (lf 134148203626538) (lf 6715326495144419672198)) (node (lf 93694038668630720082395158) (lf 7600770212876601507868) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 133605361377491) (lf 108856349040660) (lf 133605361377491) (lf 133605361377491)) (node (lf 2039929) (lf 1098955282677317644) (lf 2039929) (lf 2039929))) (node (node (lf 846764701413228684) (lf 819754099167117364) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 16980091053) (lf 7600977379558972555294) (lf 16980091053) (lf 16980091053)) (node (lf 16711885013) (lf 141298384584742) (lf 16711885013) (lf 16711885013)) (node (lf 3211535) (lf 1071934784022134798) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1204363) (lf 3375385) (lf 84665214124052) (lf 1204363)) (node (lf 122606218076311) (lf 1144014371850010678) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819226783) (lf 8043618178033072422952) (lf 12819226783) (lf 12819226783)) (node (lf 121510733373595) (lf 141300800765994) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 9887652997286160605188) (lf 3260743) (lf 891795194289405974) (lf 9887652997286160605188)) (node (lf 11342766245) (lf 7822122127965194256400) (lf 11342766245) (lf 11342766245)) (node (lf 1712329) (lf 9372026965513663807564) (lf 1712329) (lf 1712329)) (node (lf 1827025) (lf 891787497707831304) (lf 1827025) (lf 1827025))) (node (node (lf 114910844559503) (lf 3244411) (lf 909817289648717860) (lf 114910844559503)) (node (lf 7583703085) (lf 6641539518842936737816) (lf 7583703085) (lf 7583703085)) (node (lf 122609439694991) (lf 1157536164304470028) (lf 122609439694991) (lf 122609439694991)) (node (lf 1657395039200723024) (lf 9002650696090946486284) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 7969822190145161576584) (lf 783715955963707422) (lf 1099009158747635762) (lf 7969822190145161576584)) (node (lf 12416639157) (lf 9150422815860589019164) (lf 12416639157) (lf 12416639157)) (node (lf 16443416787) (lf 141297310908438) (lf 16443416787) (lf 16443416787)) (node (lf 14020102025498824769596) (lf 909805195020632078) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 13355835527) (lf 3473695) (lf 891803990382395412) (lf 13355835527)) (node (lf 270353) (lf 1144024267454660680) (lf 270353) (lf 270353)) (node (lf 2105535) (lf 9372080991117006307372) (lf 2105535) (lf 2105535)) (node (lf 6241820749) (lf 141303216980018) (lf 6241820749) (lf 6241820749))) (node (node (lf 918820095555379338) (lf 3440975) (lf 8781596017478249103382) (lf 918820095555379338)) (node (lf 1417261) (lf 9297870661063897497616) (lf 1417261) (lf 1417261)) (node (lf 1053962173398221003) (lf 9372081032898448162936) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16242262178) (lf 6125012661583527231496) (lf 16242262178) (lf 16242262178))) (node (node (lf 46732801155093) (lf 3539327) (lf 8781596025174830497828) (lf 46732801155093)) (node (lf 1378133375436881971) (lf 7600833261072361553944) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 5436465169) (lf 78068144414734) (lf 5436465169) (lf 5436465169)) (node (lf 66528305913909) (lf 7305586270103599759372) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 102814874558611) (lf 981877088682983464) (lf 102814874558611) (lf 102814874558611)) (node (lf 3959840811) (lf 6862963501421172195358) (lf 3959840811) (lf 3959840811)) (node (lf 14564384919) (lf 84671052791834) (lf 14564384919) (lf 14564384919)) (node (lf 2105597) (lf 7453178238191565750286) (lf 2105597) (lf 2105597)))) (node (node (node (lf 9740205152083120300036) (lf 3260715) (lf 909835981346619412) (lf 9740205152083120300036)) (node (lf 3020201989) (lf 1117010366271782998) (lf 3020201989) (lf 3020201989)) (node (lf 1736904) (lf 7822257255745224917044) (lf 1736904) (lf 1736904)) (node (lf 1826911) (lf 1098993768604794962) (lf 1826911) (lf 1826911))) (node (node (lf 113809185431691) (lf 3539287) (lf 8781397861293667696666) (lf 113809185431691)) (node (lf 1433647) (lf 6863008529720864587792) (lf 1433647) (lf 1433647)) (node (lf 13758980237) (lf 88519813185544) (lf 13758980237) (lf 13758980237)) (node (lf 16175161517) (lf 747672307753074696) (lf 16175161517) (lf 16175161517))) (node (node (lf 1252047977422454807) (lf 734172511369134104) (lf 8781541983078813581350) (lf 1252047977422454807)) (node (lf 134702859460773) (lf 7896125281440327368728) (lf 134702859460773) (lf 134702859460773)) (node (lf 16174948497) (lf 141297310679060) (lf 16174948497) (lf 16174948497)) (node (lf 17114800343) (lf 9002749775282748817420) (lf 17114800343) (lf 17114800343))) (node (node (lf 15944730714125) (lf 819750800632234030) (lf 15944730714125) (lf 15944730714125)) (node (lf 8389107765) (lf 6863008537417445982238) (lf 8389107765) (lf 8389107765)) (node (lf 5973401625) (lf 891802890870751265) (lf 5973401625) (lf 5973401625)) (node (lf 3482023) (lf 7748380186566983991310) (lf 3482023) (lf 3482023)))) (node (node (node (lf 900812294652502150) (lf 3326259) (lf 6125057705276382412822) (lf 900812294652502150)) (node (lf 100617059360903) (lf 7526956208386795044880) (lf 100617059360903) (lf 100617059360903)) (node (lf 117661570228358) (lf 9298077849736501100602) (lf 117661570228358) (lf 117661570228358)) (node (lf 17114587351) (lf 5682236760618164142088) (lf 17114587351) (lf 17114587351))) (node (node (lf 7600842263877932630150) (lf 3408241) (lf 9002902905366661087258) (lf 7600842263877932630150)) (node (lf 105015105872015) (lf 9372080975723843518480) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232104534031) (lf 76974471151628) (lf 52232104534031) (lf 52232104534031)) (node (lf 69826438094895) (lf 1071931485487251464) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 7896026205551489900678) (lf 734173611149213724) (lf 1098987168514752554) (lf 7896026205551489900678)) (node (lf 12416639127) (lf 9150296715071022415900) (lf 12416639127) (lf 12416639127)) (node (lf 1089988771796639890) (lf 111055640731668) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 13872528070710125068344) (lf 1071933684510507020) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 990895282853224588) (lf 927840490224205876) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 4228341807) (lf 8043735266125826129950) (lf 4228341807) (lf 4228341807)) (node (lf 16711884953) (lf 891803996489564198) (lf 16711884953) (lf 16711884953)) (node (lf 3375377) (lf 9002902898769591320590) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 872488965) (lf 3490073) (lf 1071941381091704852) (lf 872488965)) (node (lf 105014031999119) (lf 954865386523361338) (lf 105014031999119) (lf 105014031999119)) (node (lf 516129) (lf 7600842279266732589100) (lf 516129) (lf 516129)) (node (lf 120410684874907) (lf 130852689133610) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 81000834017453136398098436) (lf 3457353) (lf 1098960780235456534) (lf 81000834017453136398098436)) (node (lf 12416524455) (lf 9371648630159615164432) (lf 12416524455) (lf 12416524455)) (node (lf 1646729) (lf 9371927887421373104206) (lf 1646729) (lf 1646729)) (node (lf 1810641) (lf 1098953083653881864) (lf 1810641) (lf 1810641))) (node (node (lf 7674638256168252850316) (lf 3375485) (lf 891802890870865956) (lf 7674638256168252850316)) (node (lf 11879702701) (lf 7526983234382605828120) (lf 11879702701) (lf 11879702701)) (node (lf 131405532684431) (lf 1157555955514064908) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974511) (lf 747674506507747340) (lf 1974511) (lf 1974511))) (node (node (lf 50029859676187) (lf 900809546275553310) (lf 50029859676187) (lf 50029859676187)) (node (lf 12416622761) (lf 8043699236229295472668) (lf 12416622761) (lf 12416622761)) (node (lf 1761367) (lf 945838390623084566) (lf 1761367) (lf 1761367)) (node (lf 2089087) (lf 6124994650483552600078) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7305658333200028598407) (lf 3162407) (lf 1098969576328445972) (lf 7305658333200028598407)) (node (lf 1319057) (lf 1135019267223158860) (lf 1319057) (lf 1319057)) (node (lf 2105533) (lf 7600896323561772761134) (lf 2105533) (lf 2105533)) (node (lf 6241755165) (lf 909835987185123398) (lf 6241755165) (lf 6241755165))) (node (node (lf 1171471) (lf 3195219) (lf 738675004102967322) (lf 1171471)) (node (lf 33538124898317) (lf 6715389541134645952528) (lf 33538124898317) (lf 33538124898317)) (node (lf 1053962173398212746) (lf 88521021857818) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16712081577) (lf 7453178234893030866952) (lf 16712081577) (lf 16712081577))) (node (node (lf 46732801122309) (lf 774708755769425936) (lf 891803990382428198) (lf 46732801122309)) (node (lf 1482805) (lf 7379481339386699038744) (lf 1482805) (lf 1482805)) (node (lf 7583965257) (lf 891801246435426318) (lf 7583965257) (lf 7583965257)) (node (lf 7852433461) (lf 6125012663782550487052) (lf 7852433461) (lf 7852433461))) (node (node (lf 102815008776339) (lf 783720904101576748) (lf 102815008776339) (lf 102815008776339)) (node (lf 12752224443) (lf 6641611579735509680158) (lf 12752224443) (lf 12752224443)) (node (lf 14430134471) (lf 909815645750247450) (lf 14430134471) (lf 14430134471)) (node (lf 3195139) (lf 6125057700878335901710) (lf 3195139) (lf 3195139)))) (node (node (node (lf 92918464454791) (lf 3457325) (lf 945866977925742612) (lf 92918464454791)) (node (lf 810742502202319010) (lf 1117012565295038554) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1468220762757857351) (lf 9372026952319524274228) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 6376087583) (lf 5534653800828964536328) (lf 6376087583) (lf 6376087583))) (node (node (lf 96217938927759) (lf 3440993) (lf 909811792090578970) (lf 96217938927759)) (node (lf 34637770743847) (lf 7896044212248988041232) (lf 34637770743847) (lf 34637770743847)) (node (lf 1810637) (lf 141296371384328) (lf 1810637) (lf 1810637)) (node (lf 16980517037) (lf 7748380183268449107976) (lf 16980517037) (lf 16980517037))) (node (node (lf 100615582834835) (lf 783715955561054232) (lf 9002920926362240368678) (lf 100615582834835)) (node (lf 134152768102564) (lf 9372080980121890029592) (lf 134152768102564) (lf 134152768102564)) (node (lf 185823237144659) (lf 90170758299668) (lf 185823237144659) (lf 185823237144659)) (node (lf 17114751159) (lf 7453232280287582666764) (lf 17114751159) (lf 17114751159))) (node (node (lf 51131384569883) (lf 927837191689322542) (lf 51131384569883) (lf 51131384569883)) (node (lf 12685107381) (lf 7527109338470707314718) (lf 12685107381) (lf 12685107381)) (node (lf 8120901705) (lf 909817295487451172) (lf 8120901705) (lf 8120901705)) (node (lf 3178761) (lf 891790796242894862) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13624254603) (lf 3522871) (lf 7453223278585886048278) (lf 13624254603)) (node (lf 819750800901554310) (lf 9297843639466133225488) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1477229061658452038) (lf 9298086856935755857978) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 17114587295) (lf 639585917232857096) (lf 17114587295) (lf 17114587295))) (node (node (lf 1187857) (lf 3506545) (lf 8781596019677272358938) (lf 1187857)) (node (lf 855780697969049742) (lf 6862891440528599253016) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 100949364644900102929465358) (lf 725164211797442572) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203907735727) (lf 8781541966586139164680) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 31337759301653) (lf 819744752848519196) (lf 1071972167417741354) (lf 31337759301653)) (node (lf 855785096552431766) (lf 7600833263271384809500) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 48933972369429) (lf 130852689133588) (lf 48933972369429) (lf 48933972369429)) (node (lf 2039993) (lf 8781541968785162420236) (lf 2039993) (lf 2039993))) (node (node (lf 52228882915351) (lf 1080962877555081268) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228309023) (lf 8855401012569777553438) (lf 4228309023) (lf 4228309023)) (node (lf 6241869899) (lf 1157536166049300518) (lf 6241869899) (lf 6241869899)) (node (lf 3490065) (lf 8781596013080202592270) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 2483134469) (lf 3375389) (lf 90163309215764) (lf 2483134469)) (node (lf 8191075032088930599054) (lf 1116994973108994106) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 466977) (lf 9371765739143089799212) (lf 466977) (lf 466977)) (node (lf 999920078253801626) (lf 134151224066090) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 95118293049483) (lf 3244363) (lf 1071939182068645910) (lf 95118293049483)) (node (lf 12416524453) (lf 6641539514444890226704) (lf 12416524453) (lf 12416524453)) (node (lf 50033081294923) (lf 9372026969911710318676) (lf 50033081294923) (lf 50033081294923)) (node (lf 2105561) (lf 675614713715015688) (lf 2105561) (lf 2105561))) (node (node (lf 14161207443) (lf 3473789) (lf 1098968476816916516) (lf 14161207443)) (node (lf 11879686313) (lf 8043492068447412797464) (lf 11879686313) (lf 11879686313)) (node (lf 8781587041621250719886) (lf 141296773791758) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1974449) (lf 909804095509004300) (lf 1974449) (lf 1974449))) (node (node (lf 1270064574955225115) (lf 774711505823563816) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 16711622825) (lf 9298140883638609985564) (lf 16711622825) (lf 16711622825)) (node (lf 52232641372183) (lf 1098966829831716886) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114587327) (lf 7453160223793056235534) (lf 17114587327) (lf 17114587327)))) (node (node (node (lf 40133852209157) (lf 3309863) (lf 115454224187412) (lf 40133852209157)) (node (lf 29140078370853) (lf 1117005968225271886) (lf 29140078370853) (lf 29140078370853)) (node (lf 1450145) (lf 9297996778346138517550) (lf 1450145) (lf 1450145)) (node (lf 16980353243) (lf 1157555959406379078) (lf 16980353243) (lf 16980353243))) (node (node (lf 43433863667727) (lf 3342675) (lf 7748371185964799000602) (lf 43433863667727)) (node (lf 97318390243469) (lf 9150359758868735950864) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249052440094493458444) (lf 725157614459142152) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16644964520) (lf 6125057697579801018376) (lf 16644964520) (lf 16644964520))) (node (node (lf 10182981059645284720644) (lf 837759150552727568) (lf 1098969576328478758) (lf 10182981059645284720644)) (node (lf 29140480991253) (lf 8043564126041450856472) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027448521) (lf 1157536164438687758) (lf 14027448521) (lf 14027448521)) (node (lf 136905641074869) (lf 9002704739286475030540) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 120409073901723) (lf 918828892922937388) (lf 120409073901723) (lf 120409073901723)) (node (lf 12752216218) (lf 7600842271570151194654) (lf 12752216218) (lf 12752216218)) (node (lf 122609976533143) (lf 1157555956453589018) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260675) (lf 7453223274187839537166) (lf 3260675) (lf 3260675)))) (node (node (node (lf 110512261111943) (lf 3457327) (lf 6051225692985136201750) (lf 110512261111943)) (node (lf 1368103) (lf 1144046257687216240) (lf 1368103) (lf 1368103)) (node (lf 118211393167559) (lf 9371846809433940754486) (lf 118211393167559) (lf 118211393167559)) (node (lf 8523604047) (lf 630578717441228808) (lf 8523604047) (lf 8523604047))) (node (node (lf 113810124955787) (lf 3539297) (lf 891797393312727066) (lf 113810124955787)) (node (lf 61027123585067) (lf 7600977371862391160848) (lf 61027123585067) (lf 61027123585067)) (node (lf 1695823) (lf 945844441561317384) (lf 1695823) (lf 1695823)) (node (lf 138554573144236) (lf 891787497708011528) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 118209782161559) (lf 900809545872900120) (lf 108856349179946) (lf 118209782161559)) (node (lf 31339772796967) (lf 6715326497336932417564) (lf 31339772796967) (lf 31339772796967)) (node (lf 118211795902611) (lf 2818842644) (lf 118211795902611) (lf 118211795902611)) (node (lf 139654621708470) (lf 891789696731267084) (lf 139654621708470) (lf 139654621708470))) (node (node (lf 85837127663781805736280076) (lf 1080959579020197934) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685058221) (lf 8855274911780210950174) (lf 12685058221) (lf 12685058221)) (node (lf 14564384969) (lf 1157555957124677668) (lf 14564384969) (lf 14564384969)) (node (lf 3293449) (lf 1098956382188945422) (lf 3293449) (lf 3293449)))) (node (node (node (lf 909811796654784651) (lf 3440961) (lf 747680004334469142) (lf 909811796654784651)) (node (lf 22542605918217) (lf 6346382602065745772560) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027399367) (lf 9150566947541339553850) (lf 14027399367) (lf 14027399367)) (node (lf 778273) (lf 8781289765007005958152) (lf 778273) (lf 778273))) (node (node (lf 82208726765350394861289480) (lf 3408249) (lf 747687701452734500) (lf 82208726765350394861289480)) (node (lf 8781505959783715618958) (lf 7895909108658213191704) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912858300559) (lf 76968632786956) (lf 114912858300559) (lf 114912858300559)) (node (lf 131407411798191) (lf 639588114242846732) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 84628054252200188107210772) (lf 927831143905607708) (lf 945864778902454322) (lf 84628054252200188107210772)) (node (lf 3825655833) (lf 6862972507520915324956) (lf 3825655833) (lf 3825655833)) (node (lf 64327403610133) (lf 725164212468531222) (lf 64327403610133) (lf 64327403610133)) (node (lf 8389353531) (lf 8781596011980690964492) (lf 8389353531) (lf 8389353531))) (node (node (lf 52228882882575) (lf 837769597188259894) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523341855) (lf 9150566932148176764958) (lf 8523341855) (lf 8523341855)) (node (lf 6376087635) (lf 1157559255793827878) (lf 6376087635) (lf 6376087635)) (node (lf 3227925) (lf 747680004065902612) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 1138823) (lf 3211543) (lf 1071939182068416532) (lf 1138823)) (node (lf 86441664369572614550765582) (lf 981884785264377910) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819292335) (lf 7379481348182792060968) (lf 12819292335) (lf 12819292335)) (node (lf 6107586587) (lf 141300532297770) (lf 6107586587) (lf 6107586587))) (node (node (lf 42334217707533) (lf 3162439) (lf 8781397859094644441110) (lf 42334217707533)) (node (lf 97318121824421) (lf 7379400270195359711248) (lf 97318121824421) (lf 97318121824421)) (node (lf 14564270279) (lf 9372081006510169096264) (lf 14564270279) (lf 14564270279)) (node (lf 106390194915959185433296928) (lf 747672307484491784) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 114908697059469) (lf 3539321) (lf 9002758795676143108132) (lf 114908697059469)) (node (lf 7583703087) (lf 6198817661073102192664) (lf 7583703087) (lf 7583703087)) (node (lf 131405532717255) (lf 891801246301208588) (lf 131405532717255) (lf 131405532717255)) (node (lf 1144046262788145326) (lf 7305550241306580729868) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 828750302635278472) (lf 1134996726765027356) (lf 1098989367538040882) (lf 828750302635278472)) (node (lf 3825541145) (lf 7527109337371195686940) (lf 3825541145) (lf 3825541145)) (node (lf 134704738771155) (lf 88520752709654) (lf 134704738771155) (lf 134704738771155)) (node (lf 2072701) (lf 78068144308238) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13355786375) (lf 3359007) (lf 1098968476816801812) (lf 13355786375)) (node (lf 270367) (lf 981894680869027912) (lf 270367) (lf 270367)) (node (lf 1564857) (lf 9371873825534146887724) (lf 1564857) (lf 1564857)) (node (lf 6241869901) (lf 141300800766002) (lf 6241869901) (lf 6241869901))) (node (node (lf 112711552868493) (lf 3457357) (lf 7748542320551616135190) (lf 112711552868493)) (node (lf 163830319906859) (lf 7822131135164449013776) (lf 163830319906859) (lf 163830319906859)) (node (lf 120410416455883) (lf 9372081016405773746266) (lf 120410416455883) (lf 120410416455883)) (node (lf 1990891) (lf 8781325793804024987656) (lf 1990891) (lf 1990891))) (node (node (lf 46731190542357) (lf 3441023) (lf 7748542328248197529636) (lf 46731190542357)) (node (lf 16174686353) (lf 6862945483724127797272) (lf 16174686353) (lf 16174686353)) (node (lf 5436465229) (lf 738668406630522894) (lf 5436465229) (lf 5436465229)) (node (lf 8389599349) (lf 6124994649384040972300) (lf 8389599349) (lf 8389599349))) (node (node (lf 87421711769739) (lf 927833893154439208) (lf 87421711769739) (lf 87421711769739)) (node (lf 34638576115755) (lf 6862945487022662680606) (lf 34638576115755) (lf 34638576115755)) (node (lf 119311441748119) (lf 84665214181402) (lf 119311441748119) (lf 119311441748119)) (node (lf 1056889) (lf 693632410759413774) (lf 1056889) (lf 1056889)))) (node (node (node (lf 40134926082057) (lf 3522857) (lf 115454224252948) (lf 40134926082057)) (node (lf 2751766533) (lf 1117009266760155220) (lf 2751766533) (lf 2751766533)) (node (lf 14228750536) (lf 9372026949020989390894) (lf 14228750536) (lf 14228750536)) (node (lf 16980353229) (lf 1098989367538040865) (lf 16980353229) (lf 16980353229))) (node (node (lf 1216014783430770703) (lf 3424599) (lf 7305658335394219212826) (lf 1216014783430770703)) (node (lf 11611185293) (lf 7600842263873569800208) (lf 11611185293) (lf 11611185293)) (node (lf 1679563) (lf 725164211529007112) (lf 1679563) (lf 1679563)) (node (lf 1925323) (lf 7748371176069194350600) (lf 1925323) (lf 1925323))) (node (node (lf 47832447000599) (lf 981874338628845584) (lf 1098969576328544294) (lf 47832447000599)) (node (lf 64324987297813) (lf 7600896311467144855576) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027432081) (lf 1098966829294845966) (lf 14027432081) (lf 14027432081)) (node (lf 1135041812513849524) (lf 7453223273088327909388) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 8043618171440365453450) (lf 1135001675037114412) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8389107771) (lf 7600869293167915466782) (lf 8389107771) (lf 8389107771)) (node (lf 5973401685) (lf 90163309215777) (lf 5973401685) (lf 5973401685)) (node (lf 3350935) (lf 747675606824828942) (lf 3350935) (lf 3350935)))) (node (node (node (lf 756688309946753158) (lf 3227955) (lf 7453178242589612261398) (lf 756688309946753158)) (node (lf 100617059377319) (lf 6346364587667236257808) (lf 100617059377319) (lf 100617059377319)) (node (lf 963883583378350214) (lf 9372080996614564446262) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 17114587355) (lf 8781280757807751200776) (lf 17114587355) (lf 17114587355))) (node (node (lf 113811198828687) (lf 3244399) (lf 7453376403172240179226) (lf 113811198828687)) (node (lf 97318524477583) (lf 9298140877041540218896) (lf 97318524477583) (lf 97318524477583)) (node (lf 61028197556295) (lf 639588115115261964) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826572574799) (lf 891787497708077064) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7895918115861830975622) (lf 1080953530968047640) (lf 909835981346619434) (lf 7895918115861830975622)) (node (lf 11437260579666835947542) (lf 7895918118056491204636) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 133605361344659) (lf 108862456250388) (lf 133605361344659) (lf 133605361344659)) (node (lf 1693423836756607064) (lf 891789696731332620) (lf 1693423836756607064) (lf 1693423836756607064))) (node (node (lf 990879889489084556) (lf 837768497676632116) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 16980091037) (lf 7896125284738862252062) (lf 16980091037) (lf 16980091037)) (node (lf 14564368537) (lf 91262820859937) (lf 14564368537) (lf 14564368537)) (node (lf 3244303) (lf 1098956382189010958) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1335435) (lf 3408153) (lf 84665750994964) (lf 1335435)) (node (lf 105014032031887) (lf 900822190994817082) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325167) (lf 9372026945722454507560) (lf 17114325167) (lf 17114325167)) (node (lf 122610245066955) (lf 115454224187425) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 9887797112474236461060) (lf 3293511) (lf 909809593067323414) (lf 9887797112474236461060)) (node (lf 97318121824393) (lf 7895909104260166680592) (lf 97318121824393) (lf 97318121824393)) (node (lf 14027399305) (lf 9372062994310682837068) (lf 14027399305) (lf 14027399305)) (node (lf 2105567) (lf 909801896485748744) (lf 2105567) (lf 2105567))) (node (node (lf 97316510998665) (lf 3277179) (lf 945846087204552740) (lf 97316510998665)) (node (lf 3288670225) (lf 6715326495137909162008) (lf 3288670225) (lf 3288670225)) (node (lf 131405532717199) (lf 945844441829752844) (lf 131405532717199) (lf 131405532717199)) (node (lf 1657395039200722992) (lf 675616911396077580) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 972878685320454280) (lf 810737553727979550) (lf 7748542346939895201862) (lf 972878685320454280)) (node (lf 12416639145) (lf 9297996768450533867548) (lf 12416639145) (lf 12416639145)) (node (lf 16443449557) (lf 891795194289332246) (lf 16443449557) (lf 16443449557)) (node (lf 16980549853) (lf 1098956382188765198) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 11208417415) (lf 3490079) (lf 909818389160312852) (lf 11208417415)) (node (lf 1319071) (lf 981896879892283468) (lf 1319071) (lf 1319071)) (node (lf 1548473) (lf 7600869301964008489006) (lf 1548473) (lf 1548473)) (node (lf 8389369941) (lf 134151224066098) (lf 8389369941) (lf 8389369941))) (node (node (lf 918828891648401546) (lf 3457359) (lf 9002956946363166375958) (lf 918828891648401546)) (node (lf 26941055131661) (lf 6420223621556246741008) (lf 26941055131661) (lf 26941055131661)) (node (lf 981897982156300426) (lf 88519813898248) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 958501) (lf 693629112224530440) (lf 958501) (lf 958501))) (node (node (lf 29139004465157) (lf 734170311808974864) (lf 9002956954059747770404) (lf 29139004465157)) (node (lf 168228903354419) (lf 7895981166252251250712) (lf 168228903354419) (lf 168228903354419)) (node (lf 5436448841) (lf 88520215838734) (lf 5436448841) (lf 5436448841)) (node (lf 8389566549) (lf 7453160222693544607756) (lf 8389566549) (lf 8389566549))) (node (node (lf 120407060603027) (lf 1080956280485314600) (lf 120407060603027) (lf 120407060603027)) (node (lf 3959840795) (lf 7527046288075924013086) (lf 3959840795) (lf 3959840795)) (node (lf 122609976631495) (lf 891797393312587802) (lf 122609976631495) (lf 122609976631495)) (node (lf 2105593) (lf 7748326143371455447054) (lf 2105593) (lf 2105593)))) (node (node (node (lf 9740205152083657170948) (lf 3309867) (lf 945864778902454292) (lf 9740205152083657170948)) (node (lf 3557072901) (lf 1135024764781297750) (lf 3557072901) (lf 3557072901)) (node (lf 1736908) (lf 8043618184630142189620) (lf 1736908) (lf 1736908)) (node (lf 6376087639) (lf 1157559260625666158) (lf 6376087639) (lf 6376087639))) (node (node (lf 87420906365063) (lf 3318163) (lf 9002758790178584969242) (lf 87420906365063)) (node (lf 26941189349415) (lf 7527091316375616405520) (lf 26941189349415) (lf 26941189349415)) (node (lf 1712333) (lf 141296371318792) (lf 1712333) (lf 1712333)) (node (lf 16980467917) (lf 747672308289945608) (lf 16980467917) (lf 16980467917))) (node (node (lf 1252047979033067543) (lf 734173610880778264) (lf 9002902911963730853926) (lf 1252047979033067543)) (node (lf 103366442524836) (lf 7896134288639582126104) (lf 103366442524836) (lf 103366442524836)) (node (lf 8855378520966094717072) (lf 88521021014036) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 17114800311) (lf 747674506776330252) (lf 17114800311) (lf 17114800311))) (node (node (lf 33537051025429) (lf 837765199141748782) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094009373) (lf 8855256897381701435422) (lf 4094009373) (lf 4094009373)) (node (lf 5973385289) (lf 891802896977936420) (lf 5973385289) (lf 5973385289)) (node (lf 3514795) (lf 8781397854696597929998) (lf 3514795) (lf 3514795)))) (node (node (node (lf 900812294652559497) (lf 3391797) (lf 738672805079711766) (lf 900812294652559497)) (node (lf 819750800968704162) (lf 7600743184681767469072) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 1646665) (lf 9371864826031473524794) (lf 1646665) (lf 1646665)) (node (lf 14967038111) (lf 6051171642093026263048) (lf 14967038111) (lf 14967038111))) (node (node (lf 7600842271574581174410) (lf 3441009) (lf 7748542322750639390746) (lf 7600842271574581174410)) (node (lf 131404458746023) (lf 5829873772398985314328) (lf 131404458746023) (lf 131404458746023)) (node (lf 61028197556239) (lf 141296639574028) (lf 61028197556239) (lf 61028197556239)) (node (lf 1648379043718479918) (lf 1098953083654127624) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 7896026205551422750854) (lf 756694358065217564) (lf 945866977925742634) (lf 7896026205551422750854)) (node (lf 12819292327) (lf 9297870667660967264284) (lf 12819292327) (lf 12819292327)) (node (lf 1089990970819895442) (lf 111061479538708) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 2040053) (lf 1098955282677383180) (lf 2040053) (lf 2040053))) (node (node (lf 1302559) (lf 954862087988478004) (lf 1302559) (lf 1302559)) (node (lf 4228341791) (lf 8855392005370522796062) (lf 4228341791) (lf 4228341791)) (node (lf 9150562459341049888920) (lf 1157533967026012198) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3408145) (lf 7748542316153569624078) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1409359877) (lf 3244315) (lf 1098962979258581012) (lf 1409359877)) (node (lf 122606218043535) (lf 963872585778118714) (lf 122606218043535) (lf 122606218043535)) (node (lf 499761) (lf 8855220876281263800364) (lf 499761) (lf 499761)) (node (lf 999920078253867210) (lf 130850541649962) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 86321394720907) (lf 3490121) (lf 891795194289471510) (lf 86321394720907)) (node (lf 11342766217) (lf 6198817656675055681552) (lf 11342766217) (lf 11342766217)) (node (lf 14027399305) (lf 9298239990318203011150) (lf 14027399305) (lf 14027399305)) (node (lf 2105565) (lf 5682272789415183171592) (lf 2105565) (lf 2105565))) (node (node (lf 7674638256168252850312) (lf 3391869) (lf 909817289648783396) (lf 7674638256168252850312)) (node (lf 11879702697) (lf 7600770210677578252312) (lf 11879702697) (lf 11879702697)) (node (lf 131406606491791) (lf 1098966829160628236) (lf 131406606491791) (lf 131406606491791)) (node (lf 16175194321) (lf 76968632680460) (lf 16175194321) (lf 16175194321))) (node (node (lf 50031738724379) (lf 927831144039825438) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416622745) (lf 9371864809538799108124) (lf 12416622745) (lf 12416622745)) (node (lf 48934106587207) (lf 945844442500841494) (lf 48934106587207) (lf 48934106587207)) (node (lf 14093889002892771967038) (lf 675618012249899022) (lf 14093889002892771967038) (lf 14093889002892771967038)))) (node (node (node (lf 1122313) (lf 3211559) (lf 3355787284) (lf 1122313)) (node (lf 1351843) (lf 1144026466477916236) (lf 1351843) (lf 1351843)) (node (lf 1515697) (lf 8043618181331607306286) (lf 1515697) (lf 1515697)) (node (lf 8389369885) (lf 1157536168196784198) (lf 8389369885) (lf 8389369885))) (node (node (lf 25840603766799) (lf 3227987) (lf 738675004639838234) (lf 25840603766799)) (node (lf 90671650296583557193433100) (lf 7527046280379342618640) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1679437) (lf 108862456733766) (lf 1679437) (lf 1679437)) (node (lf 16174882985) (lf 7748326140072920563720) (lf 16174882985) (lf 16174882985))) (node (node (lf 10182836931263069331460) (lf 783715955024183312) (lf 909818389160345638) (lf 10182836931263069331460)) (node (lf 64325255864371) (lf 7527055291976643887128) (lf 64325255864371) (lf 64325255864371)) (node (lf 5436416017) (lf 1157533965415399438) (lf 5436416017) (lf 5436416017)) (node (lf 139104664576213) (lf 693631311247785996) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 120407194820755) (lf 810742501865848876) (lf 120407194820755) (lf 120407194820755)) (node (lf 104466222637210) (lf 6715398556030482104350) (lf 104466222637210) (lf 104466222637210)) (node (lf 118211661586583) (lf 945844442769276954) (lf 118211661586583) (lf 118211661586583)) (node (lf 3219847) (lf 738668407033200654) (lf 3219847) (lf 3219847)))) (node (node (node (lf 110510650499207) (lf 3506477) (lf 1098989367538040852) (lf 110510650499207)) (node (lf 94569275629730) (lf 1135026963804553306) (lf 94569275629730) (lf 94569275629730)) (node (lf 179225630408775) (lf 9372080995515052818484) (lf 179225630408775) (lf 179225630408775)) (node (lf 6376054863) (lf 5682227753418909384712) (lf 6376054863) (lf 6376054863))) (node (node (lf 113810124972175) (lf 3473761) (lf 945840589646413850) (lf 113810124972175)) (node (lf 25841409253391) (lf 8043618164838932889616) (lf 25841409253391) (lf 25841409253391)) (node (lf 14832738445) (lf 1157533965012746248) (lf 14832738445) (lf 14832738445)) (node (lf 16174915757) (lf 8781397851398063046664) (lf 16174915757) (lf 16174915757))) (node (node (lf 118207768879251) (lf 810737553325326360) (lf 8781596026274342125606) (lf 118207768879251)) (node (lf 134153036538020) (lf 6198817663272125448220) (lf 134153036538020) (lf 134153036538020)) (node (lf 185823505580115) (lf 90168610816020) (lf 185823505580115) (lf 185823505580115)) (node (lf 16309215415) (lf 7748380185467472363532) (lf 16309215415) (lf 16309215415))) (node (node (lf 51129237020685) (lf 954858789453594670) (lf 51129237020685) (lf 51129237020685)) (node (lf 12685107373) (lf 7822257243650597011486) (lf 12685107373) (lf 12685107373)) (node (lf 5973286937) (lf 1157536165915082788) (lf 5973286937) (lf 5973286937)) (node (lf 3211529) (lf 909805195020812302) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10403045515) (lf 3350935) (lf 7748371183765775745046) (lf 10403045515)) (node (lf 1384489) (lf 9371630615761105649680) (lf 1384489) (lf 1384489)) (node (lf 1477229061188665352) (lf 9371873833230728282170) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 9371950412022486253726) (lf 7305550239107557474312) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 9346855575561) (lf 3539313) (lf 9002956948562189631514) (lf 9346855575561)) (node (lf 1071961176731410598) (lf 7379400274593406222360) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 100949364644900102929432590) (lf 738667307118895116) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507191861423) (lf 9002902895471056437256) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 48929945346069) (lf 837759151358033948) (lf 1098993765584617514) (lf 48929945346069)) (node (lf 1515577) (lf 8043555121041219354652) (lf 1515577) (lf 1515577)) (node (lf 64327672045651) (lf 141303216979988) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712114393) (lf 9002902897670079692812) (lf 16712114393) (lf 16712114393))) (node (node (lf 52228882915343) (lf 1116991674574110772) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341879) (lf 9150548917749667250206) (lf 8523341879) (lf 8523341879)) (node (lf 51133398212635) (lf 945847192018108454) (lf 51133398212635) (lf 51133398212635)) (node (lf 3522833) (lf 9002956941965119864846) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 2483200005) (lf 3391773) (lf 891802890870751252) (lf 2483200005)) (node (lf 8191210140627843104918) (lf 1135009371618508858) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1056825) (lf 8043618180232095678508) (lf 1056825) (lf 1056825)) (node (lf 990912328639266970) (lf 141303619682346) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 112710479093899) (lf 3260747) (lf 1098960780235522070) (lf 112710479093899)) (node (lf 11342749833) (lf 6862900443329807499280) (lf 11342749833) (lf 11342749833)) (node (lf 1486237360290627659) (lf 9372081013107238862932) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1777825) (lf 675614714251886600) (lf 1777825) (lf 1777825))) (node (node (lf 14161240211) (lf 3506557) (lf 7453376408669798318116) (lf 14161240211)) (node (lf 11879686289) (lf 8855148807692109463576) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092566125297806) (lf 725162012908371982) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2007283) (lf 945832893064839180) (lf 2007283) (lf 2007283))) (node (node (lf 10404369013426501156891) (lf 783718705078321192) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 16711622809) (lf 9371927859933582409756) (lf 16711622809) (lf 16711622809)) (node (lf 12617996333166656897046) (lf 1157559254720086038) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 1153061708313116862) (lf 8781325797102559870990) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 40134925950981) (lf 3326247) (lf 130849266024468) (lf 40134925950981)) (node (lf 24741763391493) (lf 1135020366734786638) (lf 24741763391493) (lf 24741763391493)) (node (lf 2105521) (lf 9371783754641110941742) (lf 2105521) (lf 2105521)) (node (lf 14832853149) (lf 1098987171535028294) (lf 14832853149) (lf 14832853149))) (node (node (lf 1215997190170869775) (lf 3391829) (lf 8781388854094412939290) (lf 1215997190170869775)) (node (lf 11879686309) (lf 9371720687753653223440) (lf 11879686309) (lf 11879686309)) (node (lf 1495245659191222284) (lf 1157503178686709768) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 16107765928) (lf 738665108498317320) (lf 16107765928) (lf 16107765928))) (node (node (lf 10182981059645553156100) (lf 900809545336029200) (lf 891803990382493734) (lf 10182981059645553156100)) (node (lf 64324987412517) (lf 6862999526919656341528) (lf 64324987412517) (lf 64324987412517)) (node (lf 16174948559) (lf 945844441963970574) (lf 16174948559) (lf 16174948559)) (node (lf 139104664330421) (lf 6125057699778824273932) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 6862900449933387776138) (lf 927836092177694764) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1548349) (lf 7822203200455068467230) (lf 1548349) (lf 1548349)) (node (lf 14967038103) (lf 1098966830100152346) (lf 14967038103) (lf 14967038103)) (node (lf 3285391) (lf 7748371179367729233934) (lf 3285391) (lf 3285391)))) (node (node (node (lf 92919001391241) (lf 3506479) (lf 6125012669280108625942) (lf 92919001391241)) (node (lf 30239724216359) (lf 1135043456478969976) (lf 30239724216359) (lf 30239724216359)) (node (lf 113812943986823) (lf 9371864823832450269238) (lf 113812943986823) (lf 113812943986823)) (node (lf 6375989279) (lf 630578717978099720) (lf 6375989279) (lf 6375989279))) (node (node (lf 113811198697611) (lf 3424613) (lf 909811792090644506) (lf 113811198697611)) (node (lf 61026049810447) (lf 7896125277042280857616) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535523139655) (lf 1157540562082611208) (lf 44535523139655) (lf 44535523139655)) (node (lf 131957100478636) (lf 909801896485928968) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 100615985488019) (lf 927831143637172248) (lf 111055640870954) (lf 100615985488019)) (node (lf 34638307680295) (lf 6862900449926877265948) (lf 34638307680295) (lf 34638307680295)) (node (lf 133605361361107) (lf 10804871188) (lf 133605361361107) (lf 133605361361107)) (node (lf 136355683942582) (lf 909804095509184524) (lf 136355683942582) (lf 136355683942582))) (node (node (lf 85837127663781805736230924) (lf 1116988376039227438) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685058205) (lf 9150422816960100646942) (lf 12685058205) (lf 12685058205)) (node (lf 16711885015) (lf 1157559255659610148) (lf 16711885015) (lf 16711885015)) (node (lf 3326217) (lf 891790796242960398) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1155085) (lf 3473729) (lf 747680004871340054) (lf 1155085)) (node (lf 26940786663433) (lf 6420169578360718196752) (lf 26940786663433) (lf 26940786663433)) (node (lf 14564270279) (lf 9298140900131284402234) (lf 14564270279) (lf 14564270279)) (node (lf 761937) (lf 9002650693891923230728) (lf 761937) (lf 761937))) (node (node (lf 82209907429036952849072140) (lf 3424633) (lf 7305658340891777351716) (lf 82209907429036952849072140)) (node (lf 1071961176664227982) (lf 8043483061248158040088) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131405666967751) (lf 88520081621004) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203773255855) (lf 5682236762817187397644) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 84628054252200188107210760) (lf 954852741669879836) (lf 1071965570347876402) (lf 84628054252200188107210760)) (node (lf 8120639543) (lf 7527055294175667142684) (lf 8120639543) (lf 8120639543)) (node (lf 64327672045589) (lf 738672804677034006) (lf 64327672045589) (lf 64327672045589)) (node (lf 8523571259) (lf 9002956940865608237068) (lf 8523571259) (lf 8523571259))) (node (node (lf 86440483642843358226989070) (lf 900819991971561526) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 12819325111) (lf 9298140884738121613342) (lf 12819325111) (lf 12819325111)) (node (lf 52232909840411) (lf 3355787297) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277077) (lf 82466190835732) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 1204359) (lf 3277079) (lf 738675003700232212) (lf 1204359)) (node (lf 87421577519247) (lf 1116992774085738550) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819292319) (lf 6862999535715749363752) (lf 12819292319) (lf 12819292319)) (node (lf 6107521051) (lf 111055640805409) (lf 6107521051) (lf 6107521051))) (node (node (lf 42333143932933) (lf 3211591) (lf 9002758787979561713686) (lf 42333143932933)) (node (lf 101716168335525) (lf 7526974222785304559632) (lf 101716168335525) (lf 101716168335525)) (node (lf 119310502125705) (lf 9371873843126332932172) (lf 119310502125705) (lf 119310502125705)) (node (lf 1827037) (lf 74769609424904) (lf 1827037) (lf 1827037))) (node (node (lf 97316511015049) (lf 3187075) (lf 90163309264932) (lf 97316511015049)) (node (lf 3288703017) (lf 6346391613663047041048) (lf 3288703017) (lf 3288703017)) (node (lf 113813078204559) (lf 1157533965281181708) (lf 113813078204559) (lf 113813078204559)) (node (lf 1144045712696787118) (lf 7453124193896525578252) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 972865490711134344) (lf 756694358199435294) (lf 1071972167417741362) (lf 972865490711134344)) (node (lf 8120639529) (lf 8043618171436002656284) (lf 8120639529) (lf 8120639529)) (node (lf 14832804051) (lf 141297310842902) (lf 14832804051) (lf 14832804051)) (node (lf 8389566557) (lf 78068681179150) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 10134610055) (lf 3408159) (lf 91262283989012) (lf 10134610055)) (node (lf 270365) (lf 1117002669690388552) (lf 270365) (lf 270365)) (node (lf 1564849) (lf 9298140892434703007788) (lf 1564849) (lf 1564849)) (node (lf 8389369947) (lf 115459526115378) (lf 8389369947) (lf 8389369947))) (node (node (lf 112711552966797) (lf 3490125) (lf 8781559988681230073878) (lf 112711552966797)) (node (lf 163831125213227) (lf 7895918111459421437968) (lf 163831125213227) (lf 163831125213227)) (node (lf 129207314784459) (lf 9372063014101892137072) (lf 129207314784459) (lf 129207314784459)) (node (lf 1925283) (lf 9002686722688942260232) (lf 1925283) (lf 1925283))) (node (node (lf 29138736029701) (lf 3473791) (lf 8781559996377811468324) (lf 29138736029701)) (node (lf 32439284441139) (lf 7379472332187444281368) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465225) (lf 738678859104550926) (lf 5436465225) (lf 5436465225)) (node (lf 68727597867093) (lf 675616912738271244) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 102815008792731) (lf 954855490918711336) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341803) (lf 8043537107742221467678) (lf 4228341803) (lf 4228341803)) (node (lf 14564384967) (lf 88521021145114) (lf 14564384967) (lf 14564384967)) (node (lf 1056881) (lf 693632411296284686) (lf 1056881) (lf 1056881)))) (node (node (node (lf 9740061028098951421956) (lf 3195179) (lf 130849266090004) (lf 9740061028098951421956)) (node (lf 29140078338053) (lf 1135023665269669972) (lf 29140078338053) (lf 29140078338053)) (node (lf 14228750536) (lf 9372080992216517935150) (lf 14228750536) (lf 14228750536)) (node (lf 14832738461) (lf 1098989370558283850) (lf 14832738461) (lf 14832738461))) (node (node (lf 87420906365067) (lf 3473751) (lf 7453232287984164061210) (lf 87420906365067)) (node (lf 12684992653) (lf 6862999522521609830416) (lf 12684992653) (lf 12684992653)) (node (lf 13758980237) (lf 1157516372826439688) (lf 13758980237) (lf 13758980237)) (node (lf 16040943819) (lf 8781388844198808289288) (lf 16040943819) (lf 16040943819))) (node (node (lf 47832447049751) (lf 1116982327450206224) (lf 7453376409769309945894) (lf 47832447049751)) (node (lf 93091568025198314593222676) (lf 7896044216647034552344) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16174948553) (lf 1157559254183215118) (lf 16174948553) (lf 16174948553)) (node (lf 1135043461982617780) (lf 7748371178268217606156) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 8043618172539877081226) (lf 1144008874291871788) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4094074925) (lf 7822230222052832739358) (lf 4094074925) (lf 4094074925)) (node (lf 5973401673) (lf 90170758414372) (lf 5973401673) (lf 5973401673)) (node (lf 3416479) (lf 7305658328797149446158) (lf 3416479) (lf 3416479)))) (node (node (node (lf 900803498022609030) (lf 3277107) (lf 7748326147769501958166) (lf 900803498022609030)) (node (lf 96218610196615) (lf 6420151563962208682000) (lf 96218610196615) (lf 96218610196615)) (node (lf 113263121064070) (lf 8043681238323460374586) (lf 113263121064070) (lf 113263121064070)) (node (lf 14967070879) (lf 639585915219591176) (lf 14967070879) (lf 14967070879))) (node (node (lf 6420178585566483398790) (lf 3285391) (lf 7748524308352129875994) (lf 6420178585566483398790)) (node (lf 131403519221927) (lf 9371927853336512643088) (lf 131403519221927) (lf 131403519221927)) (node (lf 43435743043599) (lf 725157614727577612) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826572574767) (lf 909801896485994504) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7896026205551489900690) (lf 1116982327987077144) (lf 945864778902454314) (lf 7896026205551489900690)) (node (lf 101717107859607) (lf 8043492070646436053020) (lf 101717107859607) (lf 101717107859607)) (node (lf 1089990970954121427) (lf 108860308766740) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 13872528070710125068344) (lf 909804095509250060) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 990895282853224602) (lf 900818892459933748) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1564735) (lf 8043699237328807100446) (lf 1564735) (lf 1564735)) (node (lf 16711885001) (lf 91268122558502) (lf 16711885001) (lf 16711885001)) (node (lf 3260687) (lf 7453376396575170412558) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 1335443) (lf 3424537) (lf 909811792090447892) (lf 1335443)) (node (lf 122606218076303) (lf 918836589504331834) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325151) (lf 9372080988917983051816) (lf 17114325151) (lf 17114325151)) (node (lf 122610245066907) (lf 115459526115370) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 9887797121270329483268) (lf 3342663) (lf 945838390623158294) (lf 9887797121270329483268)) (node (lf 11879653543) (lf 8043483056850111528976) (lf 11879653543) (lf 11879653543)) (node (lf 1777865) (lf 9372081008709192351820) (lf 1777865) (lf 1777865)) (node (lf 1826977) (lf 945830694041583624) (lf 1826977) (lf 1826977))) (node (node (lf 114908697043081) (lf 3309947) (lf 1071946878649974820) (lf 114908697043081)) (node (lf 7583703081) (lf 6862900447727854010392) (lf 7583703081) (lf 7583703081)) (node (lf 131406606491847) (lf 1071933684510367756) (lf 131406606491847) (lf 131406606491847)) (node (lf 13577380161132323012656) (lf 693631310173995020) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 1269787) (lf 819744752982736926) (lf 8781596046065551425610) (lf 1269787)) (node (lf 12416639129) (lf 9371783744745506291740) (lf 12416639129) (lf 12416639129)) (node (lf 16443482325) (lf 909809593067249686) (lf 16443482325) (lf 16443482325)) (node (lf 16980549821) (lf 5682272792713718054926) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 13355901063) (lf 3522847) (lf 945847186716147732) (lf 13355901063)) (node (lf 1319069) (lf 1080976071694614604) (lf 1319069) (lf 1319069)) (node (lf 1548465) (lf 7600878309163263246382) (lf 1548465) (lf 1548465)) (node (lf 6241820701) (lf 141303619682354) (lf 6241820701) (lf 6241820701))) (node (node (lf 918828892453707914) (lf 3539279) (lf 9003083047152732979222) (lf 918828892453707914)) (node (lf 33538124898341) (lf 7527028265980833103888) (lf 33538124898341) (lf 33538124898341)) (node (lf 1053955576194228362) (lf 88520082333708) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 23891705892) (lf 693629112761401352) (lf 23891705892) (lf 23891705892))) (node (node (lf 46731190509573) (lf 734173610343907344) (lf 9003083054849314373668) (lf 46731190509573)) (node (lf 168229171789875) (lf 8043555118842196099096) (lf 168229171789875) (lf 168229171789875)) (node (lf 7583965261) (lf 88520215904270) (lf 7583965261) (lf 7583965261)) (node (lf 8389566517) (lf 8781325796003048243212) (lf 8389566517) (lf 8389566517))) (node (node (lf 102814874558603) (lf 1134999476013858856) (lf 102814874558603) (lf 102814874558603)) (node (lf 3959775259) (lf 7600833264370896437278) (lf 3959775259) (lf 3959775259)) (node (lf 14967038163) (lf 891801247240732698) (lf 14967038163) (lf 14967038163)) (node (lf 2105585) (lf 8781343811501069385742) (lf 2105585) (lf 2105585)))) (node (node (node (lf 9740205152083657228297) (lf 3326251) (lf 1071965570347876372) (lf 9740205152083657228297)) (node (lf 10773132750418941878276) (lf 1144031964036055126) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1630279) (lf 7822320306140008218676) (lf 1630279) (lf 1630279)) (node (lf 6376087631) (lf 5239505895649074839560) (lf 6376087631) (lf 6376087631))) (node (node (lf 96216999387271) (lf 3375457) (lf 84665751126042) (lf 96216999387271)) (node (lf 26941189349391) (lf 9371765723749927010320) (lf 26941189349391) (lf 26941189349391)) (node (lf 14027432077) (lf 88519813251080) (lf 14027432077) (lf 14027432077)) (node (lf 15772262573) (lf 7305658325498614562824) (lf 15772262573) (lf 15772262573))) (node (node (lf 1252047979033116695) (lf 756694357796782104) (lf 7748542329347709157414) (lf 1252047979033116695)) (node (lf 1098981675520925860) (lf 9298239960631389061144) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1728595) (lf 141297579147284) (lf 1728595) (lf 1728595)) (node (lf 16711868599) (lf 747674507313201164) (lf 16711868599) (lf 16711868599))) (node (node (lf 51129237069845) (lf 900815593925050414) (lf 51129237069845) (lf 51129237069845)) (node (lf 8389107757) (lf 9150404802561591132190) (lf 8389107757) (lf 8389107757)) (node (lf 8120901717) (lf 1157533966891794468) (lf 8120901717) (lf 8120901717)) (node (lf 3547567) (lf 9002758783581515202574) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597722763) (lf 3424565) (lf 738672805616582678) (lf 9597722763)) (node (lf 783718705347707014) (lf 7895891089861657165840) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 44535120453641) (lf 7896134307331279798330) (lf 44535120453641) (lf 44535120453641)) (node (lf 17114587343) (lf 6124958618387998687240) (lf 17114587343) (lf 17114587343))) (node (node (lf 7600842271574581174406) (lf 3457393) (lf 8781559990880253329434) (lf 7600842271574581174406)) (node (lf 131403384938639) (lf 6346382606463792283672) (lf 131403384938639) (lf 131403384938639)) (node (lf 61029271330887) (lf 725162012774154252) (lf 61029271330887) (lf 61029271330887)) (node (lf 140203907735787) (lf 7453376393276635529224) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1253401) (lf 783715955829489692) (lf 1071967769371164714) (lf 1253401)) (node (lf 12819292311) (lf 9371657643955939688476) (lf 12819292311) (lf 12819292311)) (node (lf 1089990970954113170) (lf 115454224113684) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16712114393) (lf 7453376395475658784780) (lf 16712114393) (lf 16712114393))) (node (node (lf 17044242358287) (lf 963869287243235380) (lf 17044242358287) (lf 17044242358287)) (node (lf 8523341883) (lf 9150539910550412492830) (lf 8523341883) (lf 8523341883)) (node (lf 1794139) (lf 909818389160312865) (lf 1794139) (lf 1794139)) (node (lf 3440913) (lf 8781559984283183562766) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 2483101701) (lf 3277083) (lf 747687700647411732) (lf 2483101701)) (node (lf 122608365592719) (lf 981886984287633466) (lf 122608365592719) (lf 122608365592719)) (node (lf 499745) (lf 9371729710346070769708) (lf 499745) (lf 499745)) (node (lf 8191345281055680184474) (lf 141303216980010) (lf 8191345281055680184474) (lf 8191345281055680184474))) (node (node (lf 95117487743115) (lf 3539273) (lf 909809593067388950) (lf 95117487743115)) (node (lf 11879653541) (lf 6346391609265000529936) (lf 11879653541) (lf 11879653541)) (node (lf 14564270217) (lf 9372026966613175435342) (lf 14564270217) (lf 14564270217)) (node (lf 1810593) (lf 6051207670890045292552) (lf 1810593) (lf 1810593))) (node (node (lf 7674638256168252833928) (lf 3416479) (lf 945846087204618276) (lf 7674638256168252833928)) (node (lf 11879702673) (lf 7822131139562495524888) (lf 11879702673) (lf 11879702673)) (node (lf 8781650092566125297862) (lf 1157559254048997388) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175194289) (lf 76969169551372) (lf 16175194289) (lf 16175194289))) (node (node (lf 50031738740763) (lf 963859941058854942) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622837) (lf 8855419025868775440412) (lf 16711622837) (lf 16711622837)) (node (lf 52232641470535) (lf 1071945232067444758) (lf 52232641470535) (lf 52232641470535)) (node (lf 17114718431) (lf 675618012786769934) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 22541129293829) (lf 3227943) (lf 108856349114388) (lf 22541129293829)) (node (lf 1368227) (lf 981897979403911246) (lf 1368227) (lf 1368227)) (node (lf 1515681) (lf 8855274920576303972398) (lf 1515681) (lf 1515681)) (node (lf 14832853205) (lf 945864784204152902) (lf 14832853205) (lf 14832853205))) (node (node (lf 43432789811215) (lf 3277139) (lf 7305649328194964455450) (lf 43432789811215)) (node (lf 11068316686594672508940) (lf 7600833256674315042832) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1495245659191222346) (lf 725156514947497992) (lf 1495245659191222346) (lf 1495245659191222346)) (node (lf 16711753897) (lf 8781343808202534502408) (lf 16711753897) (lf 16711753897))) (node (node (lf 10182981046451145187332) (lf 810737552788455440) (lf 945847186716180518) (lf 10182981046451145187332)) (node (lf 33538661834773) (lf 7600842268271616311320) (lf 33538661834773) (lf 33538661834773)) (node (lf 7583965201) (lf 909805195020738574) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028053) (lf 693631311784656908) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 102815008776331) (lf 837764099630121004) (lf 102815008776331) (lf 102815008776331)) (node (lf 104466222637210) (lf 6862972508620426952734) (lf 104466222637210) (lf 104466222637210)) (node (lf 14430134423) (lf 1157540563290570778) (lf 14430134423) (lf 14430134423)) (node (lf 3227907) (lf 738668407570071566) (lf 3227907) (lf 3227907)))) (node (node (node (lf 92919001325703) (lf 3522861) (lf 1071972167417741332) (lf 92919001325703)) (node (lf 98967322140834) (lf 1144034163059310682) (lf 98967322140834) (lf 98967322140834)) (node (lf 179226167279687) (lf 8043618185729653817398) (lf 179226167279687) (lf 179226167279687)) (node (lf 8523604055) (lf 6051162634893771505672) (lf 8523604055) (lf 8523604055))) (node (node (lf 113811198713999) (lf 3490145) (lf 1071941381091835930) (lf 113811198713999)) (node (lf 61026049810471) (lf 9297996761853464100880) (lf 61026049810471) (lf 61026049810471)) (node (lf 1679501) (lf 909815644542287880) (lf 1679501) (lf 1679501)) (node (lf 16980222125) (lf 9002758780282980319240) (lf 16980222125) (lf 16980222125))) (node (node (lf 100615985504407) (lf 819744752580083736) (lf 9002956955159259398182) (lf 100615985504407)) (node (lf 1098981675520925860) (lf 6346391615862070296604) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 185823505596499) (lf 91270269943828) (lf 185823505596499) (lf 185823505596499)) (node (lf 17114521783) (lf 9002758782482003574796) (lf 17114521783) (lf 17114521783))) (node (node (lf 85835946946058649289785356) (lf 963865988708352046) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12685107357) (lf 7896044219945569435678) (lf 12685107357) (lf 12685107357)) (node (lf 8120901657) (lf 945846087204503585) (lf 8120901657) (lf 8120901657)) (node (lf 3227913) (lf 945833992576647182) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13624270987) (lf 3375425) (lf 8781388851895389683734) (lf 13624270987)) (node (lf 26940786663461) (lf 5829873768000938803216) (lf 26940786663461) (lf 26940786663461)) (node (lf 12101460473106039095304) (lf 8043735281518988918842) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 778329) (lf 7453124191697502322696) (lf 778329) (lf 778329))) (node (node (lf 26939175854093) (lf 3252619) (lf 9003083049351756234778) (lf 26939175854093)) (node (lf 1071953480082833550) (lf 7526974227183351070744) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 114912858300615) (lf 738678858970333196) (lf 114912858300615) (lf 114912858300615)) (node (lf 140203773485263) (lf 8781559980984648679432) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 31337759285257) (lf 900809546141335580) (lf 1099009158747635754) (lf 31337759285257)) (node (lf 3825655861) (lf 9297933718055750565916) (lf 3825655861) (lf 3825655861)) (node (lf 51132995624981) (lf 134151224066068) (lf 51132995624981) (lf 51132995624981)) (node (lf 8523849819) (lf 7748542315054057996300) (lf 8523849819) (lf 8523849819))) (node (node (lf 52231030431771) (lf 1135006073083625524) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228243487) (lf 9298122870339612098590) (lf 4228243487) (lf 4228243487)) (node (lf 6241869851) (lf 1071947981584711718) (lf 6241869851) (lf 6241869851)) (node (lf 3178773) (lf 9003083042754686468110) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 9597689991) (lf 3440925) (lf 909817289648668692) (lf 9597689991)) (node (lf 8191210140627843104910) (lf 1144016570873266234) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 401441) (lf 9371783753541599313964) (lf 401441) (lf 401441)) (node (lf 999919527894007962) (lf 108856349179937) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 112711552835723) (lf 3293515) (lf 7453376400973216923670) (lf 112711552835723)) (node (lf 6789194545579406164104) (lf 7379409277394614468624) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 181424653697099) (lf 9372026971011221946454) (lf 181424653697099) (lf 181424653697099)) (node (lf 2105553) (lf 7305586267904576503816) (lf 2105553) (lf 2105553))) (node (node (lf 115459056910483) (lf 3539325) (lf 7748524313849688014884) (lf 115459056910483)) (node (lf 16174686381) (lf 9150296712871999160344) (lf 16174686381) (lf 16174686381)) (node (lf 8781650092566125265038) (lf 1157507577135939598) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662547) (lf 1071933684510261260) (lf 16443662547) (lf 16443662547))) (node (node (lf 1270064576834273307) (lf 810740302842593320) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1531963) (lf 9372026939125384740892) (lf 1531963) (lf 1531963)) (node (lf 12617996333166656798742) (lf 738675003700289562) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 2105473) (lf 9002686725987477143566) (lf 2105473) (lf 2105473)))) (node (node (node (lf 22541666230281) (lf 3424553) (lf 134148203560980) (lf 22541666230281)) (node (lf 3020234789) (lf 1144027565989544014) (lf 3020234789) (lf 3020234789)) (node (lf 2105505) (lf 9371864819434403758126) (lf 2105505) (lf 2105505)) (node (lf 14832804045) (lf 945866977925742625) (lf 14832804045) (lf 14832804045))) (node (node (lf 1216014782356914191) (lf 3424597) (lf 9002749782979330211866) (lf 1216014782356914191)) (node (lf 11879686285) (lf 6715398548333900709904) (lf 11879686285) (lf 11879686285)) (node (lf 14027432139) (lf 88519813005320) (lf 14027432139) (lf 14027432139)) (node (lf 16644636840) (lf 738665109035188232) (lf 16644636840) (lf 16644636840))) (node (node (lf 1237015) (lf 918823943845543952) (lf 909818389160411174) (lf 1237015)) (node (lf 64324987412501) (lf 7896026202248525037592) (lf 64324987412501) (lf 64324987412501)) (node (lf 14027448465) (lf 1071934784021995534) (lf 14027448465) (lf 14027448465)) (node (lf 1135043461982863572) (lf 738667307521572876) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 8043492070650799079562) (lf 963864889196724268) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4094124085) (lf 9297942726354516951070) (lf 4094124085) (lf 4094124085)) (node (lf 14430036119) (lf 1157559254988521498) (lf 14430036119) (lf 14430036119)) (node (lf 3293443) (lf 8781388847497343172622) (lf 3293443) (lf 3293443)))) (node (node (node (lf 110511187435657) (lf 3522863) (lf 693636808805924886) (lf 110511187435657)) (node (lf 161631296618535) (lf 1144052854756982908) (lf 161631296618535) (lf 161631296618535)) (node (lf 118210990497927) (lf 9371900852629469298742) (lf 118210990497927) (lf 118210990497927)) (node (lf 8523603999) (lf 7305541231908302716936) (lf 8523603999) (lf 8523603999))) (node (node (lf 96217938911367) (lf 3457381) (lf 945840589646479386) (lf 96217938911367)) (node (lf 61026049777679) (lf 9150503874056812068880) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028331806795) (lf 1071945231127920648) (lf 61028331806795) (lf 61028331806795)) (node (lf 138554170245292) (lf 945830694041763848) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 118208171532435) (lf 954852741401444376) (lf 115454224252970) (lf 118208171532435)) (node (lf 30239992635415) (lf 7379409283991684235292) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410819158163) (lf 10804936724) (lf 120410819158163) (lf 120410819158163)) (node (lf 139654621479094) (lf 945832893065019404) (lf 139654621479094) (lf 139654621479094))) (node (node (lf 103914386186381) (lf 1135002774548742190) (lf 103914386186381) (lf 103914386186381)) (node (lf 16980091061) (lf 9297996769550045495326) (lf 16980091061) (lf 16980091061)) (node (lf 14564384921) (lf 91262283989025) (lf 14564384921) (lf 14564384921)) (node (lf 3178765) (lf 909805195020877838) (lf 3178765) (lf 3178765)))) (node (node (node (lf 24740152582149) (lf 3506497) (lf 7305658333195195957270) (lf 24740152582149)) (node (lf 31338833174537) (lf 6641530507245635469328) (lf 31338833174537) (lf 31338833174537)) (node (lf 1646791) (lf 9371927876426256826426) (lf 1646791) (lf 1646791)) (node (lf 761889) (lf 675614712372822024) (lf 761889) (lf 761889))) (node (node (lf 82209907429036952849072136) (lf 3449251) (lf 7453232293481722200100) (lf 82209907429036952849072136)) (node (lf 3288719405) (lf 8855139800492854706200) (lf 3288719405) (lf 3288719405)) (node (lf 114912858267791) (lf 141296639754252) (lf 114912858267791) (lf 114912858267791)) (node (lf 1144046262788374734) (lf 6051171644292049518604) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 84628054252200188107194376) (lf 963859940924637212) (lf 1098987168514752562) (lf 84628054252200188107194376)) (node (lf 3825639465) (lf 7600842270470639566876) (lf 3825639465) (lf 3825639465)) (node (lf 102762974726248130400632852) (lf 738678859641421846) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 207816154382426) (lf 693632409685622798) (lf 207816154382426) (lf 207816154382426))) (node (node (lf 86441664234464075638292494) (lf 927841589735833654) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12819325103) (lf 9371927861033094037534) (lf 12819325103) (lf 12819325103)) (node (lf 6376087579) (lf 108856349114401) (lf 6376087579) (lf 6376087579)) (node (lf 3293461) (lf 82466727706644) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 1335431) (lf 3326231) (lf 747682203089190932) (lf 1335431)) (node (lf 105014032031895) (lf 1135007172595253302) (lf 105014032031895) (lf 105014032031895)) (node (lf 17114325175) (lf 9371765736944066543656) (lf 17114325175) (lf 17114325175)) (node (lf 121510733439179) (lf 111061479538730) (lf 121510733439179) (lf 121510733439179))) (node (node (lf 42334217805837) (lf 3227975) (lf 82466727870486) (lf 42334217805837)) (node (lf 92919941079177) (lf 7600761199080276983824) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490512009) (lf 9371927886321861476428) (lf 13490512009) (lf 13490512009)) (node (lf 1827033) (lf 74770146295816) (lf 1827033) (lf 1827033))) (node (node (lf 114908697059465) (lf 3219847) (lf 891802890870800420) (lf 114908697059465)) (node (lf 3288702993) (lf 6420178589958019465240) (lf 3288702993) (lf 3288702993)) (node (lf 131406606491851) (lf 909815644810723340) (lf 131406606491851) (lf 131406606491851)) (node (lf 1974385) (lf 8781289767206029213708) (lf 1974385) (lf 1974385))) (node (node (lf 972878685320454294) (lf 774708756708950046) (lf 1098993765584617522) (lf 972878685320454294)) (node (lf 8120639513) (lf 8855274910680699322396) (lf 8120639513) (lf 8120639513)) (node (lf 134705007206611) (lf 88520752775190) (lf 134705007206611) (lf 134705007206611)) (node (lf 8389566525) (lf 891790796242714638) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 11208351879) (lf 3440927) (lf 91262820859924) (lf 11208351879)) (node (lf 270361) (lf 1135017068199903304) (lf 270361) (lf 270361)) (node (lf 1564833) (lf 9372026947921477763116) (lf 1564833) (lf 1564833)) (node (lf 6241869853) (lf 130852689133618) (lf 6241869853) (lf 6241869853))) (node (node (lf 774704907479523466) (lf 3359055) (lf 9002920917566147346454) (lf 774704907479523466)) (node (lf 163831125229611) (lf 8043492064049366286352) (lf 163831125229611) (lf 163831125229611)) (node (lf 129207314800843) (lf 9372081028500401651824) (lf 129207314800843) (lf 129207314800843)) (node (lf 1990819) (lf 6051225685288554807304) (lf 1990819) (lf 1990819))) (node (node (lf 46730922074117) (lf 3506559) (lf 9002920925262728740900) (lf 46730922074117)) (node (lf 1378133375436881971) (lf 7527046284777389129752) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 7583965263) (lf 747686058359308302) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867061) (lf 675616913275142156) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 120407194837147) (lf 963862690173468712) (lf 120407194837147) (lf 120407194837147)) (node (lf 32439015923739) (lf 9297915704756752678942) (lf 32439015923739) (lf 32439015923739)) (node (lf 119311441649815) (lf 88521021210650) (lf 119311441649815) (lf 119311441649815)) (node (lf 2105599) (lf 7305604285601620901902) (lf 2105599) (lf 2105599)))) (node (node (node (lf 9740205143287027277828) (lf 3244331) (lf 134148203626516) (lf 9740205143287027277828)) (node (lf 3557138469) (lf 981902377450422358) (lf 3557138469) (lf 3557138469)) (node (lf 1671368) (lf 9371765743541136310324) (lf 1671368) (lf 1671368)) (node (lf 16980353181) (lf 1157555960211685458) (lf 16980353181) (lf 16980353181))) (node (node (lf 96216999387275) (lf 3490135) (lf 7748380193164053757978) (lf 96216999387275)) (node (lf 846773498580074636) (lf 8043591143241168617488) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14832738507) (lf 74769609531400) (lf 14832738507) (lf 14832738507)) (node (lf 16175161549) (lf 9002749773083725561864) (lf 16175161549) (lf 16175161549))) (node (node (lf 1252030385236410391) (lf 1134996725959720976) (lf 7748524314949199642662) (lf 1252030385236410391)) (node (lf 134702591025317) (lf 8043618169236979400728) (lf 134702591025317) (lf 134702591025317)) (node (lf 14027399313) (lf 88520752545812) (lf 14027399313) (lf 14027399313)) (node (lf 17114800371) (lf 8781388846397831544844) (lf 17114800371) (lf 17114800371))) (node (node (lf 1286173) (lf 810743601377476654) (lf 1286173) (lf 1286173)) (node (lf 4094074909) (lf 7896017198347805163550) (lf 4094074909) (lf 4094074909)) (node (lf 8120901719) (lf 90168610930724) (lf 8120901719) (lf 8120901719)) (node (lf 3449251) (lf 7453232281387094294542) (lf 3449251) (lf 3449251)))) (node (node (node (lf 900812294115631238) (lf 3309875) (lf 8781343815899115896854) (lf 900812294115631238)) (node (lf 100616656707719) (lf 6862873421732043227152) (lf 100616656707719) (lf 100616656707719)) (node (lf 117661167575174) (lf 8043699252721969889338) (lf 117661167575174) (lf 117661167575174)) (node (lf 14967038159) (lf 5534662808028219293704) (lf 14967038159) (lf 14967038159))) (node (node (lf 7600770206283894702214) (lf 3375473) (lf 8781541976481743814682) (lf 7600770206283894702214)) (node (lf 131403519221903) (lf 9372026932528314974224) (lf 131403519221903) (lf 131403519221903)) (node (lf 61029271330891) (lf 88520081440780) (lf 61029271330891) (lf 61029271330891)) (node (lf 62129856700463) (lf 945830694041829384) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7896026202252887867526) (lf 1134996726496591896) (lf 1071965570347876394) (lf 7896026202252887867526)) (node (lf 12416639143) (lf 8855148809891132719132) (lf 12416639143) (lf 12416639143)) (node (lf 981902380739747986) (lf 141300532297748) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1693423836756377656) (lf 945832893065084940) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 8117414157133615939724) (lf 918833290969448500) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228341815) (lf 7896161313535881281566) (lf 4228341815) (lf 4228341815)) (node (lf 14564270233) (lf 891803990382395425) (lf 14564270233) (lf 14564270233)) (node (lf 3293455) (lf 8781541969884674048014) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 89070240874630) (lf 3473689) (lf 945840589646282772) (lf 89070240874630)) (node (lf 122608365592731) (lf 927843788759089210) (lf 122608365592731) (lf 122608365592731)) (node (lf 516145) (lf 7527055302971760164908) (lf 516145) (lf 516145)) (node (lf 122610245001371) (lf 130849266024481) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 9887797121271134789636) (lf 3424585) (lf 1071939182068580374) (lf 9887797121271134789636)) (node (lf 101716168335497) (lf 9150287701274697891856) (lf 101716168335497) (lf 101716168335497)) (node (lf 14564270217) (lf 9298140911126400680014) (lf 14564270217) (lf 14564270217)) (node (lf 1810649) (lf 1071931485487005704) (lf 1810649) (lf 1810649))) (node (node (lf 7674566190327676371080) (lf 3342715) (lf 1098968476816850980) (lf 7674566190327676371080)) (node (lf 7583703057) (lf 7379409281792660979736) (lf 7583703057) (lf 7583703057)) (node (lf 122609439662223) (lf 1071945231396356108) (lf 122609439662223) (lf 122609439662223)) (node (lf 1657395039200477232) (lf 738667307118788620) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 32437673631771) (lf 837759151492251678) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622839) (lf 7600977378459460927516) (lf 16711622839) (lf 16711622839)) (node (lf 1098999269854716114) (lf 909815645481811990) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1153060609204125884) (lf 6051207674188580175886) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 13356032135) (lf 3309861) (lf 1071947978161569812) (lf 13356032135)) (node (lf 1319065) (lf 1117004868713644108) (lf 1319065) (lf 1319065)) (node (lf 1548449) (lf 9371765740242601426990) (lf 1548449) (lf 1548449)) (node (lf 8389369933) (lf 909835981346619425) (lf 8389369933) (lf 8389369933))) (node (node (lf 918828892453732493) (lf 3162451) (lf 6125057707475405668378) (lf 918828892453732493)) (node (lf 24741897609229) (lf 6420241635954756255760) (lf 24741897609229) (lf 24741897609229)) (node (lf 1053962173263995018) (lf 88520216551438) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 16712081609) (lf 7305604282303086018568) (lf 16712081609) (lf 16712081609))) (node (node (lf 46732801187861) (lf 756694357259911184) (lf 91262820892710) (lf 46732801187861)) (node (lf 168229171806259) (lf 6862972505321892069400) (lf 168229171806259) (lf 168229171806259)) (node (lf 5436448785) (lf 891790796242821134) (lf 5436448785) (lf 5436448785)) (node (lf 68727329169461) (lf 9002686724887965515788) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 120407060603019) (lf 1144006675268616232) (lf 120407060603019) (lf 120407060603019)) (node (lf 104466222637210) (lf 8043555122140730982430) (lf 104466222637210) (lf 104466222637210)) (node (lf 122609976631447) (lf 909811792090505242) (lf 122609976631447) (lf 122609976631447)) (node (lf 3162371) (lf 9002704740385986658318) (lf 3162371) (lf 3162371)))) (node (node (node (lf 84122371432583) (lf 3391789) (lf 1098987168514752532) (lf 84122371432583)) (node (lf 99517413531813) (lf 1080983768276009050) (lf 99517413531813) (lf 99517413531813)) (node (lf 47834058006599) (lf 9371864822732938641460) (lf 47834058006599) (lf 47834058006599)) (node (lf 8523604059) (lf 630578715964833800) (lf 8523604059) (lf 8523604059))) (node (node (lf 113809185431687) (lf 3408225) (lf 891797393312661530) (lf 113809185431687)) (node (lf 61026184060967) (lf 7822257235954015617040) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027432077) (lf 74775448141832) (lf 14027432077) (lf 14027432077)) (node (lf 16980517069) (lf 7453232278088559411208) (lf 16980517069) (lf 16980517069))) (node (node (lf 87421443301523) (lf 774708756306296856) (lf 8781559997477323096102) (lf 87421443301523)) (node (lf 134153036562613) (lf 9372026936926361485336) (lf 134153036562613) (lf 134153036562613)) (node (lf 50033618231379) (lf 90162369667092) (lf 50033618231379) (lf 50033618231379)) (node (lf 17114751191) (lf 7305658327697637818380) (lf 17114751191) (lf 17114751191))) (node (node (lf 51129237069837) (lf 918829992434565166) (lf 51129237069837) (lf 51129237069837)) (node (lf 8389107741) (lf 9297978755151535980574) (lf 8389107741) (lf 8389107741)) (node (lf 5973385241) (lf 909817289648668705) (lf 5973385241) (lf 5973385241)) (node (lf 3383707) (lf 78068681359374) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10403029131) (lf 3359031) (lf 7305649325995941199894) (lf 10403029131)) (node (lf 819747502366670982) (lf 8043465042451602014224) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 48933166964745) (lf 8043708259921224646714) (lf 48933166964745) (lf 48933166964745)) (node (lf 14966972575) (lf 639585916695986184) (lf 14966972575) (lf 14966972575))) (node (node (lf 7600842271574514024582) (lf 3482023) (lf 9002920919765170602010) (lf 7600842271574514024582)) (node (lf 131404458745999) (lf 6420169582758764707864) (lf 131404458745999) (lf 131404458745999)) (node (lf 61028197523471) (lf 1157507577001721868) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203907735759) (lf 7748524298456525225992) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 13745439023113) (lf 810737553593761820) (lf 1098989367538040874) (lf 13745439023113)) (node (lf 12282290327) (lf 6862963500321660567580) (lf 12282290327) (lf 12282290327)) (node (lf 1744981) (lf 115459526115348) (lf 1744981) (lf 1744981)) (node (lf 2040025) (lf 7748524300655548481548) (lf 2040025) (lf 2040025))) (node (node (lf 34636696870935) (lf 981883685752750132) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228309039) (lf 9298113863140357341214) (lf 4228309039) (lf 4228309039)) (node (lf 6241869907) (lf 909818394999078950) (lf 6241869907) (lf 6241869907)) (node (lf 3457297) (lf 9002920913168100835342) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1409392645) (lf 3293467) (lf 90162772344852) (lf 1409392645)) (node (lf 7010483411371519295630) (lf 1080966176089964602) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 466993) (lf 6862999537914772619308) (lf 466993) (lf 466993)) (node (lf 999920078253867162) (lf 134148203560993) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 112709673787531) (lf 3195211) (lf 945838390623223830) (lf 112709673787531)) (node (lf 101716168319113) (lf 6420178585559972954128) (lf 101716168319113) (lf 101716168319113)) (node (lf 1663051) (lf 9372081009808703979598) (lf 1663051) (lf 1663051)) (node (lf 1777873) (lf 6124994647185017716744) (lf 1777873) (lf 1777873))) (node (node (lf 10403111059) (lf 3441021) (lf 1071946878650040356) (lf 10403111059)) (node (lf 16174686383) (lf 7895918115857467949080) (lf 16174686383) (lf 16174686383)) (node (lf 8191291231262545068174) (lf 88520215658510) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1974481) (lf 891789696731086860) (lf 1974481) (lf 1974481))) (node (node (lf 1270046982769180699) (lf 981874339568369694) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12416524441) (lf 9150566931048665137180) (lf 12416524441) (lf 12416524441)) (node (lf 47834326425623) (lf 1157555956185153558) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114718399) (lf 7305586271203111387150) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 40133315338245) (lf 3260711) (lf 111055640805396) (lf 40133315338245)) (node (lf 1351717) (lf 1080977171206242382) (lf 1351717) (lf 1351717)) (node (lf 2105529) (lf 9150422825756193669166) (lf 2105529) (lf 2105529)) (node (lf 14832853197) (lf 1071965573770756166) (lf 14832853197) (lf 14832853197))) (node (node (lf 43433863553039) (lf 3293523) (lf 7453223280784909303834) (lf 43433863553039)) (node (lf 11068316686594672459788) (lf 7895981161854204739600) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 12249052440094493458444) (lf 1157502079175065608) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16644964552) (lf 9002704737087451774984) (lf 16644964552) (lf 16644964552))) (node (node (lf 10182981059645553180693) (lf 819744752043212816) (lf 1071947978161602598) (lf 10182981059645553180693)) (node (lf 64325524299827) (lf 7895990173451506008088) (lf 64325524299827) (lf 64325524299827)) (node (lf 14027448525) (lf 909815644944941070) (lf 14027448525) (lf 14027448525)) (node (lf 139104933028021) (lf 7453178237092054122508) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 120407194820747) (lf 900814494413422636) (lf 120407194820747) (lf 120407194820747)) (node (lf 12617998490) (lf 7527055295275178770462) (lf 12617998490) (lf 12617998490)) (node (lf 14967038151) (lf 1071945232335880218) (lf 14967038151) (lf 14967038151)) (node (lf 3252619) (lf 7305649321597894688782) (lf 3252619) (lf 3252619)))) (node (node (node (lf 110511187370119) (lf 3359023) (lf 1098993765584617492) (lf 110511187370119)) (node (lf 98967590576290) (lf 1117024659922944112) (lf 98967590576290) (lf 98967590576290)) (node (lf 179226167328839) (lf 9371783759039157452854) (lf 179226167328839) (lf 179226167328839)) (node (lf 6376054815) (lf 6124949611188743929864) (lf 6376054815) (lf 6376054815))) (node (node (lf 96217938911371) (lf 3514795) (lf 1098962979258712090) (lf 96217938911371)) (node (lf 34637770743823) (lf 9371783738148436525072) (lf 34637770743823) (lf 34637770743823)) (node (lf 14832738445) (lf 1157536164036034568) (lf 14832738445) (lf 14832738445)) (node (lf 138554573144268) (lf 74770146476040) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 118208171548823) (lf 837759151089598488) (lf 9003083055948826001446) (lf 118208171548823)) (node (lf 1499191) (lf 6420178592157042720796) (lf 1499191) (lf 1499191)) (node (lf 120410953392339) (lf 141298384551956) (lf 120410953392339) (lf 120410953392339)) (node (lf 139654621708502) (lf 76969169731596) (lf 139654621708502) (lf 139654621708502))) (node (node (lf 85837127663781805736280084) (lf 981880387217866798) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091067) (lf 8043618172535514284062) (lf 16980091067) (lf 16980091067)) (node (lf 14564384981) (lf 1071946878649925665) (lf 14564384981) (lf 14564384981)) (node (lf 3260681) (lf 1071934784022069262) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13624369291) (lf 3408193) (lf 9002749780780306956310) (lf 13624369291)) (node (lf 31338833174565) (lf 6198808649475800924176) (lf 31338833174565) (lf 31338833174565)) (node (lf 1477229061658451976) (lf 8855419042361449857082) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 778321) (lf 7748272096877392019464) (lf 778321) (lf 778321))) (node (node (lf 26939175854089) (lf 3375481) (lf 747687700915863588) (lf 26939175854089)) (node (lf 1071961176731410574) (lf 7600761203478323494936) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 131405666967755) (lf 1157516373094875148) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773485231) (lf 9002920909869565952008) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 48929945329673) (lf 918823944650850332) (lf 909835981346619442) (lf 48929945329673)) (node (lf 3825655849) (lf 9371720694350722990108) (lf 3825655849) (lf 3825655849)) (node (lf 64327135158293) (lf 141303619682324) (lf 64327135158293) (lf 64327135158293)) (node (lf 8523849787) (lf 9002920912068589207564) (lf 8523849787) (lf 8523849787))) (node (node (lf 34636696838159) (lf 1144013272338382900) (lf 34636696838159) (lf 34636696838159)) (node (lf 8523341871) (lf 8855419026968287068190) (lf 8523341871) (lf 8523341871)) (node (lf 52232909905995) (lf 1157555957258895398) (lf 52232909905995) (lf 52232909905995)) (node (lf 3195157) (lf 738672804676943892) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 10134560903) (lf 3473693) (lf 945846087204503572) (lf 10134560903)) (node (lf 8191210140627843072142) (lf 918844286085726280) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 96718788214909369626001440) (lf 7600977387255553949740) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1810525) (lf 108862456250418) (lf 1810525) (lf 1810525))) (node (node (lf 95118293082253) (lf 3342667) (lf 8781541974282720559126) (lf 95118293082253)) (node (lf 32438747504683) (lf 7526983229984559317008) (lf 32438747504683) (lf 32438747504683)) (node (lf 181425459003467) (lf 9372081014206750490710) (lf 181425459003467) (lf 181425459003467)) (node (lf 1712289) (lf 7453160220494521352200) (lf 1712289) (lf 1712289))) (node (node (lf 15944596496389) (lf 3359103) (lf 8781541981979301953572) (lf 15944596496389)) (node (lf 11879653521) (lf 9297870665461944008728) (lf 11879653521) (lf 11879653521)) (node (lf 8781650092016033906830) (lf 725164211931660302) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990867) (lf 1098955282677137420) (lf 1990867) (lf 1990867))) (node (node (lf 1270064576834289691) (lf 837761900606865448) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 4094124075) (lf 9372080982320913285148) (lf 4094124075) (lf 4094124075)) (node (lf 119311441748167) (lf 738678859909857306) (lf 119311441748167) (lf 119311441748167)) (node (lf 1056895) (lf 6051225688587089690638) (lf 1056895) (lf 1056895)))) (node (node (node (lf 40133852274697) (lf 3457321) (lf 108856349179924) (lf 40133852274697)) (node (lf 29139809902597) (lf 981901277938794580) (lf 29139809902597) (lf 29139809902597)) (node (lf 9445588753034933305504) (lf 9298086850338686091310) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16980353237) (lf 1071967772794011722) (lf 16980353237) (lf 16980353237))) (node (node (lf 1216014783430656015) (lf 3473749) (lf 747682203357724698) (lf 1216014783430656015)) (node (lf 103915460010125) (lf 7379481334988652527632) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027432139) (lf 141296371138568) (lf 14027432139) (lf 14027432139)) (node (lf 136355549610152) (lf 7305649318299359805448) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 30238650343447) (lf 927831143100301328) (lf 945847186716246054) (lf 30238650343447)) (node (lf 31339638464533) (lf 9371765728147973521432) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027432137) (lf 1071945231530573838) (lf 14027432137) (lf 14027432137)) (node (lf 1135043461982863540) (lf 738667308058443788) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 8043618172539944263826) (lf 981879287706239020) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 4094124077) (lf 6862999530218191224862) (lf 4094124077) (lf 4094124077)) (node (lf 8191327264458147414166) (lf 747687700647411745) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3318163) (lf 9002749776382260445198) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110512261177481) (lf 3162419) (lf 693636809342795798) (lf 110512261177481)) (node (lf 161631833489447) (lf 5756068777307456864272) (lf 161631833489447) (lf 161631833489447)) (node (lf 118211393151111) (lf 9372026953419035902006) (lf 118211393151111) (lf 118211393151111)) (node (lf 14967070935) (lf 7453115184498247565320) (lf 14967070935) (lf 14967070935))) (node (node (lf 113810124955783) (lf 3506533) (lf 1071941381091901466) (lf 113810124955783)) (node (lf 91277957943850287122169870) (lf 9371864802941729341456) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523139599) (lf 1157555955245629448) (lf 44535523139599) (lf 44535523139599)) (node (lf 138554572898476) (lf 1071931485487185928) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 118209782210711) (lf 963859940656201752) (lf 130849266090026) (lf 118209782210711)) (node (lf 34638307581975) (lf 7526983236581629083676) (lf 34638307581975) (lf 34638307581975)) (node (lf 133604958691475) (lf 17247387668) (lf 133604958691475) (lf 133604958691475)) (node (lf 139654218825910) (lf 1071933684510441484) (lf 139654218825910) (lf 139654218825910))) (node (node (lf 121506572230797) (lf 1144009973803499566) (lf 121506572230797) (lf 121506572230797)) (node (lf 12684992669) (lf 9371783745845017919518) (lf 12684992669) (lf 12684992669)) (node (lf 14564368585) (lf 91270269976614) (lf 14564368585) (lf 14564368585)) (node (lf 3244301) (lf 945833992576712718) (lf 3244301) (lf 3244301)))) (node (node (node (lf 24740957921293) (lf 3522881) (lf 7453232285785140805654) (lf 24740957921293)) (node (lf 10920724719606218145800) (lf 6715317483540607893520) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 13490512009) (lf 9372026955618059157562) (lf 13490512009) (lf 13490512009)) (node (lf 729121) (lf 693629111150739464) (lf 729121) (lf 729121))) (node (node (lf 82209907429036952849055752) (lf 3473785) (lf 7748380198661611896868) (lf 82209907429036952849055752)) (node (lf 3288719401) (lf 9297861658262689251352) (lf 3288719401) (lf 3288719401)) (node (lf 131405666967695) (lf 88520081686540) (lf 131405666967695) (lf 131405666967695)) (node (lf 1144046262788374702) (lf 639588115719241740) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 119307280507017) (lf 981874339434151964) (lf 945866977925742642) (lf 119307280507017)) (node (lf 3825639449) (lf 9371756723147742019612) (lf 3825639449) (lf 3825639449)) (node (lf 12544308438262711230484) (lf 1157516373765963798) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 207816019886138) (lf 738668406630416398) (lf 207816019886138) (lf 207816019886138))) (node (node (lf 86441664369572614550798358) (lf 954863187500105782) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819325087) (lf 9372026940224896368670) (lf 12819325087) (lf 12819325087)) (node (lf 6107586635) (lf 108862456250410) (lf 6107586635) (lf 6107586635)) (node (lf 3326229) (lf 891795194289242132) (lf 3326229) (lf 3326229)))))))
set_option maxRecDepth 524288 in
private def p40866 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x306435191d51bb530663d387ab18c21ea46318723185e08dc3d387ad18be1ea4631879d00f60b0c60c8309079a0adc42788510f8a1f2447489190f1219ec3874c2f985e1a8c3d387ab0f5a317c3d48c630f3a1a4c21e843103d22e0431983cf0f12244c3e288e919c21cf48d884410dbe316c127852d180e3456186870e99c310c421b834e985f1a8c3d387ab18c21ea46318693087a10c4623873f0e4e4b346bb8d1503d230bc5c08ce1039236f262bc3b118ad4b3e70d83a91c594b363d687a91bb64b2e16184d50dbd376e3d387ab18c21ea4631843708620d5462387271bb635dc19c8e2ca59348ec47c4c2f8f4e10c4349843d03d22e0468a8d77039236f46178d770f4e10c4349843d03d22e0421b92c7167e04841a78c46a58f1a6421e8437030e007c0c54d4583d22e02670c7a70d3210f421b8431022e0d3c0c38d77188e048459f4c2f8f4e2824349843d086207a45c0800f1a2a1e9c504869d087a10ec2188c2f00e60444670826f159a0a1c03f82c7183130be6fc87a7087610a40398e1b1a8a0bc41698c2e99c335143d3869d087a10ec670811301e62b32962c3a923d14b0e03981c4a5831eb43d486c10dad48562aa88b5800222d447287b8920b0124418c8310fa324143e8483b9076485422a52bf86ba477295ec43b085200ac01282f0a577046c039800ea57317fc2a952b78f4e19b435052b587fe06d410e5297a52a4a5a5bac319049e0a721dfd2b507860efc5ba52b596de0f345c552b38f46171c3258682a5171a2c3d3928a835b10a4345821c835306b40d4800ea56308b40f252af8a6e111a956c683250a2342955c683247e247c46652a987b608b40d581e4a54f107c9428878a4e749cc32c52a5845a0f541fd843ea32310cc2119190a547221422a52298bbe163a0e0c2d3245106fe0e08009037d4a3e29c928ea543177c22552918d161a3421f528f8cc24a7c948928f0bbe1a8294fc6350c6e112a94ec4a30a2d4a6e43b841ea5330b4c12e52918a724a44350529784e20a72939d273083d4a56119823505394a4e3ae87590e3e003c22e85bea52311ec28b528f8946112a946c45b001d4a2e28b851d0d8a1bfa944c3a9065d4a1e3e688d8a3c7098c1b84803a3c6200a942c76725071f1c47d52818d06206c48a88ce90d7497c0ea4345868a49b4435527f8c821914225527d845a191405281e69177245445d48d58f962354341527b8c0a1eea93cc3cd10a549de343851690a718bc15b84bb10a6229646b88a4a4eb0dd420f923f24e721d448fc921123d49c64838802a4df0d1420f886b122a21da936c7c524d723e43b25269833e499e459881391ea204a932cb1f0e4e2c72931c31907b2093c163486d845e493434c843e903b076c1a2881d11fa21b2930c24f07b20d320c1c22f0305085e1158216a4bf208420f87cb10f9355e6aa8d57087d49766ef8de1087d496e03884c5015149661fd83aea4af1554900d201100549564728848a4a712cc24f525180264072927c4b30939470624e91c10549493611781888fc31f844838896a497127c924c8991165491e465890ca48b1f8c44352058b2e481422a523d879e48f23f1c8f50fc51e4e3cf86550f251ece22988850f66225c24e52438b6215b2920c76b0eb51ede3f187b7106a097232cc79f0cb21e4a91fc79f0f2548f63d08633083e076c43b923b922a206a91cc41f11da23bc43d522f86ba48ba3ddc19f102a1eec91bc89b094148d648a88e8a46722cc484c8f5121148c623e8460a45f051c402c8050f7620dc12f522d800611a2460c9211181229e49088a6a457470424f51af85a646bc1515229a35e472a913c41f10ee1f1442782b6a44b20dc911c8e51009324e3d687a90f4e325c3728c92a4431a4c345843d085206cc30b81190435478638f91e0a43f483c229488b9196222a8e5c2d3054d213600b91f70002472c40947c38f8621323dfc84b0f7b00043df87bca43b128490dd1c1054d48663e1883aa42f20ec22b92158f862232909c9070fc147768ee8260a4231eb43d586b70d7211ac139845304ba483e44588cb1071483644287b32417225c2505209a406115a903c457240b1554901c8852403241c458489991ea22628ffc58f18b947ae3d687a923d547f6262844aa3f70b1c36c51f98f5a1ea426286d6908f211c3db88b30aa51fd648287f4a3ef07240ce51f5865a479c2a951f3919622da8f8c8e5116947be23e86b6a3db0b5415151eb89861b5a8f4c555065e479e45b88cb10cd479616e8260a3c7241c43051e18f561e9c21b84290eae1d642da8370a3bf097c8eec8330f66218419751db825235da8ecd19910c1475e19588610f6620cc12f51d58f561ea421b843106961cfa8e9c33b06591f7648287dca3a3239443251cf893e47360008899239723d43da51c980a6044a8e3c101003a471603680e8a37b01b48de51c3a37e12828e0c84b237f232c44e51bd8052003a8ddc4e3237312848dbc457234a225a8dac2a9054546ce139825ca3631eb43d586b6a35f21143d9883304b946b6012800ea35701b400e800ea35301b400751a790960a9a8d2c9071109468e47a8846a343115423586b6a33f0b548cb919d84c2466e4229199920e20ca6cbc4e308ad36166cb82d51b09465e16a82a6a32b0b54130519389c612828c8c23505e1463e298830d0e19) (ReplayFast.packedGroup 6 0x1eac3d68ca502a62d3c1c385d5044e01ec3ce80f8879b1e9c3d587ad194a054c5a783870baa089c03d879d060203e63e580fa81c3117401380b1068a1e9c3d68153169e2b9c15987ab194a0e1c2ea822700f61ea4653879d01be03845ff8c4307ea0c041e680fb01f219dc297816f1466080c220882319321f3c39288f70ed10f363d387ab0f5a32941c385d5044e1ea4653879d086e1fb43f787c70f9223ec43d8769083e1c9c1e68c5116ea309a22ec7a70f5a054c5a78ae7068a117434e843b08524bb4276884f251513b61a287a70f5a2b9c3d58ca502a62d3c2ea822700f61ea4653879d192a21e46218703016e0c046a08d3301f613b427187ef1a721f2426288d3146618bc3414879887610a4427c26505e1117600280030f5a1e9c52c87ab0d1610f4214802d0052087c5ff845d0d6e32749468141192a02d468e47cba50a1fb21a2c7ad0f561ae2159c7a70f5a2b9c3d58ca502a62d3c1c385d5044e1e741a282b30a5e14a42998a33192a32044278c0b007a1f2a427c7ad0f4e29640018005251a1ea465387ab194a1a74345805925da110407084c51932145439286ff24d635da1a2c7a70f561eb46528153169e0e1c2ea82270f3a0c1c61383450f9705f422fc8110f9624043b342b38f4e1eb457380030f5632940a98b4f070e175403d87a9194e10ec21b92f3006600fc01e8c8118164be414e8345184e02ac05382b30e4a110464c42b388621a4c21e81e50f521e9c3d68ca7079a08dc3d58ca502a62d3c1c385d5044e01ec3ce876911f223ec22f8d5f0f8a1f1c5ff884f10f20694159841f074631fa1a2c033086e10ec3d387ad007a302c97c829d046e1eac65283870baa1ea4653879d25ee2dd4628872706894be63d687a70d1610f421480270056099468c821f188602cc5ff52f78f521e9c3d68ca70d2610f421b8431079e0f241e18b9d18a231fc0f28b75034a009c1328bff1a3202cc62152f3844e05f407f880d11fa1fb222fc22711f624043e387cb0fda21e440880fb083e07dc0bc445d8f5a1e9c34e843d0876117c011845d192a044c6408ae7007e02d465d52ed8f4e1eb434e843b087a044c573868b0a5214bc64a8a33098a145a0a9d2c725d64bb43d387ab02a605443ae48718f9a21c2976d2eb027a01ec3d687a714b210f42188429001e01b40378071190a06b45ce8bff25da105c0ac8c9d0cae4bcc0c792f0a5eb0b6c6fb52f38f521e9c3d68ca7079e18cc11284310852076440c87cf104607fc1f592f1876a31fa976c7a90f4e1eb465383cf0c660894349868b07e24bc40ec88190f9e208c0ff865125d94bc63d387ad0d261a2c977486f924221ba977c19125db18646504c858d2610f42188c84a5d710f421b8699030d4a0611281910ca24a040ec52e9870e1d940be92e792024b9646b8810a5c737ac70182d51c7138b603a8027001d37e60ac924c9b7b0f3c0ed467b8e4e19ea6cdce2d1bf210dc2148d9b06e236f2970c7ad0f561ea439e86a30db14b7e34180fb25b6234a96ed2d511994b6e3e487eea5b3208c10052d791ce4b564908822a5a70a1c12a52d18aa2479c19552cf8f561ea4353873ea59b17fc962526b8d461cf212ac23304a9498634187692506234291acc450dce325a8ffc7ad0f561afa8edc72723b5475621b84310695386e24884469bb71eb43d582930d7136f61ae841699171f343f94c89803e0dc2643c309079a0adc3879235109d2076112881c990b01bc0f24c5f883e21e43e388fb0ed1313e3ce926a987b1a7421e843b00be04525c9c7ad0f560a2435c4a3394662e4c3d487ad0dbe1eac62f824f0d7128ce5c987a90f4e28cc3d58c8b191a313c635872718be4b0412a82891c96386c3d3843b08520bcc6fc82d51879317e3d487ad18be1b7a635c7ad0f561ea439f86a30dad318640d891510152e4e3d587a719161ea46468b930e4e31846274b938f521eb436f807b0f4e32243ce869d0d1610ec21486d725821b0c6358b93013e2b7c114830f0a6a1c3c47887cb0fe203ec05882f70a3630f405b8c8498d71e9c3d48c8d0f3a1a4c34584310852089431983cf0f12246c3e5882103b206341da861918d6064c6434d458f9223b2630c7a90f5a1b7c161843708621c841aa4c5f887610c41634c5d8f5a1eac35c80610d6d316e3d587a70eb1316647f889191de22425bfc12902462dfa421c7cd1085315e1278354983301dc0074c07813a003a5c0c30f0a6a03fa20bcc190f4e1eac63087ad0f521b5c62b8416967f0c3c29a870e8cf70f243c444178cf61eb43d48c190dae1b643d38693087a10c462d8417170202940f444178f4e1eac63087ad18be1ea4631879d0d3210f421b8633079e1e246238913082e0e141c387c5180e2cfc474818b0e1e01842988c5898b71e9c3d58c610f52318c34c86930e421c948ff4c47879e18cc617c7690f1223e4566c915122519ee3d687a918321b5c36c87a70f56318462f8c630f3a1a4c21e8431185e301c1c2830d188e316c3b488f911f61f143e3891311d61c3c33d85350f122b341e780a31a89316e3d687a918321b5c3d387ab18c2315e2e685d118ba110462c4c478f521e9c3d58c610e46318a2bec7250b9a18ac3b4857d117623e2617c7ad0f52306436c87a70f5631846318a09086e10c42148c2f24c2311c39392cf18ad30be38e86a89833)) (q (ReplayFast.packedGroup 6 0xe1c2ea87a9194e0f3c319879d0e4230ba07bc7a90f4e1eb465387ab194a1e741e68b4f0baa0e1c07b8721188d03de3d487a70f5a329c31983cf006603dc1e68b4f0f5632942ea8387035a04846708c50835b08940d640f781ee03d409e87ad0f4e1a4c345843d0852063410d92ef17fd0d162e68225070e048c0d6c17d18c2075a07bc0f7035a1eb43d386751942184403b80f5082e04f43d687a714b21a64345843d086e10a4007801d0046087c2df8bff193a05041a244178c2204f43d687a714b21a64345843d086e48840c38bff169e04fc0a08417193a16fc3a986a908fe129422340f78f5a1eac35b87ad0f4e03dc64c86bf0f5a1e9c0d6818d0f56329421d8429086210dc07a813d10da2d3c1c385d50f52329c1e78633044a1e740b781d710361f1447c876681ef1e9c3d587ad194a10ec2148431086e03d409e886d169e0e1c2ea87a9194e1e74392926d01ed1afe3d387ad0d3a10ec21e8059022a2b9c65b8081088228ca33ac5ed035a13b603b845d8d86130c25741ad8f5a1e9c0d68ca10f521e9c3d68ca7086210a43bc92f0835b03d409e87a70f5a1a6421e8437068a06b43d387ad08521a2c07a813d087a086c5ff86930282327422e8c990aae185a22ec1231a990f3607a813d25d506b63d387ad08521a2c07a813d087a086c5ff818f035a31fa1a2c187169d0ace3d687a90dbd06b62188429076903d607a87c512261ea43d387ad194e0f3c31987ab194a1e7421b84310cf61e241598c5081ef1e9c3d689130f52329c1e786330f5632943ce87250f1103d63d487a70f5a329c1e7822500b21eac652869d087a10ec40588f901ea314407b8b4f0baa0e1c0bd81790066048c08a8c9915ce00f401f8c0b190206b411b824f184e01fc1838441146614bc42941ad8f3a10dc218834481ef1a6421e843701ee061a0aec71b0e7903de02c87a70f561eb434e843d087603dc573811500b6017435f40f78f4e1eac3d68ca501ee327407a8c5102ba0f341c281ad18150f363d387ad01ea314407b8c9d11f20f321a2c34506a90f3621b87a70f561eb465285c70f3a10c41a783458e421d920d6c43d086e1a640c58033258e1e9c3d587ad194a171c46787eb0f52329c319822514b21e740308c810a661a0c95980fd0cae32840588bff029e06b40db800e81ef1e9c3d688770f52329c1e782250f5632943ce815702b22ffc20b837b07e2107c3d387ad01ea31443d58699087a10dc0c580f702ba2b9c02d86be82bb01643d687a706160c1c6059263184d03de3d687a700ba0184573830b181503d643b882510161ea43d387ad194e0f3c11280590f5632943ce869d087a10ec1c08153169e057433a85c70ba2327464092eb02ae05645ff841707e2107c10180b102222b9c07b87ad0f4e1a6421b840f061603d4605820300c22ffc0ab924c81ef1e9c3d687ab194a05742e88c810b8e327433a880b02a62d3c1c08877104a1ea465383cf044a01643ce8cef02ae05645ff841707e2107c101830b01ee302c0308cb682bb1e9c3d687ab194a0e043d48ca70e4e313a0a9c381044a1754090817880b31ea43d387ad194e1eac652807b02a62d3c11385d5070e057462883cd09da1a4c21e843103ca1ea43d387ad194e016452c806f0352003c63f81ab06890f363d487a70f5a329c3d58ca502ba314439383cd17fe01640a98b4f070e175403d8a590f3a050409f8c9d082e1d4c3b288f90f8a206c3f78b9d0f9e01bc007811b0e7e11723f7c2270c6604846de47cf8d2610f421881e48f9723bc41f415d82ba10dc2188b9306951f263d587a90b121c7439e47c7822e19de037800e8c5f23f440643cd8c5e057402c87a70f5a2964345843d08520dbc10f91a90f4e1eb4214868b087a18bc0ae836f043606343d58ca502a62d3c1c385d5044e01ec3d48ca70f3a0f3408d8b9d08ba18cc1e7872103b24b243b2462f8f4e1eb40a98b4f0f561d6438d871f08bb1ea43d387ad194e1eac65286990d2610dc218834f0b1e1172276cb9d0c6604846de8c6102f10f36349843d086206840f2415d80b21eb43d38a590f5613b41e6800f0c5e2ffc0ad815d0eb918be3d387ad09da016452c83cd001e054c5a7862f0e421eac65283870baa1e7493687a90f4e1eb4653843109da016452c83cd001e045c349843d03ca2e741e7863302a62d3c08c822700f61a2c40d81d90322185c650462f8f521e9c3d68ca70f56329434c8693087a10dc2188119022e0d3c2c781e518a232645bf87271aed13b621b843109da0d3c21b84290e360dc462d44ed8f5a1eac3d487a718a213b43d487a70f5a329c3d58ca50e4e366a276c71b0e7d117664c91db18a10f363d487a70f5a329c349868b086210a40378071076a186463f83458ef23282159c721069d03e636086fc81971b0437f40598f4e1eb402c80dd004a009c06680cf18861c0c0658d851afd032e3d387ad00b2054c5a780dd01962ffc0138025086e10a409f8371082d03763d587ad0d3a10f421d811300a6014435f40598f5a1eac1a280dd00b21ada070c7ad0f4e1a74945870281bb46c41a282b30f4e1eb457387ab194a054c5a783870baa089c3d48ca70f3a1a4c21e843708621174058802701c2325429483cd188603745ff865b01f2103c1838c2716ea314439381210ed22e7447b81e50f9e063496c40f98f4e) (q (ReplayFast.packedGroup 6 0x163c2af855910a5033e3e287a90f4e10f434e86990d2610ec21b84310ed2044c57480cf031607a45a88b9f01c2048c3e48c9b236211045c992c101b903866758cbf01e63462067c0cf0f521e9c52e843d0d1610a40708c01043e1f1c10e40e18f521e9c070807b0d3a10ec21e876902262ba43d58ca900b21a64345843703162d4407f8c8303ca00f460688111a32359c05980b50c2a311464b8d730a2e1be48fc41e58ed21e9c3d4869d087610f40898ae901c21a6402c87ab195201ec21b818b16a203fc64187ad197e204435c40ff8baa14d41878229007e03fc23b87f311022252070c0cf0f521e9c52e80e1190a003a070c7a90f4e0384641869d087610f43b4811315d2033c06687a90f4e297421e86990d261a2c21b8431031607945a887c7023606ac01f858f0b7e328c66d8c9b0a9e327a070c0cf0ed21a6434e882d0f4e1ea421d843d02262ba452e86930d1610dc2188429031632fc68c8d6703ca2d4401e86150f8e30346b9821f1a920384600813f23c6318a416c0cd0f521e9c52e843d0d321a4c21b8431031607945a8806f001e046c914834f193604a4629481b823619da408c0cd0f521e9c21b8431173e048c0908c9b18a611041aa824f015d1f2606687a90f4e10f43498437086207a41aa8b9f0242314a3b4c491236118563d487a70d3a1a2c37084ef0a3a325a06ec69d0d1610ec21480dc88b7314c3948c9a81bb147417c80dc819f033c8d840dd8f521e9c64b8059188a1b9c3b440cf8f5a1a74067845b25161eb43d5843b0852213c35c40cf8f4e1ea406e8ae9192e033c30a92bd0ed31ea43d38c970f5a311438180b71a8118563d487a7192e185406780dd15d21eb421e86990d1610dc2148189043e2d4460080b51976350401e870310f2303230ac0cf00b2149c3d387a901ba2ba418782290f3a10f434584290066007c10f8c01016a1c3407e84b791e20ace46b87f081bb10f434e843b2391033e00280030f521e9c52e80590f561a64345843b08521b843738c4505f209a40159292819b1ea43d387ab195201643ce872105664b1c5a88227070e17543b488fb11fa1fb447584b700f6033406e8ae9061e14d438680ff0dc200fc01e8c83181a033c64b88791021033e34e868b08b61472066c4b700f61ea43d387ab19521c8415992c716a20e1c3ce85d50ed223ec47e88eb0fda089c02c80b10bee2ba406680cf188a325c18185270dce1c322fbc30f0a6a03ea25bc7a90f4e1eac654872105664b1c5a883870f3a17543b488fb11fa1fb41138059087a1a4c21b843103d22e7c25b8ae9061e14d42fb86150162009c07d80fd00fe020401f803d185232346418c0d16ea11043a2461580b21e9c3d482b3096e2ba4187879d0f5632a439092c716a20e1c2ea876911f623f447585350e1a1b8434e868b087610a430a87c9005a00ac28e82f9246920463738c448f931f240798d1902de34723e4cceb02de33ba30ac7a70f520acc25b8ae90bee016429a84310d2610f40f48b9f0f5632a439092c716a20e1c3ce85d50ed2240446b881111f623f446882270d1610a465d8cb7197e05ec0e9813d0d06087c0fc8c008bef0164187879d0f521e9c3d58ca90e420acc9638b51070e17543b488fb11fa23ac29a870d0dc21fb4113843d0d3a1a2c21d84290066008c010801f003a03f410f851d05f2300464b80b9188912de21e869d0876045400e811085671c843d487a70f5632a43d6879d236212dc1598b51070e17543b488fb11fa23ac2fb8c3d0d7117de02c87a90f4e1e7459f8ae88567317415944b785661ea43d384b718ba2d4225bc07b056600cc39087a90f4e1eac65480590f3a089c1c385d50ed223ec47e87ed096e2e0457444b78f560acc8d887ad00be1ae2159c7a90f4e1eac654843d086e1a640c58b510baa0e1c390879d0ed2240446b8811044e20fc09e817b236223ec47e88d111f22454450869d0d2610ec21887c91036110464684b703d204545cf8ae902a600f46298c0d24c60aca25bc0590a5a1ea43d38a5d0f3a10f4349868b086201ec3e381e5173e18c434184b7092e185465185f70bf636d240dc7a90f4e1e74390843d086e1a640c58b510f5632a441f813d10361a4c2188c9b0896048c5cf81e503d2026c08b882c907f1f143e4883e90a71eac3d38756907f1a6434585bf0f561e9c38d87568fdf18cc6de87ef0f1116ce2d98162905b003c21b843104660d2c967482188fe111a40dc227070e17540bc92e70ed1203631983cf0f12075c3f7c91b0fd7235c41047cf88fe01a23e6c71b0d5119d633a8b9b171a06545b647c58f5a1eac8f746758cea2f7c0c88c7c8ea71f3441646bfa4721c3a33ac193031e2ff220bc47d08c90f3636191ea835b0eb415240f781ee2a440438aba81ef02040418b7681eb11f422440598f5a1e9c349843d0862016407a81e9173903d602c87a70f5a1a7421e843b086e10c421480f5027a03dc08a886d15ce2d3c0d68a33010232dc0b78cea835b1e9c3d587ad194a10ec2148431086e03d409e80f710da2d3c34e843d00b2045457387a9194e06b41e687250e4e32646288441190247fc01f8cb700fe315c61343cd8f4e1eac3d68ca5087610a4218843701ea04f407b886d169e0e1c2ea87a9194e1e7462341ad8f4e1eac3d68ca5087610a4218843701ea04f407b886d169e) (ReplayFast.packedGroup 6 0x1cc4424ca5893a328e23584b3088d2e7e5cf87b0824f04c4093832b1006052a643c47f00460192636c601074e1284623c32f122b21a444f49078c02155247ec02d0f8d23d6272845691df1c346a288ce8827089420948e587e649d2435c22510d51fbe11287ee903b0f1c40e48df8f42311a46ec7a325d1236e313928091b31b8463643458c5a0d12406c2251019235e3d08c868afb1e842be48cb844a48f222dc22708b5185631486148cf71e8c33d48c7844a36f2440c38b23c51d9e3d187668ec71e8c3b141d9844a07620ebc22503ad075611281d483b708940ed47658f461d9207dc22901f51c2e3d2870a8e131e94384470f8f4a1c3a0bec22702f905e6113817882f7089c0bd47898f421e2242ec88110b9215644088549127235c463487391ae224a415c8d710551f0643987c090d321cc434480790e6201a3ffc8730ffd1f6e43987da902f232c40b47fd91961ff23ecc8cb0fb1234e47788d2915723bc45548a391de228a42cc8ef10b12146477885091a323f446848c391fa230a45ec8fd1179223e47e888e91432454450481591ca20523fdc8e50ff51f7e47a87de8fa7241c3e946ad91be1ab2469c8dd0d59234646d86ac8d07236434148cf91a61a0a466c8d10d0521f6467868290f72334341441f90fa107a3d7c87b083d00063d780008f831f0400047b18f6200020fec22303f907fe11181fe8403088c10041fb844607ea07ec22901f9080e1118202909f14c442748238cc2208a3f9c7a90fe520fe118883e901308c440440cf845e033a0c4c3c9031117de11485f688bf189c22f4b3f8f4a2cfa650c22b256904561188114821f08c408741138462044a088c2310221078e11681e283c308b40f041e7845a079a10fc22b043d086e115821a993f1e948c7418b845e062a0c2c22f0309061e117818684db08d4136426f846a09ba138c23504e109ae11a826a84a708cc12942518466094212bc23304ad08661158218843b08ac10e479b8f4e1e6a3c7c7a90f1d20b6118882c8f9308bc3e44c9d8c764aa264dc3df24f920f647e883c99330cbc43282a490ff107c341928710fd21d643a841e992f107c440887e992b0cbc649c2a710cb49544324c91840a039a647c511005211a2646c06d020202aa642c117040a4b0a641c49f0aa632062598c7f8ade112a5cdc07317352486250851fa492155228cc2dd05b644c217dc51f0d12146217ac2f5084a0bea42bc92110ad31ce2358454916f0d5c1974885822e46b2419c7ad0f5637dc7148e471c8217fc41985910aaa22c44838885234120ce3d687ab0f4e1d5c3ae871b06ae1ae4725827304be20e441988cb120e22dc43085530e620caa476c5350d06234c47788ed167d31c626184ac913b1e04923889c98db30fc2718d3898d315843544c6397aa31b405a8ad08f731ee40004b77805605aa5a8cb51019a1ea43d38b7696eb03345ba4c5d81e602fa62dc01f001d315e30185528fcf232c3f34c538c0615523dac7b50001231645588ef1189242e472890a987f310461f8e3898a3314416982dd1c29314697a8de0989f115c621d1a51089310627584ef1c6530fe2728e40985f487c13048e391ea238a614c5ff184f47342504c258c0a12825ffc02517fd304e1308c118f7a20e2606c2af0549302e00082a723461ed2600c59717f92ffe08b820502d52ff622b8bdf8002221448387b0973f241c9514b9d8f521e9c6208c3f0eee1dd490e4b9b804a081407748e1920e23825c0d21704c12dfe2c88456819b1dec3bc80cc96ef2d446488777191d2dd602c87a719261ddc6484b518f521e9c6378c730eea31c25a7c90708d622142294ae798261b8c6084ac18eea1dec6344abb98361ddc6124a33a4560a92489c0170119016637486e700b123ee3028db890f30eb46dc487795822b6405c8a9e90db15bc95c484f8f4a345241fc31b022120ee8cd82a0905b15241918112904714dc94e44138402208c49087e9103203ec20981d8902314fc31b86a08e1b1e9438648098a8e04423f9c73b0c7e1e3a0f4c22d03d11fc696a88088f9305641c680ce8f3b176433385390d411da636087048df31abc35880668c2b14ac25d455f8446148c05c85598d064b74101445f844a0f040c981d688b717240a08178887b08a4040863103b5079611283cb00fe076a0c4c7a10c561cbc3c440e186760d0c81f40dd80e212aa067c5dd030d033606780b10f521e9c02c87ad0f561e7421e869d0d321a4c21d843708620374036807303ce2e7c11280e1022a2ba41878535167e23c446b87f101fa17dc0408c8d019a062c5a8803f0246320c2208c9a81c3124435b40cd819e03740368ceb019a35dc3d487a70d2601cc218843d03ce2e7c3d58ca90d3a1a6421d8437022a062c65f8ae916a200f401f808100fe30346418c8d18521104931845a81bb033c06687a90f4e297421e8699086e10c406e800f003a009c012818916a20d3c6cd80e118a60cf46c4816f19a103fe41d825e81c31e9c3d4843d086e033c0128699003a06245a880270f8a1eac654868b08520dc463180e10286327c8f085be81c317541c382270f3a117c0bc40dd81c203343d487a70f5632a421b84311aee037464d8729069e314a070c0050f521e9c21e86990d2610dc21891b10922062c5a880dd1936048c5cf882d03d1037606686990d26)))) (q (q (ReplayFast.packedGroup 6 0x1f6e16e825c8d3b008c233469993be1b8c4ec4693846a1aa21e6c15b04350ed6566887c819b470c42540598f8a0162065c91f247d016606583cd00b238e406683b50d263084354871f10651a4e06687ab0f5a1ae435b83b5092201640658d1119be00446fb82730f4e1a8c34583570eb1147e2ff851e8d17304412f43b580b2032c1e68e39019a37dc1da8d410f561eb435c869d0d1614548e38c40876b30fc62840cd81960f3402c8e411c2a1eac3d686b90d6e1a7434585150d2610ec2188429172637640668c3f1a82009c34c8d11187a0b1c15780e900e623ec43c8619076a306a34cc05901960f340668c3f1a822e4c34e868b0a2a135445b844a819b032c02c8b931bb2376c1e687ab0f5a1ae435b869d0d1614543d4843b0862033416384d50dae112c35188b702261f6c34c88528fb71eac3d388d8819b1eb43d486df08824b843558e4a80b31eb43d586b708d60f3434e80cb0d1614543d4843b08621f6c5a8805917260b1c36f8ae70966033441ac4e30f6503367018dcd055e341202cc7ad0f561adc1e68b5109221f6c35c827308d61a74065868b0a2a0164066883516ea0b542298ccb19fa223400887c096eb10ec21b84310852497467b8cc50022114c44188870fa2468c44c8049093a128404185ed16ea0a9241ac0cd01961eb43d586b708d61ae413987db16a20f3424880590d3a1a2c28a843b086e10c42149211173a4972066c0cb0f5a1eac35b846b0d7209cc3ed8b51079a124402c869d0d161454635405980b2138c7018deb19a63414008825d107220d43ec91bf2346012415182a70106033424f4c5198a24842635ce0325c62e725a8c7ab0f5a1ae435b8b51092231063d687a9087610dc965829c96a31f6c3d587ad0d721a74065868b079a14543d4843b1bb62e4c26a86d708961a8c45b811316a2380c6998c4105b62e725a8c69d0d1614543d587a709c6214c34c88d984ce1d6234cc2350d3219da429c68b086210a499e83b516a11a6634c86930d1610c400480a92562045c08d85bf10a522de26a82350d321a4c3458429004e01b48d4827101de056c8ea821b18d64aec2c747db8f561eb435c82730d6e11ac34e80cb0d160f3428a843b086238cc70491b51ba6342416388b700b20b6c16a8d391be2471c01391c519ae03c400a804908a61f6c44648b788620f348da843b1a120b1c1548dd31c1238cc3d587ad0d7209cc35b846b0d3a032c345851523f637c46ed8cd7002a22dc46c84531887310c15148b7804e471413880f10092388c3eb83a923a222da8fdc7ab0f5a1ae421d843704b2484414e91c711b134261e691b51ba638243d6869d01961a2c28a87a90dbe2b9c15784d51a112b9e3d687a715cd46d670487ab0f5a1ae413987a917260a6c6f88cd705aa097441c8835234646d436f84d51a12308e00887bc98431eb43d4843b086208cc35291fa982b0a1c9a14ae798422b9c60a4c2180b21eb43d38c210dca308a9a3c6c3268b01c426484aca6870084136534187523262065c7ad0f4e032a99fc6c309594cf631a8618a677038c999533980ea003a99bc5db0d6d4cd60178270a667102410e533180c20e5c0c54bdf97be114a997c46b0d754cb6008930ea65703bc0739329862a0452993c2c91abd4c96271849ca647094c12a82a906624b62990c1610bba062a98fc7bf05494c760e4808f26371f7c3da5319816e03f298bc2d323b94c5611986a8a3630aa48d853138f7220540cc5311843603ba6dac3d9062210fa6d9cdb51b6610fa987c7bf05454c361c9930b8bc6061a984c33104a94c1e270849ca60b4a0c3b24c73a34a31ca981c53b08c94c06144826ca5ff1c0419180e8868f0a641a38254a5fb150c41f52fba3924be64258867197d4bde259844aa4ab495444f52f5916e09c2979c5911b2d4bc62358448a5df0e9c64a52ed805e00a47e452eb89221122974d1d10f714b7627d9246994b139465252d9854a4b3e432832c994b329422952c988fa111a963c12102f94b062358446a57b003435452b5a49e111a959c58908954aa63d887d3008d4a8e148836504dd4a7600987b8a52711ac221528b89424a1e9248552a50b004c7635281851a09b293ec1bd045a077c3504d1d8c02347293ad249094149b63f3884aa4d722d42a85263805e47e292ac7c30545492e1c3887ea48f11e4232523d88fa110a91cce29204148d616d82a2a45700543de451f8a3e127a914c82b083d48861698260a43f467415151ff9156233a8fcc47d08cd47be22484470bae18f435048e9959a23a28f5c46b23c715bc22451e1802e1ef28edc2d3054547268f991bf236f180464151b184e6094a8d6c4e5236e12728d0c447089611ac2b7918f88aa391e90185509c5305bc0098de1829636f691187b89b731ef4433832a9b371f046c4c89f0939361600987c09aff0d1c14282549aef0cac094855085cb191c1f181e885070b94141826c9ae7134c2254d6780261ef2046c0f30119357e1ab82709a9b12842c884d908d13526300846508ce13642c88d1d894249244834d198c02492c4834d1585da09b2677c577067a4b42675c2c9054533863008907074e22cc8f491a306ae0a9c164827099b70a2c1364cd181e600443da87df011932fe1d38cbb865a0a9465bc3310552095a2afc3f50abd32a646a8926994f00b411987c6910b) (q (ReplayFast.packedGroup 6 0x36caa01c76b0d6d391e3b586b897eb391c22b4bcf845608bc58f8bcf02862fd2953c3870baa4a9a0f9c2c9046208ac26c81f2a803048c6a541f381d607ca9fcc1211a9507d601480e483e702dc68f41cf845a08ac1178aeb0b9217545b1874916d107363a786a882f307cc29a830f10fe107c0e681cf05664b942fb81ed02f107ce18781f503e607c420f82b325ca4fe262ac22b17ae08b41fc83f10cea1d2c62a53ff8e421d929fec8cd1186166a5edc22b045a06540c9877916d52e26115822d17b606445c44b91845608b45c853fb845608b41178af103222c329fcc5f7039205e25cbcb97031e2fe29fbc22b045a08bc58c818f15f54ab63d183870baa4ab29fac22b045a1dec3bb8b9899fb08ac1168775172333f45ee4ac1845608b45608b909a9311f46a453f3898a4d1425793851a0a111a720c63b1c812d761128229044629d402e8b5c8333204c0cc53f187264fbe2f1818aa7db0b6c37553eb8b9a1c943b253e98c76079a9f3c15f0cd6086a9f2c06902254f8e0529362a7c30c6c08a53df8b16163421f53dd86de4d6a9edd213017d4b8627582dd25c14f66233853908d14f5e1f08311058d1ece3d982a6a4d3314c3019268a7ab12bc29b84b0a4370b0c07684d50db6486c36e469d88fe1a729e9c4eb184d4f4631b84490a7e4da29e7c6a30ad94f3626284aa987b138c61e8d96a79711ec22453c98b0211229e3c6c5096148ce2a992330efd4f167018661095d4f0e01480e6a78311f435d52c1a582114a9dfc28904dd4ef6115822f005a16f40b153bb846208ac21c842701d6039c01382f2a773165c1ae8ceea76f165c1ae91e8a76b11ac13986bca76708c411580290a0a039a9d8cd3b0c22347a9d7c339065916ce115822f023216ca9d6c76b0e7d4eae1ae8de8a753001c38f86a8a74f19741fc8200a74b1dac35e53a38fa61ec29d0c38d04dd4dbe29e936ea73f0e441c4826e81db0b0c12b40eb81d6000c076539d83764e6e31d81e8890f121c0118464a733018c0348547107d4e5e03480630bb2151c21f5395861e14d438653938a5e18a44665391870e1d929c7c671043d4e3600f816aa717177c2eb8466a7130b0415d83b885730ae415f83b8a70f0f743f9538580ea1414256538388d21d543814d15804e345260ac6c50a1612b221bc5970aa10a0e010828708523054141825505d610dc02c53818a8e044a9bfc6610a394df60b78132a6f70a1c010930104aa10a49bcc26f08060e2402c5377910e114a21bc021086e0e4c12a443780c6202421b5371a6e24dd69ba84eb09de45da9bad18109ca45ea9b9c40d0ce208729b8cfe11fb6138c7ee536f862a0354088536d862e1b629b5c5e50bc211229b4c65f087e17642eb8448a6cf112c25784470bbe198431a8539087d4d962328469267f197c99f528b8bfe4a2a9b1c64503d14d8632081e8a6bf095c1c88252852f0a5c12a535d805e11929adc02705da09c21ecc25307b209529acc28904a54d5e0178468a6ab17fc2aa53538cda1e6a9a8c39702c14d3e0b7804aa69b17fc490534b8cc2199c2b6534985264d0a99fc5d910214cb627584a0a61310140af92e38cd6087a970c4a10fc2030a965c66f0ce21c12952c4d901e203a2947c31907a60ee23ffc7ff117149f6118822f004249f26aacda10392355293ec28700c549b62cb9206a4ab0ec40dd4b4b846208ac1178b4b14da02d458b521b87ba1b3c3f9844aa4231b6436d83dd0c861e3a906c00304e147ee3358218a3df053422b8807900e22328eac01f0f8d4716333843ea36b05b41ab8166a34f0d743454e4b80da040464680a91c830f7c9584e398dfa035437f4e33823216d4711c71f0ad138560aa81869c130e04393876486130c243864e0389864cfa6fbc5e90736062a6f8c5e9030d37ae36486a882d300b42de846882cb059400281689bb713542234dd98e2237346e9c40b0df9373638887009b6b18dc31e856a9a8302b4054831b022534e638886da9a670a441b3826e80b301646da4d1180b247ba684c05924f9204602c88108f3b01643ce4d0580b24a3a350c059254910fe02c86a08773016421f43b787520eb48054353876e10841dc435186a610ac1a84bfb8bda13642584b9997322fea67ec19117150a868d882a098774ba41974c39987630e267bc357192930ee61d87751865337e434832c99af131470d4b9197222f940c78c66975f2d545d781931751334e05a80b31065332e0808064903f07642fb92db103d33161648c9499230e1c2ea876711ff1c346a288fe98d718146254c51838e1fd409d4c4192121dfa61fc3ad054d30f6302920c87870f0c43f4c2182de2d1a5eac07319212e6663d818f17312f261d48c94973b18141d6921c972718042a94b75a50623325a8c02f04dd2b9e015826c91f7007495d48b78042003a3e2c0770c2212ba3d9d26d01851eb65ea8bc902862c323d5c46b0f5313943d947a78b22115221dc02f08cd10de010828700d110c690d849c88530a1c129405980b20b243d687ab0f5210ec21884290f8a1adc24887a70db21b5c15484d5058e2e4c17988b709b210dc7018cd3265a341221bc43b086e10c4214921124ba33dc9968cc48f4f1eac3d386a30f5a1ae402c843b08521b0417982630eb123666b391a6916f1eb43d380f890f309cc98448538d821aa2419d2550939) (ReplayFast.packedGroup 6 0x63c553822d06aa265c3e5867507da17f446b87a30d9e1b445f28baf01020c1c3d783ad10a20ad22fec7a30beb0c3c29a86be874308ac11681f306aa0efc4bf87cb0cea2e145b283eb0d8e1fcc1178afb070e17543d1872104420e849fa8c5f045a08c45468b8503e60c1c1878b730da2235a1dfc35503e61a34115822d084e0efc0c9819512d21dec3918674877f08ac11685fd16b619441188a8103e64fec3638b89070e17543d183550e4208842fa83bf170614bc93043bf83e617d4115822d0bfa2d6c328823115024fec3638b890baa1e8c1aa8721044223a447c8901159a235429a8b870d9e1b4c5c883bf0f1123a60f993fb0d8e2e241c385d527fe0d522fec1f327f61b1c5c485d50f4608c411582210322189c54d88e9172218142fe8ae117a21b3c4768bd895c314bc040887d1577228425c48e983e64fec3638b89070e17541aa872111bd235e115822d172a063c5fb47cb8d1a109c391cac90f351b1e3b58355886a10bc34a878f0d8e1aac4748ac10e461cb43f987cb11ae0d5462548d783e60eac6e247f383e61fcc63c47cb8d8e10bc34a878f11d22b0439687a10d5607cc118822b044208b41178ae10cea2b945c28b4715a6315462583cf0f96235c60447cb861600f41c187af0f960a0246bc23115a608b45c28ac10d6a1ac41278c6518ee2aec299807f11ad2b96115822d03e610bc34a878f15c24fd433a4ae18d1a109c3cd87470d824c52560c1f3045608b45cc48e9885e1a543c781f317b61b1c355842f0d2a1e3c0f98b910e462e240f9868d045608b4213860519fa19d43cd87470d821c4436b931509863742363c42f0d2a1e3c0f9868d046208ac116842711d21b0c3608e451c321e6c30283ad0cea2e145698c7b079e18cc3c489191a8a2cfc63b86c90d8e2aec057807f1a2523a621786950f1e07cc71583ab15821b8438886d711d218142618e4491d308c41168b8515a631ec63b83cf0c661e24187853511d21c32560c1f31c560eac21786950f1e1a34118822b045a109c117879b0cea33f45c28b4715a631ec50a86a9079e18cc3c4871f1232246c6a287eb167e31dc57081e5087a306c3698ac095c31a6c21a842f0d2a048c090834f0b1e3122568c7f500011fce115822d172d1eb628e84a88def01c425741f3845608b40df81f31b49104e1b8875e83e7104c3d686f70d821fcc5c5822b045a06fc11887911b4e0ea45eb878115a602cc48681f31a3e46fc637850b094236c23f9c22b045a06fc5728c328f5b1eb4115822d037e1bdc3f9841315931b043e647f3983a2de23d6c22b045a06fc20986c1046208bc3d687f31b4e0ea454d8ae1262a1d3c3a8816515a22b240a28d7895c3369c6dd8435046210bc6cf834d06762b123d6c4130dee08ac11681bf086a08c42178439084e2ea43d68b7915c2347c075850b10a636c438f940495c332c459787471b4e0ea45704b7995ca272a597cdbb0d824c543558d9e95c31b841158221045a08bc5da8b2f16f2194405a862718621bbc57047ad845608b40df8c1d10a610d4115842f0872109c117871f0e9e1d446d98da702ca17fc1d48d791b621eb4a0480b31a3d3076118822b001608d40038da101ca0b4c68f4ba98d822e2e38886fe96df20ac493923e88271bdc115822d037e1a342178695084e1e6c3f984130f1e2dbc5d48c390ef62e2a5d4cdb70d1a10d4118822b085e1a7c21c842705b60b5468f8da101d650240138db10a2a03942ff80091b662e3638f9242971730e43bc8c4496df08ac11681bf1b7636dc6588221045e369c1d48c39168e31ec63e83f706021b9416d82d50f0e31dc68f8da1004e09b495386b118f12b8e28593c68def08ac11681bf1b4e0ea437b8413045608b40df8da71b760b24649832d067a352a37bc22b045a06fc3468435046210bc21c8427045e1e6c37b86fb15c6347c17882351b4e0ea4354871f0e9e1d446d9935702ca318c6d685971af12b8e34684270f361bec5718ae9846208ac005800701cd2b8e115822d037e0b2434684270f360bb46d08da707522b8c37b86a895c708ac117874f0ea2059495f8d7888271c6c2094ac7861e1c32209c4130fe608ac11681bf15d2285457186a90d8e1b245638c1a95d308ac11681bf15cb0ea46d34ae3845608b40df8a1518fa31dc35486c30d8236c46db86e50dc64872570cc35186e1754477c30f0a6a23ba209c22b045a06fc2098da695ab17549254acf8b1215aa209c22b045a06fc3f983a9159e104c15291a31a96005c3da4413875208ac11681bf19e2104c1618ad51b3d2b5e3618071099212ba56ac3a9054a21248e893af1a95104e6788231045608b460e8b6f175202bc32e83f90c4e12cc2648db12382334c2948412959f08ac11681bf07521fcc5638acf09aa33c2567c22b045a06fc563871b00fe25cc5c6877517161b2c3544ac7855208c411680af19e2020c03f8b828fe708ac11681bf0fe6369c118822b045a06fc11783a914ce2a049fc8ac48fe710bc115822d037e08c45638ad5045e1fcc6d383a914ce2a04a008ace958f08ac11681bf046210bc1178a8d14de2b4c572877715c62b1c3f9940115c12b1e117823114de08b4546822b037e4fe45634ad595aa1de43ba8ad695ab2b543bd8ae8a81301d4118822b059203ac072850b004e36dc16a8da0a80f0a6c12954058bfe))) (q (ReplayFast.packedGroup 6 0x4e461d38db110ca474a9c7d123023642da9bdc3a9054d4d9e112822702654d960e89351a5ce05ea998c11b203d4b1694181d09b131f042728d88a55b227c99252a78cde086a5bfc4d916fd4a8e79a811b1ecd49f632281e2a4c3317c901843690bf1fd442f4df18f7a0e9c6f8524b80c6202403452439e16045c786520986723c7a8f4c84311e5471619d83392079392690980bc9c8b067c715c81710cd3866433832c97f30cf45fc4c65801231942584e1589de0b6c0f687b29c130e241a54df190960a926ecc84b23b53736164852e9b8b0e243ad4dbb8202018a6d9c2871a2936c61d382a49b3f09bc1368cc586ae33126bacff7022e40125c5c88d11722e2a684cd092165350e0b681389a27437c08b90989a13045c8364cfd8b2e4b12669c27300c532c683a8117217532be19e8138993b17740c24c7d8202001463e4c938c022c2a63ecccb0da31b440334c7b8d0a1a4428a4c7998aa018a632c00500120404632866501cd31de18a83b898cb00140048c6498eb0b549874c6f85da471a633c597241210da632c101238e039c631c4090435317e2cb845498ab060c0c385e700cd3126342868f0b7d311605380ab0c8a4ac226bc4d7087d30e6330933c986f16449ab4c35896212b432f86370c2d30ce1168231014d30c61e8834c983b32740564c1b88161d62604c3fb07712fee1ea92b097f30e9c1964bf789624f548e24bf380560d949a8826e97e300841374bef88121c125f6c66504312fae7d48fad09c63e9a5f4c02110352f9e7ca8f93074e3e325f2c38d030d2f6e05483df01552f3e5e78f8b06723f8a5ecc40b0f350b163a98902857b0b1415e83b897af1e443ac4bcf86760d0c7c24bcd8c02127a5e5d20102952f161498068975f140c258936509592e661d69196972f0b547ea4b95805a120c2d38466972318d431e84ae9717115c5fd8554971318048e74b878b7a2e16016846697070d5c3af4b798ede1d5a5bac32f0f020d5c3c8875e96e7165c5b5c3ab0c0647a25b2c61702f12d6e1d5860323e92d6699f84b0968f17742304b3f862e0bc2597c6870c2d2c762cb926a962f071c15480ac961722d42a948e58f3e2392476c7a511d917d611485f495cb01bc6844ae180e24fca141d27d05052b569b384ac8fdf0f3c3f748dd844e2372569c5370c7103ee18780fa86ab0c0c1aa4ac789864f12046c011011920363d0880c83a317540e84ac1891a4f22540c5d5272123be03893cc91d31b046e648df871a385246bc6c11bb11f3e01187ce918f18cc463488188062202297c02b0a5d22f620293e690a30f7c9f145b3805a16ca405c07527651fce206938e8f9749f49bd47af873637c23c3c5e726611e1601592a28e77003c03281170da30e5c0c346c78a7a044235fc7110d7119d61a482508c7314e422346258b12112230ec6ab0502186e23b8873108117f627782dd170117e6212843306e103ee29a80fb096e2b1a2bec61d0d0a186a297c36f04e10fb62e88766877f18e43c743b586220bc21d0c2c304a50d56373870c856b0c4c201826305e107ce331879a839f073c34d842f0d2a1c6c38f874f0ea21d1c3c7858f056a0d541d0863303e50e8634a869b0b1e08ac1d08be90c962f9a1d0c22b045e1c947248d750bf2048c58c4355845608bc0b28b1d17e62f345fc8bed0286153c6c942b58d2a1a6c2c7822b045e05945e78bef1b2636642bb8d4683e71e8c346842702f210bc21a871b076608ac1a786950e3e1a6c2c7818d0ea21d3c3cd81cf0462088411781f3076a0ad45538b190a5217545ba835483e70f3c3d182310456088411786ef0df607cc1d08a61162e2c245838b0b061e14d42e3838107de21fa1dac22b045e2c4c5e181210e4e35d21d0c3cf0f4608c411582210baa0d5447c8901247623540eb853502422a6215ac42f086a1c6c1a786950e3e1a6c2c7874f056a073a1aac3870baa4fac7048bc4856b08ac1178355162e2c2458a8381025e0ad21aac2310456088495683870a522a645518aa502420ad62a7857c83e708ac117816517d62c6c5f88bcb0e4a050c6cc41cf845608b40e78b6483a30e1c3b341cf845608b41188a750d1a109c0e785350a522d9c5b086ef0f35073e115822d12d207445b586250f42073c1188a75044207cc37082b50dde2d9c477864b16c608ac1168969039b1b040e642b583e61b84115822d12d207445b586250f42073c1188a7504422d8432682b511de2d9a15ac22d04562d84360822f15d625a41188a7504421bc45ab80eb060202dc65786a903a21f2c3a8874716d6350c3c3878516b22da41f78ad483e71a34213879a83a310bc34a87cb0f1d072e0be857f1176202a0bcc1f3046208ac110822d045e0d5439086c7077e1fcc3d183a1056a28545eb8b4715a61f2c2ea86750cba05e41e583c703a2072c1e78c1b189631ec39d86d518ea319c9c988bd0afd05e61df822b056a2f5c11681f306aa28543e5867507f21b1c3f9822f168e0e1c2ea823115a61e8c390822102f2306c1838c5e82f30efc15a822103e608ac5eb823115a60e841178b470d8e1fcc3d18387045a0d5450a87cb0cea0fe42ea817918ee197439086d10da62b0463386330f1214bc1da42b587421b1c1df87f306aa1c840f993f70baa0e1c15a88df15810ad60f983bf04421b1c3f983a107824fdc1c382310456) (q (ReplayFast.packedGroup 6 0x17fc22e91328f074f5495b84b08827346422094f9046a377c89786a7001a001c00582330f06104c1ce8779148e337c1d58777217e29540e286711c121db421f853f0a6e4f645118a35089e44c2704c73f0eb60f6c70444139a3208d4353800d088215b489a94f91bbe002c3528413142628542a785ff0c061dd45089133217e28749ea84b1038a103495b93530dde177ca0144138f061a9c006844100160d4c20981bd07aa0ec420083fb0ebd104e1a98d19046a1a9c22094f91bbe1a941ff83b108560f441e987430e7e178436c8541087e08243388412a9fb0d4c1d883ff0379337e11a912f001a002c66f4d198c7a53da220c4b3046a1a9c00684410c8a18f46da86431a3213048994d198d4e53e439e8743072a08d489a8591046634641e8834a9a3308d4006800b0386346485f4441846a44bc11990f708822b3e19c9024888308d48978441159e44d42c8823321ee00340058449204a15bc00d8551115e22e43fa886902760cb40e38cdf873a070c1d590be959f53e4353800d159d1106220823500161a946ef879d096244cc29f85d9087e19a42c894f9225e1a9c006856b226a53f43a183310bfe155452a8a5311721ddc66f54fd846a002c3528ddf0f3a12c4899853f0bb210fc3358591096600343c185ff0aaa346445990bf121207141ce877ea9f74ba419654f9846a08cc87b86ab22714cfe225933f0ad553de268844aa9eb198c2b654f387160a72a78c391072a1af2a77c9e513d2113c4f6530382ce4e342f1866f087d120624093030d6d53b60dd8665038553ae2628446a9d30b4c16d9152a9cf08d445b54e585a60b748af4c5d8fc63172a09c0772161157e32d855e91cb195447248ed845223b22fac7a50be94f4611a87cca69f004c9a74bc580422f12937d3d108951fbe3d087ee999700a4a094be9846a2fa21aac52706a92b1e3618ac684fb0074665427b84fa09ec9374b478bce2d1aa71c483102153861c9834ca9bf183c258549384ae524c12952bf85a64afaa6ec2330f99536e3fd8134a9b3140c23454d785120e82a6ac4d90951534e36193f897e30a4c5f854d18592533e26c88e8a99b0a6c12a4b5980ea14140148b58a997197c30b4e2d846a38b29fcc07527f1523ea479494a9931c4435b4c1d80123072a63c6ab22c153160b68164a92b46948cc8453292a0972a61c53f087d530686c8117212552fe16a82a0907708941138134854320ec198832d10c2218c8cc91a30542097241dc25504ae09cc154883b04b952f685a811720dd52ee8678117211152e62eb875a85d30dac1748270a96f1b0c8b154b58446089c0a354b38bfe138c93654b186ba50f2a57c5ed15ad4ece45a93b2a95b1b143e654aba8621ee2a54c3310f064eb638d93aca94f358c9bc901aa94b15bca1854a38e361dac39e54a18ade527e38d9431a3a2242c19694310efd527641c87daa93718042504c1d95ae13241618c1d01d9526618f8112a92f48042a8549584e64cbaa49c33104e6475a5e6c4b3179952461d38c3aa91f1c1c37553838e224e0aa46d069022e42baa45c2a90db5479660891e4a913499c8fb5487859223a2a42c16f0295520e35986dea903431408b907ea8ff1b0c3e6547d90060caaa3dc3a918751ffe3ff8550a50f217c1954bcd8c024a1c5e65479a3e6315a61dc35d187551de16d82a69a9b1f0490a889f1a9951be1ae946ea8eb164490a5473875230eaa38c6e90f0151be1d49400a8db17fca35c3a9243951a6460859ca8cf473461254658c02309aa10c3a92841518e16a94618752302a5b2c89909410ece2138695085e0ecc5b2541f800a045ca0f545f8bfe4f4aa2ec33d16b5516e9088256a8b319a43cd545786de0472a2ad055023640425acc46516b211a2a29c603075651460f6940b0f714ffe9ff8756a89f0b6c61f544d8c7a512e3208d4097af0d5c5eb544985b6302aa23d079022e42faa22d08b022e4342a21c3b302f1510615c8256a87f42c408b906aa70b1c6c9c24753a47e080c3a98928a70b1dac3a04b59901614145ac938483bf077c6a05433916650cc45c543d84be21e4195543b85aa0a8c8d8825ca8731dac3ab54378c0a127aa1ac7af0d7950ae12a83d9069d4de6980828904aa4de41294059a73e01629c1c51105da4e0c9ad541fa83e14bca1581690cde4cca5d7c6c5175d50ce8d18cbf90d232faa18c78306621d0a8cfc3a706ba467aa17c3df03c1304e1ae8c12a32f1efc8cb542d867a4482a15c169283e038c29749038b7a323a438c871120550a620586fb26a5509e1d3860119c2164423484d918da4c9c90e5425a26a046483c5423a11e04648b854218f7e472aa0fc36f0b7a2e1c137878702c9507619e941b86ba36e2a0cc33d065531661ea81e089af1d9c62c8474899f133c26b54178ff604e2a0ac50f09fa10faa09c5b70a1e11a2722ce45065d1cee39d806699d70aa46754dd98f7a3762a08c1010151503e16d930ea81b1e6c3ac540b902a067aa04c3a7232d501620182f0a7f3202c9fc4d9f800a367aa00c2d523b94ffe3ad840726a54fee2d28466a7f34e14282935d16b24d5a9fbc5770aa54fd62728c26a7e7425408b90daa37313948dc53eba2fe046c86d53e7896632329f1d071022e42da9e6cff9023240b29e4cffb022e40229e2d091023245ca9d9c597120d4e4e816811b200d) (ReplayFast.packedGroup 6 0x26c02d8a930142042c049807b00ba013c340841d044610841f18c45176e2e845d88bbd1b3b08e493c4c45871a0bc411a8bfb888a178c54cd287030d2a4e0f081e3085a1a44088409b8452088c04d81e103c60f541f1863b15362aa4479c779154d026e114822311e62a7c04d864501322a54691838d011231145fd8421085a2a6c14f8a97056a0bc40108e2329cd23ce114822311e64b4c54d48f38132348c044822304522a5414f8a97056a2a4c1c68d9d07b62a6412888f29b3b12cc11095072a9a4ac204ccd23071a08a411183df1b3a24b40f0809925621a3c0c3801f250d348e1138229044629846918d9d87be027c20a869103cd348e1148223044e29840448221160a4b4c586829f160e0ad4201831505e22c0c6ce83b907b6348a6cec223044e2c1404483891a4710a458488f3847236741d38dc290ab08e469182d31b7d105604f883e856f02241138223056e0a7c58343098142544215bc089061208a4111822714c20c549b7807b056d0c261148223044e298429e8421085a0f7c1ea83e302222c1458680a1053e2c1c17b86f30dbd0ade340841d082a089c1108223056a100c17b82f10de62c0c1dc86e100424e7c58d8b09061208e44798855056d553632386deaa971a140f1554582025512aa4c405034e1994a1e821aaa8f018c1c58dbcaa8b101410b801f28794c169828916aa87191c0f4429787120a5aaa0c26d06e154362a4950caa7f0e34224805d00c2015c62a928782a2003a711c15118a9316e08d8e228acf1f241c681e30d1e18ec0c381510acd057662d83dd02b9316e38d8740900b0f6c1a540898452088c0448e0b100a360400f92870ade54fc62d87c902aa1124225846b00ba2d744968aa50c8a003c2a7809b154e06bc0f14c5b8112382c4028d81250e15bca9f8227044a0884224844b0916123caa0840502be316c57c854f15f619944084c5b844e08841148645087e08240f180a11256316aaa0c227044a08a41118aeb14c21914050885100be54dc1298b0516062c2411c8dc0aa7f089c11282290446045c0ad815115d6298422586450142078aa20cad11075316e11382290446298462d91d5235601c46d1821d1c0a19943008a6ea87b056c0075287900a36041ab836f06d20db46fd8ddd250e35626dec3df07720c646de5287844e089411092871b8250f441d8137002e0cc4a208cf8a87b1fdc3fe919910ce50f2943c01b06724a1c41d4199833222caa9dc6410b1d54e60d292d387aa49626dec31b00c520160448e0b06ae3564a5a880124461fd444488051b7a20ea402d4b52446222440087f5044e089400d8dc1100a0cc409b8dbd8ade1124235847f18be37f2401cdbd2969027621b91eb18bd02261ab8dfb100602740448d811ab20ce46e08805a5a609546ee8273100a52d2044c09d100637ec1128229003e356419c8dc10466095c154953b2a72206c67c931b011154ee04e8dfb1ab20ce46e08119003e08cc0078803052e095c12a8227044a08a4111953b2a7a29d402d8aeaaa7b0f7c04c81e0aa7708842029388813b37ec1ab809c900737ec1ab8331013b356404e8d81044e088c401409d844e08941148119003e4a1c09b81330ade006c00b8dc119f208cc2258449001e027404d809704a6018452f55398036005c6e08cf904664752932c22704464994584553787b607a2a9ac5872a1137e61c68df8aa67089c1128afb15fe1dd45805531802e1ec2604c389181154be1d392cf1b6154b616a825caa570e9c42588671b6254a6123832ca8bb15dca2e552786de00ac13748038656200c0a34df98bba37e2a92c6350cc610faa91cfab0c0a3faaa90d51f217217fc85b551f8c0a180c891551da19218148a7551baa36431c302914caa37180c2ff90c498a32e4462855198c6e128c30c5517a19207b48415257a4ae0532597c635165e163a953c0e5254e03a2a8ac3bd2a1d544e32092b0aa2319140f3550f86fa21d2a86c3230221542e38e8005267e15a2a84c71d0ad509963b5871b004e09a413287591c8e1bc4205831705ed541e2018317077154160b780130271540e38894ff8db61b5c1f0863f0f1d53e638e85890ad131462eb8bf6959f53e4209848929fe111a209cc510ade2b3c20985ed29f208d46ef912f0d4e5404a8186630b1244d42a988b910d22e0c195550398a253e411a8ddf27bd540631a85d70cbe10fa628c413046a377c62895010cbe540a220c4410e794cfe99f8448aa0308d4a808c510826377ca81c4491022112aa80c4130cc61a9ca1c94f8a98714e466fc53b0d6d3146a7c86a70466314439e874107ba0d2c1c4875b0d4e53e4628874104661cf41ee834b0bb253c2628c76d29f1104e11a94c329f2002c3528413095e44cc62885ff0b1244d2628d4c30ade53e411a912f046643dc81283390036162489a855323ea22bc6288cdea987104c2254e098a8214fc35b418182fe060468cc6bd09371adc190929488830f741a54413a9f21a9c22094390826346411a86a7001a11042b691350966377c003800b0d4a1e44704878322661df42ff890d148e46fc24d84d908d244c4271844f226e288c3ca94c2a9ff1504a01477d8bfe1df2704c4410d4e53e43b6875b046a44bc1ab8acf06561e447044acf846a44bc1198acf21ed3826209886312121df411a86a7001a11042b691350016))))) (q (q (q (ReplayFast.packedGroup 6 0x19140f083b9034606a40d783150626018a2b3c38f05ca024c028804f011210cc215838b2496159c322c1a503c1159e031844581a203141138429835206be0d7800e871f0b940498051009e101404482270452008400f801d043e085c34481a506e210cca02811106cb2994531829f14cd0b960498051009e101411083df052e0b946448dbc85cb0f7c1dc83110042336a14bc433052e0b1a049c04f01260b940d18405071a055415b88b706e10b960278051080a05540d5d54b04350146027840500a20e340aa81ab056f08d41b841ab809e01440498155080a06ac8d5821e8357013c028809982aa1a1c5f2409382aa10140d088df0d0e086a028c051009e101411382290126040403680631256003c0ad81a1043619bc44091c68127014402784050112089c1108099013e024c0859539056e0ee40ee821702b606a4aa294e7129e50140d542b78112013c04c95390126027c0288227056e06840d4800f232206ba15bc10b080a0224113821702b60d94a0281a92a8a06be4a781ab853e25420d4c957001d0266028804f080a022411382210452551c0318a63056a299414f953914cd0146010801f0bf2013c00f8405003a085c10f868717ca07740d2866f0cca4c243f980210112089c114940525220e241c5805114de299c3bd8a7280a3008c113809f0142014c12880dd035201445998b35166e2ce404c8b308353089c5968b2916562c9c59280998932113c7174051844e0a7c5a08b2316762d145a1823905c9013e0448227044208a41118099009e29840d781dd013e04040858b0503520084a028b07053e2c3460480510446089c5848b051606094442a41a9844e013c111822914c206bc0508b11013e2c140858101013207744a58089044206ac0d48b19161a0a7c15b8b0716260374201805505e212641c484291ad2388458483391b9d06be1118227009e06bc58283df088906be1148223044e013c530894b0132022422283d507c60f6c5868b1f16120a7c5838567160606bc5878053071d159e15a8885110106be1398239035d11160f493630c82112a0d7c223044e2c0c1148a61006611ac0d7806916360074a8642e5889e37220d7c41d0832213c8f4828080ab100c63b404f80aa0b940d7804f00aa02642228567071a088c2f18641030e07a40a8842d07be3114039863b822254342a186de8acf06bc02e844889570c6c1634445835e017402a844507b6159ca9b4445855206bc02e805b009e01543e480990112088c128863b07aa12ac5e08bc7177e0a7c5d8936f1786118c222463b835e017402a81e90acf4d8c5d044ab8552094411183d509562e9c5ee82390752370a255c3d5055209441118357071e2e8c11c8d4f19e6370c00b9472888b113c68082af1b910e3e154825104460ea43bc8dc3047226140d58ba4835f01541c680990452088c1c78445152e12ac1ea83e31536088c1148aa9125a23cc0d5c1af0356003a255c403044207a49b195070772191c18886de888b0e3c02a8099011208a411184ab0ace2a7403084448acf07a43209363252512ae1ef83d5152a0a7c54d4445844608a4496838d0352315454d8151053e12ac54a81af07be2a9c0f486470ef22aa21c7c38d003e015c04dc1870bc6112202ac09b003e015c02a9434813702641c6809b071e02241148223088a24b43e381a918aa2a6c440829f152d111604c838d01360e3c0ee822100ba042c05086a10772100c111808900de0e342228aa30bc6061c0a891d517f60a7c4c444458ade11121c7c22904462a544c3805d014247545de409b81320e341148223014a027c49691d5030e179c2f18444813308a41118099003a026c1c785670c7604040728a9505920c441ef8bb68c77026400e809b071e159c1c6822303c2078c1ef868f130e2a622b3c38f044e08a41118a61160a027ca17438f81320aa41c783db256207843228c8c871f026c04c801d044e08a4111838f020224b453084ab071a0544985953e871f0e3c0f144ab8452088c2b3438f8c8a1904347838f071a026c04c801d0452088c0c381510956159e496800e89570174222438f8136026404482270452088c5308b09020a3164586829f160e100c9b7838f03c619043228b151622088c11383e3163e062448c88a303c6088c1138b130d0219f431d8b19093212d21c7c223044e2c4c1148a6104420c249f481e707722c442558b190c82191c1c784990e8a4994721409b813202241138229044601b4549809b14c2031c583829f18b22c3204dc09900da026c2b34ba18c821112551cbd3053e2eea2b3c09900da08a4111856724fa2a7a2b3c22304520264549808900da07841ea8a9b053e2a5c06d8aa100ea1f240f18aa50c8218ec5518567154e153c24c8e3c95270264036822904462a4ca178a94952754f404c806d044e088c582809b80ba49f422340999a46026c02e805b009e02641c6808904462a4c03d8093021602843508ba117a21084958868f030e05445fd829f188b261c0074bfb931e003a5e8c38d0d421a0420e822104460ee41f183db17f60a7c5e88ba317ba36745df4bfb871a088c5fd4ba181362a4c050810b0126348c02e804f01320e341118bb707b62e845fdc98717f52ef698584449743026c5498d23009e024c0858ba1176f0e34110822325620ee43478403030e26249434ba19a46) (q (ReplayFast.packedGroup 6 0x11de21c842f09aa0b1a23ac68d045608b434a84638c2606f2222c4ef08ad10a62cb9214883310746688cc91986330420c8ccc883b33ec67f8ced19e210661d3945088230a6c035438f8f7a212c1c781ad1b410e3e0d68dd927610d9621a822b085e10e42138d171aae351c6a582d3075a07b45da435582f20c6e217842707610b963df81ac853f1a34118822b0d3e009c07280e705da145214bc5ed073a05e2143c68d0d2a184a140c42f084e046c2b1944284ff007499c41e1872e033a0dbc5e3030906d631e858e836306840c341af900e11520d5c07501dd068e2f08568834317742f1856882b30c7c08a410b875a03661d490b281af175c31f843e819301bc0388618818b108c210834a813310140b38218812b0f743c7408984360874012816680a7007c0b0405180a2438c301918a80a317fc30290e4809f01441c68089080a05541b88051011205542028053003a0e34027805b01a25502027c051011205541c68053003a31540278051011205541c68229044a101415b8053003a0254007930b15120d5c131828701d219bc10d92bb03661f245468a8b0a9e36446b68dd50036200a04ac25900a202240aa840500a60074058838d009e1a0420e84110cf2089411480d701b201cc0628a7b2a822a1c45e821b151601843388a831522113c37484f305c22174456408980a60074028804f044a08a4111803314ea2d744b4805b00ba0404044936f018e2d84007809504b208941118b530d0219fc20e84190d7a09fc3a6884116c621cc2278474812b0544201838d06e1024e22784f28113088c112804f00660144029801d16ba08a453a89690d0219fc20c808916c20324007847702a221cc48080988113042c454804f044a088c5ab8051045229d402d8b5300a62d7405880890d0219fc20e84190cf200cc04a8895108609fc16a809309e5042e1118225009e00cc0288053003a2d74340867f111e042c04a8b60821708941118969045229d4064800f02a24a0c11282230cfe106404cc7670f5e2da204ac47501270e342278b6302b2033a029c051009e0224340841d044a08a4111803300a6024c53a8b5d00b654345a98b67012a2d84363936f06362d5c5aa8099107a23ac3874099883a106413f828105a60abc67140958452088c1128a750d0219fc04a8b6d080e02641aa8c9f16ae1b8418a82f6813323c44398475089e1d545b140958d0219fc20e86e30e1a0254478405380a2014c04c840502aa19bc10f4099844a013c1118051045229d402d810b00ba2d74044803301320964a028b5705a60b5469e815b8e221aea082c071001d0266112822316a61a0433f841d0832186c13f409590e611da029c095044a088c027805100a61f245b140958b22056c028804f044a088c0498b5d16c2113c697808900a208a40278223044a29d402d809512d20d5c05d87e52446205404c91d51b5638741d381968133089c11181471b15025616482d32686379a049c05100a710140aa8099043d01460278089044e0894114822315d6297c202805126122be4049821f0fe6085c34486650cde2bec57b8095020a2bb40518af501ba12646c680531c5e056e011846880a7089c11289490452297c227859715e638f4029881a820b089c027822504462bac02884050126085c044930915f21fcc10f86890cde0254037822914be042c57b866515f62c040828aef05e2539c0d8877b15e104161138225129208a452f822315d60a7c57881b1001e539c011805315e6113c69782d31bcd0256112822715ee2c041148a5f2a1a044441f8afd063e0c5457686e30e06343415782531bad024e0278051044a089c1118aeb26122be420289490452297c00f815b001e024c576831b012a044436388090d12150c57b846315e6087457a844f00ee06dc717849915f5024e00f8227044a013c4a4822315d6056c0448051001e08a452f80930a8e0414088842d062a2bbc14f8af1036a4962082c225044e08a40278a5f0126017c00f894904462bac0ad808900a2003c202835723aa025c038821d15ea19943378afb15ee126469a8daf020a4bbc710410585920b4c5738dec8127007c1138225009e25241118aeb02b60224028930915f2003c1148a5f15e601a418f82b515de0a7c5788ca10d121994337811115f62bdc231809700e2113c57a84991c5d01461128227009e25241148a5f04462bac00e80c5287a0894113804f0452297c1118aeb01a22bbc044805115da0a7c57880c5003a252400781b106a5014611282270452013c52f810100a210ac14b4051844a089c027822315d610141148a5f020a08841dc83d315e20f8457f80c5003a25240078051043606cc3bc8afa80a30894113822315d619943389532809f013c20280510126056c0d081aa8127024c0278089044e08a4172838f03c208d40d783d507c6068c2148a6706ca29c406b95490ef229ba214c1a3035e0f5422241a3835e0f5421682e5071e024c028804f080a022411382290ace0ad41b281110d1210a40d1821c8acf024c028924a83c3014402784050ace18ec32281e1040a0dc2322c63b071e0b94049804f0112089c11483d5088a24ac1b280d7001d11161c782e50126013c22280888c770b9404980510112089c11481af085a0f541f194050c760d920d7c04f0ace0e3c172809300a2101404482270442) (ReplayFast.packedGroup 6 0x2bd4118822f164e01fc534429783da065c14b8aae953f08c4115822d15e22d7c03f8a9e95e308c4115822d010e020c53a4aef8c0a473a575c075182929865888a6101022baa075c23104561f04605889f0592128426c80ea952b08c4115822d17562d540408a9495b702e46054ad9846208b456c8c1f00fe2e3a55ec22d045e2bb40408b26956f38d454b8dac956b08c4115822f017202dc5304aaf83da4c4a555cda505aa36da554cc5d0f6920f600d9214883b210c20e8ce48fe30abc9c84645811e33fc6788cfb1a1e339468183a71c29023e42187f11b32023c25992b31b26112c2b7842f084e19142a985ed116d1916421808f096620f43228ced155622d241ec83d10861fc46cc808f09664acc23a483d9086023c25987f11b324acc41e4aa78aa6114c2b79292907b20f41d9408f90862a9c6c786c310862aa46768aaf011e0abc6c1408f90862ad46bc8843155233b455580010fba023c0e48d46956b210c3f88d99154e363c3e6800d10792a5e08d8a96955f210c3f88d9929ba35f2555c843002e351a554c843154e363c118822d24b52a9e2178427116e125c27988430d1a08ac11686950bda184c24f811b113e0c6c0dd80c919da210c1408d469547036c1294a9d9902127a54dd31b011520f6115822d00ee20f40de485580fe2df23f8c7f10e42215254bc22b045a2a5a549c22b045a2a6a401c11b0c22200a3f8c8431a8e1fc44218d871086351c54e8a9319d92a7642180170f7a219c19683a91b052a4e549822d0462496c06d8256953701cc0dd4a99867a53ea54bc61100ee06f23f8c33d1b0d07ee3f881fa95271aac6be4035806a0972548c4e323852a362cb8b8a95174e8c0224a89a7460122482c279120a097a53dc56f161529ce608825c94e3130c70d4803845608b44014a6580322992533c01114cb0abc98f4987855e47024c2cdad1ac6072468148f598062aac01f8b208c3708c4115861a91e72a2c55b808715b521de118822b045a07d443b88f3181e01fc5bd48f3816602dc5f048df8bda127c25084d903e91c3638691ca907b184441e46c780e61b1a456cd311bd21a34118822b0d3e10e42138e3705f2147416e861a9087210c08c822b045e22b41aa855702c6000c003855b0d521a3436386c32679225644a8cbc916f0ec40bc48ad9c66210a454c4c3088d22560088ce68f6f1edc05f4873873a53ea42ed1d3002a4ba242ac435085e0d3a427c27904b9210e41e8117076521062f69214907b0ecc115822d085e109c23a83b100ee06ea1d9c68d0765206e23e8b86901308c4117849100c916ce0098017196915863ac84778dda1ada140c0170f8107d6118822b03ea0a0423b8087152a02e45574477846208ac1168a7b017229d2140c22b045a020c05a808116a907d608f80810501047e118822d156a021c54340db8b66036c001870281b710e4213868d0d3e036c28a811f05ee07d208fc11f046208ac013856101cd036e2d9811f08ea16c49ab802f08ee1a3434f851b2602036c38148078e3e11d2401c07303791f2666a816f1ad51c3e01793be8cfb0a2413541f588ee4c0408fc11f03ea1a3434f84270cfa0ed428b88e88cfb1c0c2b0c07309e514662598a32823f1c0c0fa82a900061584004822b045e047c0b1870f0b2237bc6ef8df51bd223d433e8c42823f08c4115868d0d3e145421c842705e603ac00185610fca1f2408f851905a60b6c6fa4519800608c4115822f05462cd45618bb9108a4694229845708d600fc0a080651981047e21c842705e608b41178e370a32358c5be8b35023e503a3f2c7e51c6218ec71b47e589ca13bc71f47c98872109c179868d0d3e1454115822d045e381c7088dff1b06356c272867d16fa2cd45dc811f0e8b05045fe470f845608bc0b0816306ae16443878e110bfa37fa387d1db0e1b466c9104561846208ac346869f0a2a10e421382f301d6349c69f85611a551c0e27986c708e91b7e021804114c90a06115822d16fa02cc5b041f589e60a043468435046208ac34f842703ea02c41da85b31c2237d4713851b05a605a41b88d9506ba186e6168abd016a2eca2d9c47708c711d4360871f262907d623181f488eb1a342178695084e0ec4309817888c70aa42d986c700e6118a0fac2a903ea002403993bd08c734ac6938d2d1a360d749a041f5850207d4346822b045a1a5423a8d2b1a6e186c00284628c3711d469d8d2d1a4e186c8fc859108b24b341ae8b871a35186e2348591259a0d740b48d1a88eb08c41158511278507d6118822b0872109c1798d3f00e607d2140c281055213cc23a85b30d8e01cc30d447589e60a041548475001201cc9de861b9a56349c6968d1b05aa0d7490f4475855211d421c84270dc20bcc118822b000a186a363c22b045a10bc213811b24a91a066958d271a5a347c8cf8d1a8c3703946958d270ac3345c16a82a3108a46644258231045e359ca968cd319710a06346869f0dc202c428d8169086a10bc34a842706e21e6c1d882810ebe186c0bc42818d1a08ac116842f0d2a109c1d881790c2618641408561245a06ea33ec435085e10e4213867c88ef08c4116842f08720b1c23b867f815201bc279467d85b60b7492e46798922376a322c231045a0024054463b89c613ac698461b8b62184a2b3c0cd0545158e14e86ba89e71a3434a861906a9))) (q (ReplayFast.packedGroup 6 0x884116869f045e07e454b80db0a2e341c67384e517c22eb40648aa116c21ed418383cb0c461f8c0ec80c316261fac16b8171083d07e604180f79a1611d468180af811e165c208884106a9020e23a828702f2210c34d868d046208ac11680f700ee2a5c1aa85bf0bda02bc04182a91c0613640fc8435085e2f8c5b18081154910be0478597028610ba21ac231045608b41178a6083f3111c2358231045e07dc21a81f914d910d60478597028a10be70693411c4907e6116822f15f202045a441f78822023c0a0811f8f8222342284083815e10440478a9509e602d43a2808281ef023c3468231044208b434f8439084e036c28b8a95023e21dc0fc81f70fca02d417886e1094a04fc279880715fa10bc5598a791562148c318874d0eaa2ae407b87a30baa32a432c442f89e62a5404784a5027e08c4110822d085e2a1456583cb04c61d343aa8aad15ba2b7c1c183050f4649ca217c43504620884116842f010e29fc131874d0eaa29dc54780f706960e0c18287a30cb229f449483c5192d13ce0478a95094a0504118822d11e51296118822f14d22bb454f4475889a1066057831b8bda0d5214fc179011e08c41178a9701b6345c0b78af0810729a40418abc823f08b456c811f010602045b8428782f21b1c23a817900e61a6c118822b045a1a5421c842710062bac9dd8355094e0c6c0dd800501ca112c17993d10b1d02be20880af050e1f0470f80af050e22e46b184a51c62227c2c884f30832156c71a8577053d156e62d8178883302bc1438d6308221ee43fd84190b2205e465785531c7638d408d94f889e702bc1438d6308221ee43fd84190ade32bc2a98e3b0b1238d2252c0af050e05e40c68ab70aa615bc0578287011e05e40c68ab708321044115822f1ac615dc71d84f31b72506c0a28de916324f44252844a89e702bc1438179031a2adc2bb8e3b0e3615bc19883390e86372c12b86d508951066057828702f20634208808f0286387c20c8ab70f8236e445c85530252358a20cc0af050e023c70f8143082238c43e087bd1ac622e444f886728320a7e71d925308964acc2b785531c69032620891cd01910a1e1438591000647e2143c5910d1a1a7c14f828723f213cc918429f8b220a7a143c179045608b48fc8007000a03d40de88530ab60a1a14fd1f902f208b42c8822b000a06f423e84610946111a0fac02923f103262508d06815f05e40578a970462023c11781f5190e032420c829f0cfe05bc404467f88223784047441988224854712429f86ae05e40578a9703ea202c411822f0462321c064822d24b61044047921506ba342c6f980f316a209cc14f816f15150a7e0578179152e20220fac0af02f22a5c20892151c6903ae3e0889f15b61282064c411242a3362057c4110d1a08c4116869f01d6032471885171a621f0444f849f0966036c6ff80af1a0607d4164867f1c3d03262178427116e0a7c6b58d171ab6036c0648ce708320b246ae867f8822518220cc411239a237a064c68d0d2a032214fc0db045e08c4643817908ea046c047868d0d2a0a7c69b87c9083219fc68380c9819230ca33fc22f0462321c66a808f0f9203cc2d88a6c883305e434d868d046208ac116869f045e2b9457d8a6f165a01fc683429f885e109c45b808f08221f0444f80db08ea0a7c0b7847501b6104411887c1113e08b424f84a10966136405785b1046208b41178af914da2cac5a5807f19c90a7e1178231190e08b421c84271972127c25084b309b213ac0578cdd196a237c178823526ae1b0463440eb82f211d408d808f046208ac1178073053e03ac64380290f92106407340eb82f22a4c1ce84111c6203ac6ff429f82f201cc208808f0cfe0a7c6f48de106ba387a33fc475005219fa411c411242a34ea404c411242a35ba340c5ff242919162f6845c8c37139424e44f38052146a20ec2c91815106626c8411184d0ece5c48c8119250e3e2718c2486cb10449be808e85f3130c36186d6852f17fc24f4179908610d4118822d084e2c041b884f324b60ecc2a6871f052e2bf436286a92752186c0bc89850b6253620bcc439084e0be4178817885f3142c5744179908610442178427075e05e43e0888d086a0dc430d85ed00161b14116823124b608ac21c80e5083a0be425684b310124a5c1b2838f083234aa30dc08f045608b41178971129204fc4b443658462355403f892f126e096c49942f9889a136441192c0852f0ecc38f84f3108610d42138b0106e210bc21c82f9052e01d41d782f3277605e42538aaa852f0a5c45642f98e3e1a3421385b10f361d7a14bc69f0d1a113428e822d0462496c21c842705f2210c208842f075e1a04322861b052e07241b28d5a955708c4115807501ca001c35448ad908610d42138371011e387c9d588ac8d03210c340461b8872109c1798843086a0dc40478d1f1b42369c555835d0c351a063408d3e960308d41d9871f0d521b0c2794aff8aba112a44acd6b09d635c233fc5b123f110461168231082216ce92d84d50cfd104620885b3002e00646a845b3882233d400d8ce6882310442d98894882308c4117849108212bf611986a90d8a118a57ac16f253a1fec0994af194d22a7c0408aed810e298a54fc231045a08bc5348aed0106297a14bc08f0f72205414b467f846208b433f4a95953e2a52534c22d045e) (q (ReplayFast.packedGroup 6 0x18f431a827504ee211c005800d03861a945c8878b062227d44c18a1b14a60ce41a1819321b625a42ff858721b90c4631a863d0f16187c3f78225079e0c444f1877913dd0c463d0827704ea08d41a187891222246448e88a71a8a325c16883a5142a28344e5880d076a0c4437080b10e16285c46d8a0f0c9a21ae291849909e11fbe31a87ee908f0f9421088f300f6211c43587ef0f421e2c30f8225079e4a6c566923b0f120764437c343075a278a435c00b001a070c3c5861f13ea260c50d8a53078e0ce411281931b52497c0ec4847801600340e1878b108e27d44c18a1b14a60f1c0c9886b075236a2423c8cb0fdf25cc1d7c77912fd0d86355831d0f160d841d7899d12d604bc4d243af8f1609d413b83af0fde27d40978a448fdf08943c5861f0f420f3c3c48919123a351464b83e505a2211c11a86a50fde0bcc406936c908f271c09789d2901b08d418882f28fdf1b84388870b13e204bc52043af84f21e2c353874312de4bac40443618f161a9c3a1831d208e0d843c586a70e8609e49758e9086c308cc4d6896b101a1fbc0c683a700f60abc4cf899907a60ebc21282c6863b1e2c18e899d135a25ac1b089a5025e1cbc53443618f160c744ce86910d0a08d4355886f063a1aac11a880d108e409a18ec6ab11be1a443428235063a53dc31e863506c221be19c842f22850d863c5861f13ea25bc4f783cf0f12246c3f581d900f60abc4d988f307a60cfe3bc89e2863b237c3c5818d063a0ce41d3835313c50c763c5861f0d4e08d400586a51bca450c6f187430e7e161c5c8863d0c6a44fc89e86dd0dae180418e897f14a627bc1e381c9067e04843c48f4d12c2244448e80a90f5e37dc1cd886f027a040415e83e5192e0d8417f8a0314db50144eb4a698d4e08d43a19030908f1aac11a800b0d4a15bc5c8863d0dba0aa4818902b0b0e40b46d88601108d237e355878b0d221a143538235206210bc3a1480d935a20344b548b7a1a217fc869478b8f1622dca5188de94c71a9436e4a61875a0ea479a4805846620124dcc41f0fd6075a381c70321a5261650d8a190e4a28424b4c19321ae0ea48704937a1de17fc879478b84661e2c1a8406180c24a5203fc07f010226e2479c6a504661b5c18e82c691c700cc0bd48df84660d4246dc2350de60bca45bc6910d0a08cc217835090fb172443e4385870a1d9a456c30f01f922562168433069d21de1c9818290ab4d5c9ec8661050d210e33086350b0210e414382ab255d210600b81c9155d02be0b1816b0bc602ba411c025040a058a06dc02501b520460de83d507610a3e43088b11aed0a2e145828f0461191e32383e32561202e4048ebd1d8e0cf4740480990123bac1a18e8690130cec19c8e90900f122422348038cce111c29b83068fcb0d5c94447c98ad230e42b647ab8f161d0a3cec71d0f0716240414745888e1334183470387524372363c2d30f651a7e4fe800e8d3713949a64083810615a234ac44b089212cc3d5468da42e0972041c083267d0166041805880ab020c02a40d78106035a33fc0832a0d18ee0418c508b67020c3c1455b81062fda279c0832a15133e0419524894b020ca80447581064c0a231c08329c5114604184ce887f020c9bc44398106505221ac083175d0af604182bc885f020c9ef442781062b8215cc0830571106604193888823020c9cb43b9810649ba1b2c083251d0d5604193688637020c56a43078106344216bc08310210ac6041879c8557020c682429f81064ada143c083087d08c604183b8845f11e425e8446845b130c0018007000a380c94684468457130c91e42218a0a380a0a8cbf1178a05441c6930a83f301d457141f781464f820e7c253088e1b4c35d417991c6468c27782db27da0a8c383948a82e701d45634171a70e520a07bc4e517bd036e1028bff0193058c057c38d0315023e1a889e2810708b411885b302f20324039807701b602bc208808f046208bc07b80831c0e34dc0b88e31190e33543e480f314c61ec415787d31ba201141398aa282e305e4064807700e603dc0418d371c0e1a7c00580af08221a341168439084e11343da85170fc6201c42982f71c7e1f9416d940f10aa02fa041c17102f203240398d2b08221f0444f808300ee002c259849d09d6384436088070d5105c62088179019201cc3e0889f0f7a212c041807701b602bc2598231045608b4117849f093a17b40df839d054a0a9c15882af055605c4692825715460cc413981731972321c31d84631a7d05ce20887b10fa61ee43fd80af011e05bc1b2807f008905c6326808f046208ac110822d045e137c27282d7017202dc55a8a7502e205bc0b9862710fe32cc6438caa81ef020c0bc80c900ee01cc00584b3082208ac1168d5b1ad6345c3e087bd113e212c24f849d0bda136444a81bf0d820e7415386a9059202e40e7870481931c0c2618082815f106406480af1a1503260bc8a971a0e020c25984110f82227c18d849e81070a1c23a808319ca032414f8e1b19710326698808f1a76165c1aa85ed1045020e23a8287010607e407b8d0319f632b40bc8411011e1a34118822b045a1a7c1178a970a2e341c67384e501921ef43e085ed1096227c0df849d073a302c15280b314d62a1c0fb8173079614ac46d41f988ea020c6818cfb195a0a1c0bc818d0822023c34682310456) (ReplayFast.packedGroup 6 0x4e0253cc40d14f12ad60aa821e95670c841c58230812714940494ab18cba02e43748752955f0e5c14e4aad87e2196c1014aab862a0442552c02d08fa105c8fc8b950cce13d421782870982110a551c339067a42f2550ca611e652a7e2c2844a952f1b5c9eb86da952b4e9c96b939495271aac8be40d981b242c225bd395096e22b220dc7ed25b618bc467841b02f50e661cc82308e4710043914a8f891a1122545c76f050d2a163b982868b9b04fc1bc817a870317341c0464b8a9e192c9fe439b873617a49264a7f87fe087a53ec15514f319c410d4a778c7a29be29f828683ef150c0fb4a6980da32341ef80a88127194c04948ad8a6a22b2531c5dd050d290638f85ad0ad928c67e494e9226928be1e883fd046128868e891f112160cb42a9872f0efd287e017826d16a2095412980598806016207cc71101f12806701845d055622a24fdc581050d27c68fe84a511dd270e00184ad055612ba4e0c6c5098a0c6a4d9c4e305aa4872279c58909e51ede27782dd0f6d1da63c082a70f220b243b449ad8bfe0ea494585531166468c4849471054d2666353875e9307179429c8286922f246c14348f391e6245c495497d8d4a1e5437e497b93a228dc3728a3c92f3003400381610cd6059a394c72912a925d62db846887930ef41e48a1a92d7001c031854700d125a638986ba928f254401e893292771aac7e649378d4a1c4c380491d8d4a1c4c37e491b8a761aea48cc03f1341245e02089589223280c4f78325142923e64d189a1089e269a479c03d008624ea1e3ce9f1d32076c74941d5878e075246fc5cf0ba62882465c3a9159d211e4cd823913611fbe3f78a01027e26523f7c141028626323f5c97512fa113c4bc47ab825204844bd4729929a096c4a843cb87820f2c1e38c1687031ca41c087648f170034005835307fa20423c4cb3f0df91c2e1d594fa8b971a9c00685ca8cf70ce48eb464180c2001c23385a7087118fe1a894ee8c3f280422789fa8c2b0c4c17845fb8bb653222e5c5df0bb215a22d5c061000e119c232866709f60a1a2c3c4d5089512e6353800d0ad2197c2b5445f8d4e003400385ab08d219842b64441855e0064987443d825e04a44a443cf94b6291439489f4863b1a9c119835107261102188c00d000e002c50a819117f509d62f383970935087618c92948133026410e418987ae0ec2030c6a529ee18f431f806104ea1b72030d4f70c6a0184119831103120c740ed8605220a0ebe1d58a14863b0034a7b86352a6a1a940058b9106390e8e50e86e91395062600694f70c6a0c44a9a800b0c82070c0c48061046642cc85e833d200909d6a7b86410c6a09d2188c6a5001653dc5c886410c6a0184006823303860c4450a833f220a0d861d590b0867f08cc085431d831201841199113224e0cf480e4311801a002c11981c32a4109de377935283cb0d0c78a41db8c0a075e1d68a1480c3075c03081890d221a140ed842f2389076e0eb806103121a443429033068610bc8b041d780c206240eb91c503b345841a1903283af1e2c35387aa831353dc3c586a50c7a18fc3208635062227bc19f89f480c349fc030417da0260ce487041599096205c0ce4061863a075c3c586a70d4a53dc31e86350dae1b7413a80610d621cfa030c78b00c20ebca7b863513de002c00689e303861aac4b4415384660f4c1634061875e0c740eb878b0d1e1a14353800d00161a9411980610dae1b6431e863708a2131c18c82c70e860f4c0a981c306c1054e34786850d4e003400586a504661b5c36c863d1b6a18dc22884c706320b1c1e981c3076e0e8c50d8a11142a1cbc49b4061875e0c740eb878b0d4e002c190815902a60e5c0309295144e016c358894714b61cfc2e8817d06720d0c0978a450c7a28c405480811ed505f61c08947078e187c0be876511f248ec21e81e514621b4c4e1417d928e002c19d8729148a18f451880a901023c520a9c3af063a05640eb832112ce0dfc0908153252a00cc3588a5b0baa05f497289010d561d920a9c3af02b20c744b3812106fe1e2c0eb86a7046a0e2c1cc8a0714b61cfc2ea86ab208e40c41ae815325ce1d920acc7a103ae0c841d783c7063a1e2c30f86a70d621acc39f83cf144a09dc0c489171232246c31788a30fd60564517863d14861b4c09789c1055e076a0acc7eb078e0894348861f0a5623540ac84b903b218542fd8a430c6a29420acc07b010225140ac803300b625941bf92c683131a940c48a430c7a18d452887790622286213bc31d0d2217142e58a491486129431e8a510ef209dc50c43cf878e187c005867b0e4e0f3c48d85d10baa17343f5895914420e5c31e9295143e016c054893b010210f419c8f6a875f075c3c5861f12de0ebc18e89830d621acc4c089750ba20f3e1c0867b0e4e4c121d7c1d70d1e1a143528233063a260c36b86d90c6e114418c897f058e0f4c3bc897283af0c740eb43a3876e2854302860320a10d8619c8343025e460c8708605147d0c7631f86430895075e0eb83610c6a18f413b431184ea1b7213bca6304eb0f4c006800b29f9075e1b08635063a075c4d6899f0ef226a20ebc6a50c7a1b7413b82750c6a1e2c30f8311048227d44b789e3079e075c1d1800b001a070c1d2845f075e075e3d08225253648ec1d681d688bf260c52982250326117c6d4925e8623)))) (q (q (ReplayFast.packedGroup 6 0xbfc01e931894bf0b5416e8f92912b225412849c3a03e415c19d90428f270fcc3c948c39186166a482cf4924123daa441c79f0caa4aaa39bc3950e6e0d32321c5d90a7e16b4a518643050d17ee2ec85fa90771a2434b85be9063005c72c47ff897a0a1a3fcc6610cca03ba3ecc76b28061af4190829c8faf1624a84417382e601d421784f91c051f563ad8759080251623d4c585050d173e1d586050942226c44f881523a20674196812b0f8111d60548e410155072e2e781ca88c311e4143424f8a72151c07342258892500c2a0842e83ef006c74241af8d2251320cdc4f909590666233880308c902960528dfd009a16c4705414f8f5e1d6a052c0a525d602946ac814f002e19e467c414f9ab215bca2040a5814a331a099c3d503d102961138225014a15bc6ac80131649030608d80bd8c1a2902052c04d1c1602946c08119018233e48fe84490896381423584b30f5234a401280bc8183089c1148011018211ac95440c1888612cc112822900222a6a05ed1a90d4e020a052c2270446112423580a519f247f42258e05096602f40d78148817b013470585910e3e15946ac85ed0026473a052c22704520044954404d844e02946c0804d044603046fe814924e222c491188890139029602680c11bfa37ec05282331b823564113822500360ce43ff81330ade1fdc6398448814b03046fe804d014a045c8d08d591b46066470284c5033633e2052c0bd001e007c0128cc71a52053c2b780a4817b013405e8da3033238140388cf91ab2066e0608dfd009a005c5cf87b908d61fec41d40bd800601340608dfd110a30646948e0509ca02f20a7cd29018237f402680bd09b213bc2728e0f1c0a1b149a28cf9002249aa052c04d018237f40a780bd0022139405240bd8452088c05e924508ad053e11382290f621f4c9788046826f150c22340a599f247f4702404d818237f42c885971b0201341b780a51b821aac5908e16814b01340608dfd0b2e3604048c02b087d01360268dc1044e08946ac801b0faa2b44099404d809a03046fe85971b021644113822504521124223856f014a007c6ac940710a2024412a8137089e2a0c02d8af2826f013c428801f0c7a089c1128229044604dc52f8a75150e053c29b8474826f013c4288227044a016c051854302ca2bdc069883e81230aa42598227044a08a4198824f026e019c3fc80a30fbe33e400b8090814b013422484470c7a12cc0608dfd1bba165c6c08591044e08a46638461014a094c12b833127e205940fb83db1ab254dc958819b29d613340508209089e2ffc28b8a6a83ef089c112822914be2bcc2a1831f089e044c0698af6814b331c22484470c7a03046fe85971b02164411382250452088c0fb80a514be29d4541844f150e2b4c33785e3050d029615484b3193602945ff8cf919a234a2230c0c11bfa165c6c0822504520d5c1b683691bf6524c15482b919f2004498d8090809b3774235804d06ae013c2308cc6809b124402647d5867237ea026ccc708d63774113822908c201343ea804700263562230c2290fae37043ec827308c11f6611382291062097a3ebc01512090136409846b1bba1f5c246804c8faf331c13982791b82118612a83310336356221dc0252351066e113822900264d9c02387d30fed0136663846b044e08a402687d30336370400a87b0833703046fe846b044e331c114804d0fa2220c22984d90fb220e412e82c90b2e36040cd8003004a34a427287db1c0a383c9e386c50e0a1e5416b89c2833711ac1138cc7045201343e98cc703361a8c90d8cf900221ec20cdc591018237f42cb8d811bf61f5c3fd8cc7044e0894111875b1ab237dc009813526ce059c2a78325022e066c6d140c188fa206c6c080c10876164459484488183377407a8ae9198e206c6c0856f165216442338461005213646948d59044e08941148223002604d43fb87d3242649c402280c104b6051a594c56f044e088ca4b81489077478c41d4831906201320ccc225044618040cc8906964f09e433d47ff844e08943ff8134964b2b4409a4b238a0a105a590c71b24812c7e3d8927102912c6e2cf8286963317b48dc4b1583da49ea589c3a724390ba601382e89623197c30c4b0f87524b62142c28506ce09aa586c5430db52c265cd8b7f17fd2c1e14a8252960b180c302916a96071a5c93b4293911646fc65240978526025a4f8c469248e27c2580c6651602185c2be807501c618dc2564b018cca4cca57ec0f31c921ec257dc1eb0b2205aa03ec07d017d2be623493d90cc218d49c58286956f017455b487d844e21f2578c6610a6e0a1a576c667060d2ba634e92eb1042121c2eb863d0cce210e56982868b6311f42d8871f08ce118400280f5108615b2555c5e12971217e2b78bcc82a30cac06388610ade1f4c224846b269d031e195885f2a09025e9a1802109224bac70d815100ce150ca7380c7012e2aaa572c421085a0bc2571c25704a60cc4139950523d64d3a570c71f0ad615a43038adf8b420a1a56ec1ed0b2e49a256dc1c5037a0f549b144c995ae4d1c33084c911522b4c22585df253e0a1a134c313053a108c178409b813601a202cc26900b12b662618aea9187230c4914ad58ee20da43ad4acd89260192242c5a7090a2e12565c6610c1213e41434abd820e039a55cc6610a2e1a443094ab7862a) (q (ReplayFast.packedGroup 6 0x99413543498eb619a43ac42c386921e349d64171822e058a076c4d5058605c40764327874e0c9a661c54700be52620b8c253089605c42234315800a066209bc005001203bc0738315026e4ca201dd1a500761152660c75f0eb2312441d866b197b176c1434039917200e43e04cb98a8e043a18ac0050012093c9954149800a002417680ee80774664938814b0086097a01cc8b124e2165c8d2803b1972317c01c814903d6115c2778d9708d61364008801300660c547c494eb1df10c562238005001203bc07383150a86376c08a403b802a004c45c88691166468c002803b197a406466083572512405a660c271202e0b249bd4cbd80762706002843e807722c42cb80130076409c0088f11002a22cc48491a300122704812902b07524d342ff8cbc8077004c8cc9271234a0014004845508ae00ec01c84d904be09740a4835d059207ac05c80ef1f0932f63bf851f054e0a9426d82fd24f132e600a8013116222e44349199000a4114810843f296240ba65ac409080605820acc3a702b20a9a59fc23507fa2cfa659c34b0e81298e4ae82350466298a655c3a718151c9665583cf0e4a27ca30ac2350c292e2e27f8b8b062118561fe8614995b1e843d18a5a99571cbc1e74bc38cce19a437e4bb7800e019c5db8107178516ae2d285aa9953176435e4ca193d21ba44e34ba5867a2e9264fc65d0405326e11a80d505e925be4b7806105621aea179c23504660c4c14e842305e5298e88682d32201104603384110a7a298a48bc5db122d322633382870b4a1452643c6a718e52c362a48b0c97572e9c19d8baa98b308d41198c591f792eae11a8bab1fe93206353875898ef17642a3828698e7176c3ac4c69931a27f405c89c898a34dc45d389d0843b314410e4c63846a3f1416a8fd098bb1aac8b44c5b8d56454262ccfb318ab0b547d84bab9fb20b547e64ba7974e2eaa188c0e70a260c42496c537125930262d28286927f302435b492d850e169428e40b3925a264c49f80b313a1263e4c789390166272a622c95d13a12e165c28e788daf311436b4c518ee21ada5d9c2351765311611983e10955207ea788d188ac7207c2b14c098ee23022621c6a704661cf41a84563800e019411a82330d6e1dc42b1496f8a76253614385db0d7921ae1ae93648bab1754326886a887b10f44a6896e987308d420482f298671d3435e4c31800e13f42324bef8d4a29e45f7821a81c32e848be80e122212596119835112be25944a9895912ce256c393844f174245f23b1c763070e4d42044c40d0bd21d2c0444c2d93fa27243748a08982f08a460b4c1f8dde1ada60bc227125530561b8875a93730bf44dc4a758bce1ada4d2c00700161a9417392fe92bb0b7416d8ace8c971884325494d887a29d44a9491991e624bc48c894c928325744d2803d12812e9619c912c8f570e2c5d2443d887a1eac4ae4c118ee21af2482c5df0d7907965aa890503ca3cfa607c23329c1302610e86ba97ef08d45fb46ff846a1a9437f86fd09fe102429c82f106261aea601c6a70ead2cb61578b2c97ef038c17a4bbb846a10245dd4be5843a1b6a4a7c00b08a31a5c34484510155207e18c86ba80ff01fc40f4931926200fc4a74be3846a08cc18f805b05392f863b8842d252a1aea56ac6a715a92f7611a831705e52f4e07487f297a308cc54b4bcd872e2eb25e3c7130d721adc1898539126d2f1635286da978708d4352853d17661c02435c86b0c4647fa5e0c033096d2efe27f800700161a9407485490e01042627f800700160b9c08480e8977b1c4c11a82330d721adc249829c957b001c11a800b04660c4c14e8abd05e12eee18982f2977308d47c98f9105aa3e6a496cbb9131202dc4964bb9817202d449946f98a92001c37c4bb7800e15242a2806692ef001c00580e50a7a03ba313c6270c4625da5dac6a50a6e14ec36b4bb3862a0bc25d8c2730cf52d9e003823500160bcc17a831501cd252e5b387ef12952ebe4c4814112a109d613a86bc975b1af42a286b8974f2eb411a8ba71f852eb611a82d305b645025d5cacf29ca3f3a5d3c2d51fc12e963b88ba38d4e1d6a5d0cba106720cec8274ba1a85a406a5cac23313862b44119833913852e3e2f185e708912e2e2a486fc97131ef4a954b87846a13dc27c82f4938b1b544e24b8584f23f2a5bfc5c5089e14945bed46910f525ee29e80668dcf25ec34cc6990dd21b9c52c4b7b846630c2188c4ff050d064e1888193031e265a5b8c7a50f46295a5b6c233014612aa5b0cbe716c12da620680ee8ab3089c32981410ab12d9e0f585910fde05144aa4b638c6e197c1434b619f323e6c7c88f9713663e4a461cdf70bd21ebc9c68665050d1e4e461879296bf18049e94b5d86d60d9c1184b5789864a844544b55920a0cf419d8f0e96a71c7c2b64b4b8c06522462b4b49835a0eb40ac4b459c364bac2489407299a0a6c051806ba61a01aa5a1c5ed27a52d060148464967300740368101254d2cde189840304c60bca57ac01315e909b6017826c96670a6c24881ce965b54b48cd91ec833311f40cc417989de1b0c45484c308d605e49bb4b2b8d863d92594c0e718c603a2592c71f10a52bde004879c95e710249714ad1a2560cf488a4ab1a0ee41b419e8ff695370ce41a1909a8e6f0f7439b4a87938e2a0e1fa8ab094eb048409189ea94d7) (ReplayFast.packedGroup 6 0xd4400680070016278c5fd8a13035205047fe8a9b20d9023e1a98061001a08cc7568ed71dca076c1d6857d0c32197ca7c880b011d10761a9848b19ba10744378dc91ba2372c50a4dd18bfe181486e4dcb8916337420e886f1b920d4c6e58a351baa076c8ae9475148e1a746e88d5a9bab28d46e490dd242a164434e90d91ba3113c2488a229b9f36bc11983511b8236fc4f78dcb8bfe18143814dc98d4e003411980830fae15b46d783511b7e37044f789e90ef612644fb89e70cd234dc31e4dc19b5e0d4c1a1916103b605f26dfc353142a278c3028db786864382437c353001a08cc86d915b075a285466d87d720820d446db9182883b122c66e835300c20034119857d0c32199432f845f29f20d446d9841d21b6456c820886f230536de1a189e29b6708cc1a883531ab603844f1441da98e0d4c20e83ad179f1aac870441d84660d44003800b141e278c2728bcf083a03ba66ec061046a08cc8599105222643e419f8db50c0a15f430c845f22221f044d987bd121e445c425876889170d4c030800d0466122c6d9857d0cbe117ca7c8cdd1b6e441480c9111067e005c5078f3f09ca3ed46dec4d51c9536de00d86ab208d36d61a98233216644140ed91129b670d4c1198cdd1b5e006c85981db220936be1a9900b03b640ca66ec23319ba444a6d6c6a50e0a2f1a245c0610d4e003400386191b5a020c2b687a90916111c2a1806700ca16d40f04dad80c218641a98dad03af436c8ad8cdb03ad36b61198dad2166006c8054dad86a608cc0ed9105003640ca6d5c4e3184d36a6353800d000e06842d1809902c5369e3db8a009b4b1c7c6d1c56b0c762d4a69ac2351a69047e272811e9b431cb439892329b3b288491b4d9981ea3656259856f093e364e92492b89b23498c20b8d8f8b2213649a64085810a06726c6c209050d362e8ec94189b0f16f40b54d838a8a0a1a570c71f15c2182c2b5447580e211d26c0c4010f3535f608d93cf0f8935e62a288a89aef0eac19643bf8d860be422e83bf0db533d636194fe87c313e467a43bf87c20efa5cbcb9705ba0b6c8994b979f8e0b547e94a318dc228c416e8b969ae304642d78025042602ba6b7c54901d135b60388a00997332e445446858d0a1a1c2c74d398b0a2f0c14384af1a7200242b64d6b8d8a12b425784f717850326064816a9ad313547b649fb82320094057463d8c7a27ea5eac02517a9358e06893329abb16045e14d5b9ab645641d590ce9ab70eb41d490d89ab307245a445658b121c742b24d5781a6037c0324d5586ba031a6a8c01f00d11ea62eb87a89a970ac4a7540dd81ba04126a3c4230539351669e82869a7f16249598d3d14de112269ec5851ae530262db8c089a772ca408a9329084a4c42263c5ed29a912a636184c7097e2d8c2ad44598d8608ac261822f094a12a422c88a89a73197c33384a8833701d40cd4d378996122c2234d358e3a214a698c5a7050d34be26588069a5b1b0428c88e90e22235c20c8a969a571fcc6604d29a7b210d42334d278aaa4804a424cd1802e00640088e809787182c66847ff898e1ffa568c3a9257d140e80a80191e21118e1a18ad0886b120c14341cd8a0603e4231843529b2002c0e644638a0603e43888bc30d8a000c00393c7095a214c231874729912f0e28186c51786198ca6c8003278d2d5e16a919d23d92d0623e8b4094d3040453447b780ea130c5ab845d08964a7c0b9858e873303cc3db41b5889206d4223431986320e62459c88711660272692c25304aa0aa41988b0e9a4701d457581f90a1618dc5cd8d0b0426185a68fc721067a270a5c8cb910bbe0a1a31ac02f0c69313e2778c4f28ed2c66a7c87d70b222c6268dc5970299345e2f6884c9a2319ac0ab821a9a1f17745b14d0d8b8a220a685c02501dd341e4cd800e80b7016c0294d058cb60802051c0a325f907fe32d81fe9a0701cc07742638716098a3c2c6a30f0a0a443b8875b06921af42dfc5d90b7d340614887710d721a943518deb26b133fe474851913e3136492745198d8234e2253c2d314e511e617e83c5048a489a053c0a701520aa428c442789d60b6c90e40dd800a002426291fd29d6109c06e8821271611e4282850128960a1a213c005084e129c4f84cfb89de2f7a67cc00923fa53ac9a28b910bbe33d6284828699e70a0479d4cf18b0616842b24ce3851e052a0c1cce3030533b69bd93272511339e2628aea99cb47ec10c866f08d1338e1cb93a099bb006c8204cdb8c0618148bf4cd98aee47d266ac8610655334e26c814890cb50244328bf8966349d49fb4abfa53a1feca8248f591ea1b7e36f8abf007a2cc2668c607050d07ce3b58cc90eb6101c0f94aa18cde026238ac7150d710a561618299052a08c2267c5df099d0f3620283cc94c3298455083ab1ead098e1898263053931460a5922504c121561b78b768c6b18d49c588548837089c20d464b8b86192a5d5cbab18b12f1e17d8c508f2719543c94afd80222bf223dc47b27f5036e08b80da977b1b04a8147258ade1c92535cbc7177914a62948a6a90ab00bc42a4ccd804e4e0a141cdb30505327e1fc8c9e99931c6ca1c4ab5880a2ad253ec40514f9236e18b88da9047045c411422180ea0882663c6612a312d062888b4095e318dc5784a778bbe29da026c04d1c1509ee13c827a82bb1dac0ae426584de))) (q (ReplayFast.packedGroup 6 0x1a5c006858315c1023e1a980610d4e003400586a5011e0f9c18e82c912fe21c45d38099095a1c0438285410cc64dcc1438617094606846d485690b06122a04cc31d10e22e9c4bf83e7011e0d4c03086a7001a001c11a800b0466198466386171ad615a40d085831b5202641a8848b03b227b44a9898b028241ec84382d31f2921c64bf83e700c20c7416487f90c2e023c43883e1001a1a9c2b485e11363142c9ff487192fe003435383e700c20c7416487f90c2e15a404786a516b20d4c003800b095a03a42518a770a86282c5078a13050e113c2c18db28ff3001c00587f88253284409489e28997001c11a800b04664a9c0328d468647001c005842506464a9a18ec08f00161a94265831d095a21c42ed84a890e30f9c265800b011e1a9418e84ad10e238245b1487187ce132c030865f0b42185a18ec353063a0f9c26580610cbe185c2ab800d1396023c5c38ae089970d4c18e89cb07ce023c03086a7001a132c4388661170e185c0d1c1a3050d21c6047800b0d4a31c2265c353063a272c1f3808f00c21a9c006800b0d4a300c331942917b21bc430b84ad0ad229dc35b431d8d4e21c44bf84cb13621d5c005808f0d4a12b44f386af0d9e001c234835302ea356c51f8777063a292a51fca4d089e28a24f3c3e70016023c35284ad0946199435386fd13bb2d9c201875e9363132c005808f0d4a12b44388a9b0466277c4f3877713ba1b5439b89b1048e271a265c97f10e20f9c04780610d4e00343308cc70c2e15a426589df0eee27744f385e10e6a0a1c29d8cf493cf25fc4388c0289970f9c0478661001a1a9c03086170ad2132c5c38287034217844dfc0070d6e1af437982f3193601924bfc06107ce197c3538617001a25fa438c3e700c21a9c00686630c2e21c44bfc557010521c61f380610cc6185c04786a7001a002c3528569094612b4437c4470997002c35285391721128e1f380610c2e00343538569011e128c53b87ff000e0f9c00686a70ad22be46ad82330b060d440ec94ee87cf023c1a9800b0d4a12bc2658871142a2a6c1f386478d4e08cc52a87570eee294c36a8737137e091c4f743e786a621c450a897f075a023c265864707ce291c0eb915d0b2e421c352800b0962018400680070b66288c43781630dde27162f48a7492ff0d4c4388a151536023c352800b095e12c40308235219a43044bf89bf0daa294c3bb8a550b6650a443789d70a160b4c7d2487186a6023c0eb86a5001612bc258823310e227144f382c9285228743ba8a1b0daa26d451f90b3055e294626a8f34947f08d41198603187e445489f8845233208f412e49e7938a023c0eb88710d4a002c2588353046a272c4f38603227e0b5416991850a163f7a511c40d26e6142c9a949e7938a0d4c4e584cb1426023c0eb88710c8e0f9c11a90dd2182165c16982d520be3e9469190de938b023c0eb88710d4a002c25784b100c208d454d877b0ef20eb4860897f138a16cca14886f0a163e9416989dd0daa26c24e2c9c514b925fe1578ad714c121c6866860322b921be265808f0d4a002c25886a70e734dac9ff46478d4a002c25880610d4e001ca6c850108ce18ae4c193fe89971a94030800b011e12c4158866727aa0c1a1f3c08f03ae0d4c86c8d5b22f2180c50a41d78d4e003400586a51b45023e1a9808f07ce075c1b184cb0c5643640ed91588c5700345c6450f93be275c3bd89ca8997023c1b181d707ce0d4c03082351ba228546ad862b0562143c61884fb0995143e0eb8dd1011e018431582b10a1e0c1a315c3e706a6023c1b18a151ab6143c2acc061000e34a2287c08f06c6075c1f383530d4e003411a86670ada374450a8d5b0a1e1434265cba705ea275a1b1c0610cc218620ebc3e700c245dc0eb845f0c320d8a1f3c08f00c21a9c00683e70f92199c15886190ad6115e2eb841da55e0a1a1f3c08f09b20d4c2be81d71ba20f9c0ed84a122ba225c44d91a523e2154c8f5845287cf15f40eb8dd11b6a023c26c86a70942225c35591a521c2114c22b876b08d61644a6493fe83af15f41a981d686c700345c69176863b0d4c50d8a27089e356a0baca0f147a1ddc51d408f80c20034119841d011e444c437857d0c32197c34394f919b9023e20e808f06a6018400384cb0afa37446da8a15146a00540ba8a4708d2356c27284db089e288c244848d050e373c18e8a530c8e25fc1b189970ce233221b1c00d000e07ac0c780c921ba481482f431d9b5e37445238353142a003400387a10eee2954338899701920fac0c289610b9205bc2ac909720be18ac649417780c2112422585d914dd05d66e880611b9e36bc0ba89ef02ee0c744bf92b1085a10ac1ef9295137e08e44d4431d86a608d40908961193a055c9f78193072e430413c89a882ef27bc3538a3f0e821d0c094812f1bee191c4a4417586a62854030823302ea11242258a3f0bb214fc143866914aa1ddc52986470e6e25fc18e812312c105d639093f10e724e1c4b08a5114a605bc0bb81750eee29543aa8a0307ce1d94438836289971074353800d0466020c2c0858906a233746da856d1b5e37046df89ef13d21dec24c89f713ce19a426587a899bb08cc1a8835300c2003400386190cca197c0648185091607644c589ed12a6050482f83ad210d076654d81d9075a36dc1db4a9b84660cfc882448b8466) (q (ReplayFast.packedGroup 6 0xeba25cc061000e0a1c28b85dd0bce119a209c08f0756104a245cb8f050d104e05a81ff07ce10241a98061046a28545c782870a0e0bd44e58603046a28c48b844098cc2104a1f3c06100161a94344861727a907fe05a80610d4e00340d0884301731a9c006934a816b023c05c83ab081207fc1f380b5091612e42be88b7146912e611990b1011e0d4c353800d097212fc4f49387261a05d42d794f4897f0ce48044409817210246ad83e7011e0eac1d4845f9f461394868440983fe0f9c003845f08d219ac2dc8a3e83ff02e404783ab03fe0f9c05c80b500c2001c2458fa321a213942758d5b0f262d1c204448b811e0ea405c4409a5ba0a1a0ffc06107ce186405c808f146a07fc10bc3a9116d07fe03083e70c3228d405c808f0d4e00342b5856d001a001c005877b0ef228f451d8755270e1a7c19289e8817302d400586a503fe12b425880b9097e104a05cc353016a283c0ff800b0d4a12b425882171396102400384690bda023c006860b0cc6199450e870507462fec05c848b027a2a0a209c0610d4e003430b81a1050d102600585dd0951085e352800b03fe12c425680b5046a0bd420486fd042e15046874409801a018435386630c2e06843ff42178d4e10220ffc0610d4e07fc30c8a770cc6085c204c67f0ebd085e0ff80610c32198c53b857d001a002c1a98007042e2fec50786a513961c141d180b918b21aaca7c8ff483ff00340058353000e085c5fd8a0f016a018450a87890bba07fc33482870812272c05c84130e9221c424c8e09141921c611a8b971fd9104e03085dd126e0a1a204d19108161d2455e8bac83ff02d43c485dd06a62854507800d0016001c10b8bfb0cb608d450e840907f20bd48c886e1247e249c4158187027a08d457283f906a601840ff819108251e26006800b06a6001c10b8bfb0d4e15b451f816b0f1219fc2044789801a1a9c2b68007042e28fc0b582350e961e2417a9405056a1c523c4c0b506a6283c509800d0d4e15b450a800708d201442278a0b0bce22dc4bf80610d4a272c16a8a750e021e546c14217816a1a9c0038af90f1221c46728217080a34aa438c0b526e61a9c0ab81550ebd1e26353800d10e2055c2b640b586a60034003823500161a941f380b514de2b743c487051222283c5fd89cb07462be450a951d14ea45b430290d494eb0d4c1698a751f592be603086650c311e260068007046a1a9417a8cb50f11244605a8add07ce1a9448887050f252b76006800726e6058c54dc75502c12446488808e94df02d41f3808f001a001c35281eb02c6058453b87550cfe1c1420487931223279c1d590d11f46257427589d08f27023c1d48a6e8cff08d435282f515ca464433f86fc88130d4c50786a513961c141d180b91f5a3fb40ed8fd6816b0f9c1a98061001a001c11a800b0d4a10242a68871016a06a45078bfb1222285430c8a7708be198c5098a1d028217243c989cb0e0a02e45b04793846a0bd452f86e10f2627e24fecf93211213948454911801a002c1a98871000e2fec5078911139602e44fe8fa30c0a3f4a4fec353141e00340058871000e2fec48889cb017217b454d89f9027e27f456bc1db1f312a6e1a98a0f001a002c438800717f6272c05c86a70ada1a943aa8b8d0e0a0e8c5f58a7583b63fb2488c5ed001a002c1a98871000e2fec030823515ca297c4fc813f122227f600690631f1a13945c690609223064c209d2b112e50656845860520b902d6204887107ce023c00680b50bda03144888a5f13ce2b3c1ae89fd131a065486884131f45297e11a8a5e9223023c1d480c5001a1a9c2f6856d10e2023c3528acf06ba0eac3bd8fa318d21d5438289df12ba4352209cb8d09ca356a062c08f0756023c1d4905c816b102443883e708262f9c53a8a77146a265c05a8943018a02e44eb40c5846a1a9417a80c51ba62eca062d191046a2b94047835304660c5c33f82f1018a244253bc061162129d65f3840907ce023c03086a7001a001c11a86a50ada11a430c8d5b0cc629d417a8ae523221bf433f875e94eb1a9438286e909de3112374c3a9211d104e204887107ce023c03082350d4a1ba430c86890cc6197c4f38413094617e4a02870514da29bc16e83ab1f4529be04783ab21a929b65d789d494bf17e4a0246e9881221c41f3808f0d4e003411a86a50ada28d44b08997027e280c2fc8755171a501452a870513ae02e43748beb074e3f5a438c6a7001a2fb48fd856c88130f9c00386a50afa25fc51f8ce523f64dcc10b840508121c1452f89e7116e25845018a47028621c252fc97f0afa0d4c0068007001628540d48a1313f2272c45b814305a62ee251fc97f0afa023c1a98a3f142a22dc52986050c06428c5688fea94a70d4c2be8a15116e25fc0478a531f562b448324a538bfe418c95f8fa8916f2c1445b4a3f811e0eac4f3897f0afa023c11a870320ba43447d185ff06ba28d44cb8a03017217e453649e78752023a4bfc57d011e0d4c11a951b159e0ea450a487186a61a94382887114be27444e58d5b09de2f9a438c08f06a6122c84783a905a6272a30fc08f046a2b3c864914922a6420c1d48adc89471fbc1ae894b1679122e11a8fe71fe23e6c7eb8fcb07524eda1f3c00b14010c7637380b31cf1076630f89fc8133001c2e5846506a6282c50780991b66113c2d08a128133) (ReplayFast.packedGroup 6 0x2d44cf8157072e2f8c072419386a627e41f782c9012a0184353800d000e08cc0b6822706f2064c0b089790422516450e879f0b520a1c10c83af0c32096c50a899f0c9e16d43ac88b72a420b54165923f1252325c1dd82ad063226d20c9c35313f2023c030800d000e002c0c9813f06ba2fec53c866b032a2b7c1d7c353143a0b2404a8061046a086430c8a152a3a0e8c3728a0f0a76285a10cc00700161a940cd84f90a8603a20caca79012a1a9c352897f16b233020c9c591011e08d411980b520b641a40ca832d10ce1aac8f9908518a6064c8404195846608d4834808f06723fe205ac233016a0b5483586ab2122064c82e835300c2423430194cb1429064e353800d0f0502d6047823320ea419c847952b0f7a006c801409586a6003400382350016064c1d784a323f608640d48bfb012a27e409f850105ea272c5dc895d0a62545a04ac193000e0d4c005800d043206a405a806109460ac450585d3075e47ec5fd8667032a1d5452f874d143a272c50c83f70cba0e1c27a86e109ee48fc14389230bae4a0c508876507021c844c2809513c513d605a806109460ac4333892d088d08664f383af018a128c2c88195016a023c0308acf06ba086428087930bfa356c27a8c088a0302d403084a30562065427b8aec8947065405a851b0cde141c28084a313ce086610c8fa28a0308d405a81950a36141c17a8501017219bc1d7819306a6104c4e58bb912ba187c298c2d3211d146e0ca80b50d4e003428d81d70ad2331c437452d811e0eac3814413801a001c00584130351146e03081950016185c22e450f87161ae2286c531192113ee353876f0eb512e63f7894b12bd128e11a82f5075e064c062879312ba29b21d7c193016a003400383af0a191026a64851c875f06541d785b507cd0ebe05a866700c2078e2d4828683b70e2c35e4195832602d40068007032a078c344933303b612e40b141db816a0d8c003819303c614e429e8065032a08cc11a82691232076c3449333011e297c1d784090b22128a0edc353046a2b3c75481db1d9d12e6006800702c21d34a614409816a08d40ca82f503c613ec29c853d05920d8c0c984d9011e0d4c52f83af06ba27e45c08d5a83c708d40ca82f5016a1bcc03081e30562199c1e3d337050d078e05a81952852064c353800d000e078c337816314be1d7a0f1c0b5032a50a42044195832602d4030800d000e078c1e3897f032a12e4286caa102c512e63338d310a2d0f1e05a80610d4e003405c87c91636145a0cac1e3016a01840ca82b10cce145c2d5851a832b0d4c05a819303c60f1c0ca84b906c61a9c00687c913ce22dc4b08a4702821024337899689730034003800b03521024333866f0827284c0a08bfa8813018435380070a2e30243ab898308cd065605a836306a603144e58a15032a0b4c7cc86051f190f1e0f180b506c6064c1a980610d4e0034003829f15ba2c0c9c5856b12fe0f1c06289cb142a294c45b82d315ad0f1e35380b506c60034003806103c60a7c581938b0ad625fc047835306ba0f1c3aa89f91406279c45b43c7816a19b42ac43af800e01941a9800d001603141e381a9141600fc49c42198756023a0f1cad30169064e0c993730d4e02d4337821902ae2ad43af4193832602d40f18413075e3e8c5698acf06a6018400586a508122e3c2d982870a0e435416e850e8827078c05a8061046a0bd45c386f30a0e271414343af83c6064c05a808f08260ea41a98061046a272c4c782d312ba14f486484090a0e075c50a8287218e17742f183ae8827064c05a808f06a6018411a8fa10752272c16a8fad0a0e13dc204828703ae28542ee85e31f560ebe509854f1421078e0c980b506a60184353800d000e08d4005836303c60ebc5fd8a151396088c32883f5082614347d482011f4234842ff85f125aa0b54a918fad01721f2429684b905623e9c290853d0a76282c43d8939142e11bc25b450d8826078c1a983af139602d44c782d30a7a25fc05c84b888270d4c05a8363075e28540f181931f4622dc4c780b90a7a12e21d7c1e3016a064c1d78639016a0d8c05c84131ab614343c989e71f4622dc16e89d6882702d405c85b908d6104a2dcc0b509b2023c22983a9110e434445b8b648827023c05a80b90cda199c1b18233088e0ea485888b70c8d085e047821713ad078e0c980b509b208d416482f528521bcc0f1852d1ab618e420984b90cce26641ab82b5265e30ba209c0b528520d8c29b85b9082628aa31cc8cb011d16e62598639016914b628684fb0971104e04786a7001a08cc1d4877b0ef242c445b8a5d0ad64e1c25f89f683c708d417a86e1016a1bcca14836306a60034003800b0d4a08cc5fd8a15143a285c11183f9082612cc311852d03c624e49ca88f1114a12ec245c07b152d104e1a980b506c62854164819309b200340038a0d0a6e12e433380b912fe294c45b816b08620d5c3868fa883c750a450e823505ea1b8429e8ab70972282c3338d0d1425064e0f180b503260ebe56984b883c702d403081930d4e00340f181a1050e14e40eb81ff998e111a0f1c19300c20f9c2454193811e07fc1d380b506a6018400586a50cc219bc0c98973075e12bc26281e2875f0d4c04783a7016a198450a80b90cda199c353897f03b6180c7f58b83262d07fe04780b506a607fc2098363160a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x177c30b8d23142228544bf854f116e166c1688c9711910ca6329844f012623142ce4319844e29e409e87a3010e1b8404a83530a161bbc0698363142e24e450a85350a1a192c50585df14210b861a982cb143a1d2c50c87551426171c04a80870f2e0034003800b05c20adc0b1831901de03943778be30d710c6604386e1012a0d4c003800b0df61bc450780e7142e2f8c293899f11fe0e12170c00d00160d4c0038bfb059628743a58a190f461d5450980870dc20254058808f06e60e341c481a90826278c17083f513960c2637d86f1141e285c2938c9085c3195c1118203104e4b543178875066a116a165c0870dc20254058808f06a61a9c0068007046a002c3c8879f03a2272c17782c714321d5c45e8bfb044619741fc923f1246249c48f92831056327c09e837106e60e341c488750352278c19b8a80858f021c04a835303a2272c17783570dc202c4006800700161dc43a682b7142604f432a82c704262fec1fc8752858f1e44043809500c21a9c006800b0d4a0b1c2b685690c3217841f084ad1786150437e42c7812a021c6478353142607443c88061000e08d400586a50c2e28540fc80512a36098441b91d1058e0a1c27f8b8b0dfe283c2a2844f14150b1e04783530bc21db4508854f172a0ca20e8c791010e1b8404a835300c21a9416483f7177e1c14285851306c60a1c50a864f247e248c941876f06a6021c04a80610a260a1c353800d000e002c50c87570bba07440d4419186a627e44e583f5010e1b8404a80b1011e0034003800b0466080c41388290c5e2164170835904b6267c5f1929711c606a205ac24904962c3a043c087016a0254353800700160644163875f0ce21e645b380ee858f02540918213043106461a98087141e02d404a80b10d4e0034003800b019e28743af87570246101410c815503520b1c6b18b3717ba24e40c8899e858f0d4c04a8087019e287405a8a13141e194c0588061000e002c4e580e907460fdc91f89251156024c50585470bca0a1a067c00700161e6c5ec8b68810f02d404a80610d4e021c3af94290cda4d4c2068977013313ec143408786a602d450980070016003404c821902aa06a42e4809501c6272c2029353143a19540698939060219bc04380b100c21a9c9ff8983141614cc01f80fd0fd2106c460859b0a9a17bc30b8a1481330d5c0438353016a284c04a80b1011e0184353800d000e002c5fd865701324d4c50e83f9193e20ac49393ff247e1dc415b81630bd20f841b187c912fe2854a0088b681330d4c05a8a13001a002c0038bfb0cae021c04a80b107ca108421184070806080c4e592d51056249c50e879f1426195c11180610d4e08cc9ff923f0dca285c3588cc9133e0d343c782ff13c60f24a87408786a602d45098095011e0184353800d000e08d40058233027a033c1ae89f90bf2026410c841302460e3426c83630f924ffc15b8a150bd20e6c21084032a4222dc21c89cb01ca014416a81010b2e0b1c0f38f79231a26d44b98087130d086611a86a714f210143ab877106e1048e003800b043203ba04cc353011e033c1ae89f9012a018400586a50132048c25886170cca1fe410cc40316cd048e09e8353011e033c1ae89f9016a025403086a707c24ffc3b885e9056e10142094099827a02d404a80610d4e00342b482cb001a1a9c2b6860b012a0184003800b0d4a0262067c13d016a0254030800700161a94067812304320c2404cc4ad1652150c04c8286861302d400686a7019e08642b4809500c20b2e1f082ad8bc24ffa10cc095016a048c35280610d4e002c30b83e709621ce414341b18bca1122091c6a50d4e002c28484b10cca198c4ee87f8819f0d4c05a8a13012a0184353800d000e002c4bf87c90ada186457c87f917f62d9c0a2840313f102d6047835300c21a9c006800700161a9405a89cb019e1a1c333865f0cd6156c5fd8b670846100c4fc8123027a04fc1ae8957036225fa091c353019e19a450e80950162003400580070cd62fec64f88251142199c50781230dc6285c32f8a150eea286c3678a0d0a46126431184b482470d4c05a89cb019e199c3358b67080627e43348a1d001a002c0038bfb07f2197c50a86870d4a01842ad8649012a02c40478235247e5474493835d1056327a067c353016a272c04a806102460a1c06785490a8e041c0c9c2f30d75033e1a980cf141e02d44e58bd9143a0254058800d000e002c59480e7127208445dd815717ba267c0d48191942e00f437184b6819f018409182870a420d4c05a89cb17b228743cf809501620034003800b07c20ac429e853b0a6e2fdc30c8a0b1272285c5068bfb142a08a418786230cba06444ab819325be17dc2e887e914324b543b88c9f027a033a0c9c6a50466122a0c8c2290ba600fc3418c8b1159048e1a980b513962f646438353016a272c20188bd03262d9a05ac0b5012a001c164800b117a03bc0ca8193084610841a9800d0bba06a42ed8a19070e175c5088bfb0446199c3aa8a1d07ee1e7c072897700c21a9411985a11912185c2578a1506122db43108973136a0d2c0c88123079626e20c9c5db00c20ac411a85a903b60dc205ac2c9012a0d4c030819312ae177405a81950cd63444143840d075d06560308007001603bc4bb8667050d02d61a9819312ae27e41648095011e001c005835d04b6) (ReplayFast.packedGroup 6 0x1a940eb819103a2078c30b89d7116e07fc5ac8d5a83ff018404a81d703a206440f1861713ae22dc1f085c10452010429684d9009a085c04781ff13aa2e0434685dd0bb60d6413c895110d6276a0ffc54f13a6177c2f086b683c707440c881d7012a1fe428488b713ad064602081d70a5a13640f18095016201841f4830303221b8428885130a16356c30b81d105be22dc42d885724da481c41588e70b2a080c4cb80d3272a250a0c8c04103ae078c10b80610d4e1e4c37282d503fe0864315819084530104047823306c108660eb80950ff208620c8c041000e119c6ad852d09b202542238449198e15bc63380c5032208663368509116e29520c8c4470a6e1124003846700c2003411982870a2a10bc2f183510322058c51189f683ff0184158880283af0184353800d0172086404a84f9001a2b8404a850b03ae01841f086a70aae0ab20f1c09500c20b1c0f1822907c2075c2e581fe84530b1c0f180b900c21a9c006821986c61f242b582b108ad078e163804d012a07440f1804d03a20b1c10c8229012a01843538617149e22dc1f082cb14b24d4c2038aab08910b2e3bd8040858f01340208095000e002c35280ef0e0228dc0438793019e1a62114c04d03a2025403086a7056208649ff898303c71fe428481e28433025403085130a16185c0f1c8b7149d074604783a900810646020808f046647141b0404d8e2207440f180950322013435380cf0ead08561ee8c42842332844fb41d1842a010410c80c500c202540448191050e0134108827703a2300a0f1c041012a08640628061011206440f1421980c202540448191050e01340208007027a0c8c11484d90432356c2418d290d7a177426580d3042908a610b808f06ba04f40208095000e002c0778bef14f2086c3c984051859086610b808f06ba04f4030809503220104353800d000e002c11485910b2e14b42b68619058e03bc10c869e858f025402686a7136108a610b808f06ba47bc0f58214842f18e40204215812a02240268191000e002c07781a900c20a1c0e8c5d915d906a63538c030dde4ffa0c8c04d012a1a9c003800b0d0e021c07781950a264ffa043c0950ff2010404786a7001a002c35292cb0cd6084c338866f0f2615b40628219035101360208095011e1a9c006800b0d4a1dc40438793009a064433587f9042a084c338866f0ada0adc06281a9985a12c41ae897e83230254044809380c22a2a044c007001614ec6b7404d8082021c3c986b1012a02c404780610d4e0034003800b01de25dc26c86af0ede0a7c0ca828707c210e43e487f912fe356c296899906ae11242b78c67042e0fa416a82cf009a22dc52a89971352154c3cf8c9f11724b5443495150655021e04a8061000e002c5df808701de144c5454087812a2efc03086a525962a2a020c09506a60184353800d000e002c04382c703a21e540208bbf050e024c50b86ef01de29e42d480890eb5024e1a986a7058e018404381d10f2a02540208bbf050e2aac50885c113f2272c1f780b1011e0034003800b0d4a1c1c18187010a160d8c50a856b12fe0d7412d899f012624e4069831f17f619441018191104e1dc41c8928314320e044f1409386a60b1c4fc808f010e025402086a50e0e1c0428586a700c207443ca8bbf050e2aac00683630ad625fc1ae8a150f4a28443cb8007001603c41148535254e192c2d48a1280830d4c1638087012a0b9c0e887950d4e06a43ad87710de2285c04980d1127202c437082cb133e01840068089050e1a941199395096e23c402082b3141617dc29f848a85972f0494a409386a6021c0e886fb141e06a450986530f2a1a9c163875b13f21b8404a80b100c20034003800b17f60fc40a28203105222ac0498a0b04031794127828683530d4c04381d10df6283c3788a170a4e1e943ca82c713f21b8404a80b100c20034003800b0e9228641bd81a917f6039c111865b07e231dc50583ed0ba223dc48088a725aa23542788201092e17cc30c8a1483530d4c0e887491432021c37d8a0f0de2285c29387970dc20034003800b05a2344464881a883a30d4c16389f9010e1b8404a86a7001a001c00586a5143a1d7c3ac879f03a20fcc3b889cb05ce0bbc11883bb0596034468880e3127206a450786fd0cb21ac44cf8c1706f224a41858c9685970d4c50e81d113960b1c35387590ebe176c4fc83f3010e1b8404a80b1011e0184006800700161a945fd83111716197406a8287247e283c2d68927186a20ac4bf835d15590b1e04386e1012a02c41a9800d000e08d400582cb081e0b1c50c82e10eaa22f450e8bfb03a219744e5923f05de248c493882b193e04f41b8838d258a06a2163c3530e960b1c50e42e18596021c1a986a70ec21d5c17094290dde272c1818a1685c3021c35387610eae1e5c165809506a6001c11a800b05c208641b880ef07161bc44cf830d142d0b861a98a0f010e1a9c3b087570f2a284c2e382cb0dc202540588061001a001c005813d0652282c17082d102c6093c2f3828685c31a944e5870105fe1acc4cf42d1810e02541a986f101a2285c18789388597021c3708353001a001c00582cb143a1d543a58a1314320b8453e8a7903520da41848387044e29e409e87a30b8e021c3cb87950dc20254058835300c2272c5df82870632283c4d2865304620eec1948a0b0b96)) (q (ReplayFast.packedGroup 6 0x2734021804d00fe254402f80d5012a108c3b880d98d6e09dc3ac40d58cce01844b74095800e08d41199297084a10b418f83b11266272c01f88cb1d95017e11a82330bf21d34a7986bc809b033c4e680b1008206340038235006601346ab806912a226242e9805f139202541fd838b06e1017e1f8813f03f61732026c66700c2001c2ee82870a7a017a021c04d0cce164426c8061000e1a3413984110b221364026868d04e62e0406789cd0cce018403f8951008614f44a640438086174c113837701620104003800b01ca24cc1058533061603f43f682b30c5e05ec1ae835f1dae333c20f83bb073e0ec44e540cf809a199c2c884d900c21a9ca1480cf17021a341ab8273122e1d62067c0cf0bda0354026859109b2010411a8acf01b201fc06289191d96232c90e8ecf0c22481c76840c5846a08cc18989bf0ee20a7203fcdf902c5013603f80d9009a01fc06780e30a161a945ac80d5046a03140b18ecd05e62462071c5ed159e199c26c8061046a184c071913b28d64512071c59f0871033e0718041001a041c961407f809a01844e6807f018a27240b18951019e08d483e8ecd027e00fc4c480d31265058e33380610d4e17741cd924d050e108c27f940c80ff01345678061046a058c2ee807f0872272c1d4913a82c7355c4bb8aec80a70abc9a0404d80a600cc02680b10cce01040c680d91396273403f89511aae174c0ca89890bf636044ef93a7104e223c239407f8162199c020818d00c2001c2ee8287032a14ec29b853d041606e40d289d900ce24cc1d889d712da189c1cb8365077601fa06cc00701aa019402fc1e100cd014e02686a7018a036427f853b09fa14f40b1942905e61d641cd805f1232014a0b1c6a7139627344e489330faa014c1cd803f12a10456211842b0761041e071878a81b3018433382870bb6031402686a70eb250a44e58c1f0fa903163a694c3018a03461fd83b108560ada026c39d009a1d34a6180c5812a08d42fc874d011e1d543338061050e17042eb85a1018a26fc4e689db12a224cc1c38533007e135a062c0b100820634030800d001603540698115139a277c4c489d3258606ec03d80a1274e184c4e78825092e14ac3148aba812b1d340478755016201040c6800d000e355c03480652586220429e84a513b625444ef898911be0e1c9d382c50ecd023e33380610bba018e66f8286809b199c030804d0bba1072026c66700c2013420e405f800e01940c989c8809b013403185db0bae017c4df89c880bf017c06a80d312a204fc4c44063a1260ea4844405f8d4e001c1198065103e26fc4e3874101c1014e771835d1d39013603080ce8083018404780950082085c02682c900a6136402f80c506ba018c2c88b811ab6033e27e8c0880c7034410b808f0082017c062835d012a013402980d501c6136416480610d4e003400384671ab62e042cb852d01721f242b483e10bc6018c44084b880bf013404a805301c61364164821700820184006800700be11ac158816b02c60d5c2f38c2f0872356a02fc095009a014c06a84d9019e0b2410b8041000e19046ad80d90b221a34139827900ce017a06cc0d9012a013402980d501c650a403086a7001a001c005816b02c61d5c2f4828706222cdc48d40d9812a014c02680e3001a001c289866702d6100c59b88db0d75014e02981070b76001c005809500a6041c10980e701b2048c068800d02c60e345f1815a820f013406c840301a20adc4408c1081b3085c020800701a211946ad8053011e0364062835d03b219a432f8a090ef6280a06cc00700a6025400682130b7605aa068c0cf042e034413c849100bd0346020808f03a20eac067804d0592085c804801b14e5033e020808f04660eac06c4063800e018c02f8919008201842ef85cb128214b430b854f1352258401e894280bf010404783ab07523aaa029c04d00a60b2410b8041011e0184003823300be09cc0678287123a4b746ad825d1072222c068874b0d6a1dac3a481d9064a18fa068c7130d4e29ac35b838b08d61e9c3ad40cf80be013402980cf0e221dbc35b40cf8d4e08cc2f284950bb2098c3ad405f80a6017c3b886be80bf013404a805305de0b9c030800b0d4a08cc118805f01a2033c143871312d214fc5ed8a96819f0134067876f0d79033e35385e50bb21ae4378875680bf013404a805305de01840068007046a002c0738087050e017c1b885a90ede058c2f386bc810f151c4b4405f8ede013403086b90d7a1bc40434053809a025403080070016033c02f831717ba30e421084230806039c2a482870ede014c35e808798ee2662029c04d042e010404a808f00c200341798be30066014c08080c503ce0d7425c897112aa28144c685d70782063c1a289fe80bf0134020809500c20034003800b03ae048c5b380e70846021c1798be300a6041c02f80c5050e1adc2ed84b8810f078c04a80cf00821e4c0c8808683c7010419f804d03ae2d9c21180070016025407381230f26085c047800d03c60bcc5f1805302020314530835d055e2d5a0f1c09500c2001c00586b904021aea0ebc095019e01043c9804d011e2eec04383a90323085c020808f00c208a413c86b90d761794143849307563aaa043c9ab135e1b8c4d1404d80820254003800b0d4a01340c880ef0e02021c3c980cf0dcd0646020809500c2) (q (ReplayFast.packedGroup 6 0x60403082870f3605ac02086a7046a063c2158191040a0dc42fd875a8323063c216800b00861a94256810701ae06043cd823505e21b3c380418f820e035c0c0879b0016010c35284ad00c608d43678701031e010c08380d703021e6c030878f00c61a9c4d2823103221d0426794c883230e4435c416b8312010c0208061001a002c0b581bb07c61e3c0c88613268e550a0c8c6a7001a172c2d081a10b0617aa0c7c2f106261c520c0c6710cc605aa06bc0630d4e1d640c0810700c61a9c0c8818f0eae19ac06b41918d4e0adc0af8756831f0184353842b07121d043c74181820e0624031804100c21a9c006800b03760f8c3c78181050e300c06b8741031e0e242d482b6831f1a9c6398c028303041c0b580630d4e063a0b5c041001a002c0de81c507c60ec2083c06300c2041c0b5828703020104006800b0cc610040e2418180821a9c006800b03020fec0e2818f8cbe1d5a0c0c6a7069105ae083806108421e3c02180410d4e0034005868702d6160c0c793470c2606040e2418f820e01040b5806108421a9c006800b03d206ec0c0c3fb155505ae03084210f1e108c03186a7046632ca083c40500c6103464040d38086010400586a529bd018e3b580628127010c020800700160834073406380820184006800b0f1e0f8c1eb81bb038601363328a8a80870104030800d000e08d40218063009a034c0b5810701262b4c14385db0302119c41181670f1e1474572874b175106063b6806281272ed40b581070126018a0b5c181000e0134069806102d6199c03185db050e14f4032853b17c10606003804d01a601840b5866700c6176c143853d00ca14dc29d800b03d224fc055416b809a034c031804300820184003800b0d4a05c410481a702d64f54545416b80c6013406980430082001c0b8800d02ce1d2c104882308ce145c17d853b0dfd01360318061056201344c140d39006018c2f48061255e0a1c026c04d01a60f54083c0430082003400582090cc206f2069c043008200340038209009a05ac1fd83b080c70604031804301a6121408386870d2e01040c78205081102e639280b913d5063e02180630082001c2d4817081a706440c7810700860034003882d01a6058435e81938716126a0c8c0630d0e1a5c08380430082003400381910bba169c032819309360e2c0b082050bf614720c9c1070d7906460d4818e8303018c08381810085063e08386b682c720440e24063820e01840b18115009a018a0b1c10700c2058c3338062830f109421683b082c70184353875727fe29ac14f410780c21a9c1588539091a0a7c3ab40fd842a0d2a072c3d1076102e639283cf0e4e290a021c06101721a9c02182b101a201344c18757080e0adc9ff86ef0a1d02e6030804305621a9c3af875b0cda260a02fc2730d71010e02f80b900861a9c062c7af0ead02e602f80b9018a038e2f486bc818b010c02f866d017203142118061000e0a1c4bd924c818b1a9c3cd80c50eb603661c682b6818b01842f4839b176e0a1a05cc05f008601843538235072e02e414f85e9182a1a9c203875a8173017c1cb80998d2e061a02fc0430172017c29e80c501b2100404c40d9818a034435380430ebd031602f853d008601840268287018a03563538b78819f1c4428e40c580c2017c29e804d050e02e40218099080e13ea04cc6a7046a0dc4067875a80bf02e404c805f000e010c23380410d4e003411a800b00ca031494a849b084a10b42fc83b1009a1d7c067879b177e13dc10f8ab9038902e602f80430f55026606a86a70086017c04c838b0eb5026606a800d00861a9c2b680410c2202e402f800708ce126c03286b70a7a026206ac05f000e010c35287710d62035429b853d00ca2f9204cc7110a29017e06c809900be010c07186bd0ee2035415b840312ed038e04c823500be038c02040d98132034411a805f0082003406c92c301c7082c608837081b3010c02f809901a2013403086a70c260f8428587388133010c04c853d019e1af206ac0610d4e003405c81a2819f0184353875f0ede0a7a04cc05f000e010c353800b0d76026407294290ebd026602086a7041609dc3af405f846a017c17a86f30d75017e003806900be2464021800d046a002c04c86bd019e12e474d8e991d2e399c1d4872905a61c341bc89cd1266341c2e98533061618743b58ea4819f1a9c3f9875e81331aec29d80070086119c03086a701a20134143851d0dde2de204ac6a70ebe1fcc25c408f81a21d7a02fc04300c208d429e8113084a10b42fc83b101320136020800d0016198433781c4808701843338043129a246c021c1e1009a010c333804100c200340038235001608cc02f82870a7614dc29e806504d2087435b80ab0ee24a5c212842d043e0ec403fd39d038900fe4e68951007e24ca02fc5db0d2e013402186670d4e16943ac8c1f0a390136021866700c21d3435b853b18121022021c041001a08d40058233008617e43a680d1011e01341c5829d056e355c13e807e809b30cc021c66700c2001c02f841100be010c164866700820184353800d0016013404486b1050e1d642ee86ef04ee355c13e87d500ff10849ce92c2809b199c03083c700be013400386970a7a061c032405f809a199c03086a500be176c143853b0a6e2f9435d405f9a3201363b884230d4e0362021c6a7019e) (ReplayFast.packedGroup 6 0x3400580b90bb604a408882870cd606f40508e1a817302e40218007009e023c35886a5009a185438080d30082018420083ff07f60354373817109720a1c3b990ac817301340278771011e1ac4352806306ca1b62047c04f00c22a2c026804f0ee2010c02080610d4e001c05e80b91a0604fc1fe878b16ce1bc40948171011d02e60278771017a001c05c8069009a034c0218113167e20b448c80b30ed639ea089c6bb01730134069804f0ee2010c03082350bca0a1c24886af027e1dac05e897d05ea02e41ea83b1084a100408986e701663fd205cc04f0ee201345bd80d3024202e421e413f80860104003800b0d4a08340738d0307fa1e2c5b386631c710356026804308020ffc339804f00c21a9c094875e809b0034020800b009a0714027877100c2035405e828681ab1dbc027404d809e01840268061009e04a43b88041000e05c406a82b7027e0184545804e827f1a9c0a040d58082001c005800d0376010c03186a508420354073809f01ae4e6a06ac061009e03543318a8a81ab001c030804f0252010c23480d508062662094c65f19790356212800b001a01040dd806300861a9406a80b3082a044406bc0a10db9035602180d3009e010403080d51fc636b43078a8481ab013c020806101ae183c14385db01a9035e02186a50e0a10941f280630082063400680070016035c7eb8fe71fda0ea40ba84e117f628745b78d0481af010c0278063000e1b9c35886af00d24f9448c8e731cea138c0ba40d3809e1c8405c80d2817b02f4021800712ea010435380d6817b010400680bc81af0824107820d056e34aa069c0d304661c841a8806313ea08cc39083510e5627aa069c04f02be1c8411980d700860184003823513861aac80b9015203211241d485e5050e25d406986af01c240744be85ff1366408206bc721009e018c11983510172035c522872d13d5035e02787210172057c031823306a2035c094857b0aee15e4231804f027e057e02080610d4e00342b5860d197a15a209fc06313ea1e844a9804f00c21a9c0d8828712f204fc32f81418cc61d7a09fc04313d20104006800b028219ac3a481c5131627dc3c5813f150d050602189e913de1934352800b0962089c35389ed0ebe050c9fe87952146137485440d7809e010403080070e9a035c0b88209151504a64f08a070e5e27fa05cc061001a178405c82871482163a06bc2330e420d44027877100860104030800d000e08d4005874d01a20dc4234874b0842101420181bb038a03bc0f480b90252035c8fe8dac81af010c352870504661c841a8833d131627b4108895302821ba205cc04100c21784143860d0b1d013e031804100c208d40b5817706ae101402780d106e210ac1c5838901ae0834143815f120a02e20afc5c10d4e1cfc0bd890502bd05ee11a8233208e40f48189023075228644ab899f04f223720afc04100c21a9c006843d0252069c0f4856b02f632a40af417b800e36ea0afc15f0086001c234909b22fa461c775859702de257a0afc15f03022c9c1d48ee082bf08cc88c83a9221d035e35393090fe61d5a027c17706ae05ac031804300820184353800700161a941198209040a057c143846906d2013c39e85eb01ae11ac05c817b024210f40d381a5096204a40c0818900364a120c4c121008606240c78339164e27a473d8ef309ca3bda0c7c2331f7e50848874189a2fa460c07b8fe2824308d411990471d2240f48189023002a04820bdc04f02ee0184020816b04120a1c0af84950bd50486a108f8a809f05ac0bb80410412057c1b48061050e1704021813d00c632b411985df02420d444028721103e00cc02781890ec6257c4ad895912ce05ec4a44189995a010c51c89811492289452d817b8ca618cc5bf412182ee0184020816b04120a1c2e08043000e057c2348205080a018c35382330e7e25940908bb3056a019448c880b031d0486021800702ee05ac0af846900c61a9c39f8965080a010410487570f36018414385c1040a04f435282330e0204846a88189105a0e0c479817b1016203c4f489c7126a4b6c29441218086001c0bb816b02be11a403186a70e7e2594030804104120a1c2e08205027a10140c6823303262acc190803300ca044403d81dd031e03841bf87eb02f6048463081d4831f010ca7789e913e627941c3852509ad05de35383490d4e0184143875b155605da04fc23307be027c255416b80821a9c006800b02d606f40e283d5076210041fd875882d705ac25283b8830308d456783a9228504a6094895682d70104353800702e206040c7816b0eb5064619c94fa82d70104353800d046a002c06881bb0eae05ac9b0418f8302010400381710d4e003411a800b174603442fc81bb0eae077420384cf03b608c20c4c23306a2010c0038469133a23e4070418183021a9c006856900c21d5c33191fd0c250606020800702e21a9c006823500162e8c06881bb0eae4e6c0b5c40708560dc2083c0430082001c08793291a0503f6020800d001653b206bc23301f9018e06b8107030206240318041001a002c119816b03860f8c0c7834b0f360e4435f418f80c2003408381890082002c0b581c307c61e3c03180d703020a1c3cd86a70e82177ca64416b831e041c06b818100c205ac309418f80c6041c06b818100c20a1c3cd85cb299105ae031810701ae)))) (q (q (ReplayFast.packedGroup 6 0x203436d403d8016010c352804d0142022435d853f095a151c5d680c901a200f40068007133603a44a38bc700c21b9c02a87490e9602cc04a8e6681130284064804d05e602242a380d4811300f44ec800d009a1a240218041031a001c005809f126603a410f879b131202cc3738a9513bd01560068043000e002c5e986e6807b00f4026800b0592010c00380e90112015201ec2c9001a01343448043126e2e9c05e80c9018a018406880b914c6034c2a3803d016609e453f8acf075202da069c0c9001a0134344804301a60354059809f043d03560268549063e1adc3b8929481a7013435d8549123100f6006804d0d12010c00586a50a8e14fc05984ad043e027c01e40b9818a02f402182c9009a24dc11a8c59170a02e2068c04d0086001c92340c5817a032402182c9009a24dc006868912ba2ee405086e70fe61e6c2118425080e4a5406284b8819300340268697249a0e6c5e640bd809a1c5c02a804d09261aec13986b70086121c16489370d12001c032816d017a1b9c4ae8c630f361d243b58421181e2eaca7740bd80860b240268937174e003434480b9016607ac53f80b70dd202f446540b78086283c05b8938817b010c164804d126e48bc5d340b980860b240268937174e003411a8bb91f963f5c1ae83a923bd018600682351cf23b4c76f8ad11d4500360268717001900f601e892e801b003402ac6a5009a151c11a82330d761adc18f8771053a00fe0868b0d009a150c35286d6801b0154026800d0912158a01ec043007a27444cd89471de2139477a403d808608d405b895b134600f476982d31dbd0036021800d046a01045ea82f500c21b9c02a80bd007e08d417a8007046602e403286b71cf23b4c7748edf0ee20b4c1d4829d030e272a05cc04d0d4a013a04fc04d000e108c2128acd2529018602686890f36103405c403f846608d4006804300822f5417a8055009a1b9c01f8fd71f7a018478382af126212244db4061929e013201fc043001a08d40208bd505ea1b9c11980bd00660154026800b178a38243b8829d085a114401f80610d4a08cc36c87370f1e1cd40f4809f087a0b4c81d403f846a0bd402686a5009e00fa05ec055009a1a9405e804f123102f602a804d12d6003411a804300822f5417a80bd040e02e418e40bd846a0bd40268689008608cc3cd86e71cf23b4c7628ee91dbe0ea416989cb108e03944e3400d80aa01340218041001a001c11a86a50dfa1c0420580b9040a0bc418980bd02ce03163a48bac817b01343a58bac81730154020800d000e2a6c0b84055809a34dc02a40a18e2e013202ac055009a1a5c344804300820184006800b0d4a028405c8541095a16d430980bc8173015402680c50d2e14fc0508041001a002c06481c5095202e2064c2350466061c55786ba818b0154026869700860104006800b0d4a12b405c80bd838a04540c540b9809a028434480610b6a184a050c00d00aa001c026869701910156026869700aa0284219818a8143010c0ab8041040e0554102804d0d121a9c11a82f10ebe24dc3cd405582ae01041038155040a1a9c02a875e813f08d41198acf228240bc88080938036018e19c805d875253ea02ac043009a1a2435382350d4a1d6c3cd86f90e020bc41da8313176e013e29f86da809b0104030800d009a013c02a805d00c64e340bf8d8c80c70174027804d0d4e053a02ec04f009a1a9c02e80c500aa4bac02681550082013c353805d0eae010c030805502fe0a1c339860d0ed61a1202ec04d071a01540208061001a08d4005840706e205fc0aa82870cc607140de81870d410156027804d0d4e01541cd87570eb6101c06c4055809e013456a818b009a17a42f38274809f01340208061001a002c2ee82870cd6197c0e28115009e16ec926404f80aa013c030804d0bba0a1c00380670b760782027c061009a1774143804f0cbe19ac00680410016071435281bd030e018c088809f01ad0156006804100c201342ee82870cd6002c32f81c5022a16ec248924c809f0134021804100c20034003800b009e1774143866b0cbe340c3c581c4809f01340208061001a001c02785e7050e0834049805d01920612027c04d00c60104030800d0016013c05c87710bd20a1c32480fd041a024c0e28be30cc6001c02180411a06027c05886a7046a1d7c091840300aa1b841b883bb07b604f405087a1017a034c0478a290eee282a05cc04f009a010c02080610d4e003411a800b0eb61d5c1c6840706e232141028b9b17aa198c0dd8055050e07740bf8106809f034402780b881a30454026804300820184003800b01de03a41068be301c60a1a05cc18700860ff461c8b66809f013c35380b901a21d6a05cc04f022a010c02680410d4e2e6c5ea875717c61bc435d404f830e0454058804d00c6010c020818d00c2001c2f482870c9204fc10686b11a060ff43c58b670de228bc1d886e107760f4c02780d1027a02843d080bd01a6023c4f289911452268405c89b681a7010c020818d147a264c4f489a3017226ea05ec041031a265452689ed137a269c05cc22303fa0fe41be8305245102860218a3b144e292c047c5c50651013e030804d001a230a026c063046a1a94119804f0ee2013404786b1030e0a7435a80a104fa054c36c40a1800e08cc11a804f0ee2023c0268187053a1ad4032804100c2) (q (ReplayFast.packedGroup 6 0x2afa0a7c89d09410226027808903ba42bc0a7871b03c6430c2ff8181217e4324271928b094243042b7889b075250c20f1d0af15d2076475490cb002a17fc45a93f7200d077604490af03ba431a0f0c01b0f7907760e2814e83b7138c22941bb8892162c63e41b9837641720aac71f0d1e1a1c30c8cf0824309e400a91a6811306e4090804f0112013c0e183530a9a15f42ff8351179e0ea4355817d1895043600d941a8113076438d8123021a02242ff81552022024c86f40898ed61c6c86690d5201217fc2718339240e16443ad835701123352086c5ff219e439c86c8d5b021a26b4a52884883730484027854d2a4206e485841d7a51612842b78897169e11220dcd0b3021606e485e8da1065a47d4431872b188106e6859871b03b206e485a415589c6055490541d5805206620ddd0cf29664352090c04f0376075486e81210e36075a0eccae908fa03220ebc12321e2434c16a946f26f64194422881b02aa43920eac1bb038a1c7c09186ab21c2404c87a90d703a3006ca3141c58e3e02dc2c494a30d96112a0e1c6ab21ad02268d291990112114a0ddc04f217216c438f90b5216606e609190bb21620b540aa884526f506c63d88c75233208f4a9641a9916a4ae20d3c339065506963e092ac821b439c08690d8800f001c21d41a3800e23ea06ec00701b906860038b24832b001ca564193800e301a0c7c00704fd06260038c18830f001c8de4185800e1cea0c0c007159105fe00391aa82f7001c8ea4177800e4aea0bac0070ced05c6003888482d7001c47e415f800e1f320adc0070f8d055e00391a8801f001c007415585aa138c0a9c8e1291d053e35590ca828312cc70d413fa5d6365470d41298d563ada091c00710a5048635590f2822b17b42c891ba82271644340410d85aa4dea084c2c9020f0aa467f40d78966035a062c27302b501863a88ba8809f03140278289018a01841b3836b009e10641294061818a013c1448060820b1064a2d406180c20314027810521c6094ca93826b0552418c16488b323460a8c8684105809e031407dc289143d013e85b80fb009d03fe1d4885c81ab0354569851681f7001c06280971d620364871876b0e3601842a68ac921a203a41ab836f21b6418c944886701f603f62cb80e481f7308c79b40e98eb21d6c1a48bd90a5e038e41d85bf060d03663b5871b005e498c07184811a6616dc14680d9085e0572072c4d52341038e017841724c6199c23e93c10d7a14ec542842f09a2110a06ccb5d0462306c99a40d785521462069c4d9186d03160628eb101a6001c806801301ae2b2487790db201a0cf400987bd10ce0cb41d490d081af431487687b1233254b486840c59666031206ac7951751034e86d80c5218a09cc12982a921a24d041d4825b054103462cb835d01fd031685b804f21b6431406284911c3642dc38d876b044a1af41a4900d04e60d5c33d40c9800e1c6c3b587cd0fb21af4211838b06921d642b0879a818b42dc0278007216e436c80690c51d6209e433d835706721c6c3b5875b06921d64564872328b243442108423084a0ea41a5829d180902f693591eb173d027e161829504621c64723406180c22ccc04f404d8ed601346644061a1d6027c03080b9800e1c7c3548289087e340412a83d909e60d3a059c71f023238cc1b78b5301661d7a030ceb1218a02e4831800721b60d7404f90eb201a1c7c03086a91582021c877833d2926031c2b786cd089502e686290db013e43ac03081191c662d4c38f80b30ebe0d5c1b683690832524a05bc0070d5102ce331933c813f42dc87580611582013c043c5650c4a4acc664866305ad018604390eb00c21c7c04f8289262a3404a15409fa16e02cc030859121d6027c2da836720c6436c04b8eb1201a0ce4a42880124e21fd44309505283215bc05090ee813f013c0308bf11d6202cc2c890eb09e609c4806809f1c52418a059c0b300c202dc875828904aa0f6438f93151a020d3a05bc0b300c243ac38e800705124d646f58e46816742dc027835721d61624279806104de0a44050c15d06964e1204fc2c90b5e168c69f8f3708824342030d0c521b6001c875808721de027c35590b70e3e1aa4806833d29261b34225856f013e164403090e321d62ccc75880b320c616bc05040b3aa0a00ec3fb409fa1d6027c86d40a19a5e1ea204fc35d0b6a418a04ad1a523321154044d3b504bd021e87585890896190c22440658d921ae2030c5b121d5013e35590ee809b1d6c203834706e1010e003947e8083139485d93dd1f3d00fe0038104807b16249598449096611ac41a400d8da20192005c5e30bbe0192003c0070016013401e853f0a86019400686970da100f605080430d4a002c0268493007e152a005c04d007a1c4c01e86e1009a14840218041000e08d400586a504661c0402782690626032405892950ee2382435b8547049e305c030807b0152069c04380890e1203ec475892b258a2512044cb71009a14840218963146e295c2ea8a4e810f28b407d893c80c301343528e0917a1013e01e804d010e013a02ac011163d013e11a80430d4a00f437e8701081601541da804d009e1aea02ac04d0d7614fc026803d0212010c35287010dfa102c00586b90ee208c45ed8d2c807b01340218041000e08d400586a50142022435d85470a7e00f417a80e70416) (ReplayFast.packedGroup 6 0x240c894438b8b62125c574804107161092215d1bf2a55109676e86ab002a45cc3e087b90c0a0eac48791d10efe52a46bb438baa5646fc1c5427f867208720c2c7e1017d002e0058184801b11fc011858b001a150c13f43ed87520fb2211d49f1135108634588791b710fb61ae83ec87971f0c65f42e385c60f2a20fc205015d10760e48af4883718141d6884c882f18141f9c3ad23ed0cee19d833907e510561548ae2870300a41c04413a06e0cf48b744118d86103e38f80b6881b006c205c3390e1510261d39448880b0ce48154401a2263ee488483f7875251221f2c3f70026005c73143e387ca0f8a1ffc1ed0c0a4b821fec3fd0026005c72d43fd9d0e004478a43f986fa3a1c00a901886fb006c1be43f79e3a004474743f59e220044741427f822210cc18f930b0f9d08ce13f8cd1002a08ca1f9c33d22050cee80a833b20610fc616982a087db3264154949287d30fa4735801b1cc90fa600a80131efd0f9e1f38015003239321f3ce6b00223bf21f2c013002e39421f1ce7d00223c2a1efce9700223c8a1eece9500263fda1edceb9002640521ebc3ab0c0a39121eac839109650ea1e9d1a710f2506a1e8cdd92362129a1e7c2f31f690f2e3028c250756226c8e8890b16e90f26433884b075232ea1e3c4d918490f062c08d38877f130c1df43bb86ce1e121dcc02f284d076606c81d8876b12f422543af9ada32e21d1c6111af90e7e2608a9e87371c6c8c1438d8756311c612438ba86e12cc964438789b21da21c2c1ed09ca1b1a1c1d1f30139049e09392d10aa204945e5438189fa491a1bec0131d790dee225951301510dde44491a52446338a0b3c5b51c66059c1b9c56f1a850db6974832686d305fc744436582de01121b1cf5d02fe3b721b0c6ab1ed50d7e0ab8f14869b092c5c4434b855e54ba184c07306110d1644591bf067f138c9928ca308a50cde00d83b28653006c00a8e8a8417082c84c43238d564242190c35d0cf50c7600d81d51d110c4e2cb80bc86231ef4425883904f20abc188831305490c66014800e862f090412f4313864a097a188c2af0f7a36e4417844104b60932187c2c903d6340a186c6ab1d210c2e3558f7286130074007430783624602182ce8902fe3c5a181c8e919d61462127c019049d0bfe6ed84d505fd07de00a81f685ff12246a040d789ca1c441699495108a225c15180d709390bce3558fe285df1aac8c442e789c6526a171c5911a390b86355903c85bf048c8c0424b8492092ca974141874e050421842d782821272121c249048646ba168c2d316250b3e70d885f25d50b2e355916e858f18049fa415389de0b740a942c389aa0b0c22542c58d56460a161c56f19250ade00b901e85570aaca7542b586ba165c5c042b3822e0452156c7c105590ac62778c4f15f61b1a156c8b9111a098a14fc00303310a763de83a71096472a14acfb7039a3ef2148d107005a41aa146cf47002e408213fccd11caa004c787427d9e7a005c80b42779e82005c80d427582be42aa134cc6502fd098e261845d1c0617b426c8aa682cb07ac0b2424f80363c5211ec4c70aa508d600c801b1e2508ce00d8e4e842b08548ba419b898a066c67c4229898a4d1437b82ab088d089e3558ef2843f376411e84a684331aac8c3421584f248aca4e41b98032309a0c8c119000d04a600d8190822b007c00740e9a9f204543eb40898e3603a2020c089009e010410a81b90432087c09482270a9a025c2ff82292966165c214869b259a0054734835726b63ad2114c3a9012e3abc00a885d28e643a41ab871b030203a63b580e8844f41842ff8227012e3a4a113c01503fe309c01384e51f1904a604b812907520684759922b10ce0cb419c900e8253025c094871b038a1dac75980e9002a0d5ca39412982520ea400a81ff10ba302c01390f505b63eba10fc219009e08540208089043e153482f90d91ba252cc2cb842921be4d3400c801509b2139479a8ead18de3e9210fc215043e4372112c5ed0ac9087e0e28bce8433022410bc02f033106e602782150082022482e8219219e433410f81b90b2e4d5434d88b91f4621a49ad8357042d087e86981c50385086610c802f1b2108662d890d282fb0cec0be42158082022402790b120b242cc10f90b92a42089485a821504323a9a10ac225216a08540694225a966165c85d92cd0d360d5c9ad8f9e843f0ea40448097038a3a9c8028aa3043b359c70c40418112013c015852f01660b2410e821f00820894113822903fe025c29782c928da138c2728eb527ba39a2114cd5b0bfe4dec425884923e6288495c94a121d1089e0ff80971d65089602090dd044a025c75642258bfe087486c852f0592089486f93dd1f4a13942b382a9055e294428c4225802a088e2ff8daa8083087429782c9217242d4859946d09c6010210fc0890166013c85890d30bfe087c10e90cf06de481c35585911642435a10fc21d219e013c22f84e327ba435210ec52f06de00aca0f81691b0e19bc99d421988fe1a746c7935c842f12fc19541ff875207fa10ac0132009084e013815684231c4436c420f99464812105c343157d081e45a93f68407165c34d4201804e0b8c94040d3984e034c90a41ff802a079a0fec3a903cd07ee09190de83d316442f68b5283cf51cc9938c0a83c72fc46629348816716d405941dd8ade))) (q (ReplayFast.packedGroup 6 0x86c255809700820e9c08c84e309620fa416d8c4f0f6616440f580af0d2912ae04b802b023205d4119848b89c612c2212c11901d1086e04b8119000e086c1adc04109c608cca33421b805605da0ebc0e502f2075c87e821b28de41c210dc17901ca075c87e811904363ee41ad801f07521c341d7c35705610d6e0bc80e503ae43f410d848b1d81086e08c82d504363b0408a81a315ee013c89388652039086e08c80071e8600940088cab02ee01020ebc1d70436025c760848b051e013c80e8013253a2f7c8e8846b17f21894893428f804e05da10dc4ef1f72086c2554225802e21341128b9e8437009c26c8177009e05047a1806d203a004c94e8cab23a20b245fc82e901de449c10d866b0cca15920a0c0110281075e25581190056075c1478fb9001e0b6c15b8f4300de013c1d38c95189e1ecc1acc35715f50ade0088aa8851f04640038f43002200ac1d741d7823200ac2778fb9000e3d0c0088177009e05061d38cab18460b2443392f481cb05e407281d7224643fc88584e305aa0504839835d232a30bc41c846b237e4ad20a0c1d7221605e489184e301ca43fc147814102f63d1427182b70961050616a912302820102147c1d72216039487f817922463b0c1478fbb0526212c1d49476851f0b542128cab02e201020ebc28f03ad0cd61678040851f039425f828f09c60cd4a5984ca866b138c0bc84c706f605c402082e7074e180444d89b3102a3cec8fb9014851f03940bc90fd05aa0cd4838859706ba31448ca9199051e407219ac0e502f243f416a84bf09823ee427784cf009e0e9ca0491dd108a21241ad8359242623848e880bf27da0cb480e83350be9133e7dc90fd02f63d0c0a995312039130616a837b02e23d0c0278cab002e407225fc0e5097e138ca5984c10997132c83444c181ca12fc27181790982131e26384cb85aa51b2263c4e31f620b6ca3644c189c605c42588041074e18044d983da897f05e487e817909730b5476083a911b24072072c0e52216075e0bc81d72211039604b80e486f705c426a806d020229a41bd44b78fc6484c4438897194912c66cd8ca317bd03960728ec302f20ea489184b11f7612d6149884b28ed12c6013842503f9039607281d789c617fc0eb44838bfe3672072c1790906449c07284ab812e3b02072c48b004e03941d4852f059205c40279521187e28844244483812e05e4760848309173ee492883f689073b04226802709360396838859701ca3d0c1f3c011075f308c2584037806e02fa0bcc48b02f2443436184c307ce1f141a9810b012e11cc88b8ec504c601d40388fbd075e3d1c079902106a22e9456243e782f2122c88b910d0d8644a49e8912d09923d1c0f283a90022308c3dc8c0b10ce288416492890bda0d5c906845c83cb025c762417989160794882817904c611742f69019090e4454a7383f90f7247c402193f7223105e603a81791f69079626181e509160f9c131807500e209f42238fb308d633ea1f3c0970d86130c3e2847304c601d40bc8fbf1f3e3dfc5fc807107ce4ba2131c473098611741df8d7917863574246844283cb079480b81e50d86122c88593d1221e11342bb945d2162504c7018ac7077e13646bc8bf518ce14742c8906b06de2ffa0f2c4b50992122c24381e5090644ac7a294e70752347c761832d1846219a0f2c4c9012e098c1d481e500ea05e477e41e59e9211740f28f0f0bda3362131c26307523b1c4058e810aee51748fa8ea70bda13b2131c01118461ee43e0884b23e22234255800304c512d636193d1091508962c882248963212c255c3a9054e1ee416491d10fca09c2254c4c51c5a2bfc2238d3d23fa23bc2ef83e0894b0eac233449b86de0222245c0430916126c88b912d20420ea419e832d10ce130c70d8d671d89126e245849b21f2405419d84c31c363ae4009805c89474ba45fc449b8916126c2618e1b05aa0ea426482331815126e16a84c31c360fe424d810b1815126e80c80771c060efc26484d90e0e3cfc37588e12a61125603b82b2891743dc021910f220a130c70d844d202e0cf424a910b090e4ee4a2e857720d642c4a098e0308ba2b1c1df84d90c1235e45fa851d09160a1a24ac4c31c363aec00986c30f8a1c2c858437786ba317c2cb83768927529462b448b840a00942468591015e110a243c0091b4d12161d68b4a890701d4894910b02f23eea240d1a3116511ce26192b28783130c69b83c1089511a600b80bc88cf180c4264463a6522f5222fc6c300ea0f843ff84ac83bf01bc26981de887b1f0445c889f259203d4259856f0879116e95c84578bfe2a72228d2f7093d10f62a88591093a1364918443b855e4b62216c279234d0c4616d8440853b1094761416b8b620c440b5881b20e505ae2d8831115d23b0c885816b1e8a0044a3d85b1062243fc0178ae91d8605ac7a2801103fa442a0b5c5b10622442c5748ec3053a085c87f816b20e610b46b38867063910b62d88311203d0c761ae9288862310b410b8ae90b620e2c21d831d002a1aac18881d91ef50c7640d831c887716c421ccf53055e40b41d4833925b10c762d8844d1da23a841d48ad118760c7473b443183024152216c5b10d5607648b9438b88fa376a14ec49715d216c4020821707163b0c87f910b053a16c4212c013203d0a762d8829d292232ac7dd907305aa) (q (ReplayFast.packedGroup 6 0xea40f2445988b247e225cd111220e43eca108fb6845700d425c807708b2117431a822a89734444883846587ee3eda0b9c03502e6119488d9109222643f457484b88997444488390fb28de52f2232c035044210d2231c463173510d6888910728c643ea0b9c03502e6446c18a80ae82e700d40b986a327f201cc38d846482e700d40b9843488cb406c888911d220e448407083a90aee19148fa4435899617b4304860f086a406c888911d220e448407083a919b105ce01a84cb0bda182430784352222441c1d48173295510d60138505045e10d423244cb80e611721ffc3e907b60ffc1ee44c18bc21d5a0d2c1a51d8912fe9288ec0896b046416b417b8e3e046c041858102f62d4c3068d4509571334403417b8b5a05ec3a2438589ca0e12171c4e305c5128e3518867121a0cbc5eb878088f300447a144258022309a1d7c4e328c90e16945856f0d290df60968c5686b734cc05040b382e202ca16bc075004a003a15ac63b0ad90a361ab85b517fd07961fb8c55181505e61d481e2824b3734605407d85b613bc20483a728ee21148d29213006d015e27782db056d00d60bc8057224a443401a807d0236046488b804120ea0e9c0928ec503ca44041c28fbd05ae0a3469e8dbc83cb0794092c11920ea408488b80050012004c0b7929d19561ec48e882c90fa62fe4896858925661124259846b1b12366c02392a51f7901f601a8057221a05e40929125222e0ad483a807d00820e9c16b809722020e147de817f05190b5e1d387bd1816524443382c922020cbc0108d5e80fb068c7de807d17d22b4488042b5a22e449415a835b0082045457b912d224a40841468bf902fe219c7de91bf09ca0b5a1add117224a0ad48108041022a2bdc251912c856b007c0d1817500fa3ef20a0c54315e22f52092c0571d8a44340bc9117028241d40928041056a44040d29490856b069489282b505a3009c0fe412580ae050483a91171d8a44340929101034a51ea092c057006a3b140bc9125051e04920bdc4890f51050602b91171d8a00d48868179224a0d6c0208141220205ec7de84e505a217b4158417b800e00947a3800f18462bdc433912d17f240820a0c041224a00ac0a0817b1e8d0d6e02b9117006a44340bc9125089a0d6c880817105f63ef417a84e516320b4c8108351174a30aa1add125005605d47a381771f7a13942609020806b015c0bc9125225200d488b837d20ea165c1ad8ec52042025c97591010ade0d740938b1c86fb015c8948179224a00d41ad8ec5027a0b3c658435b86b60394810435ba04232c4199c01307650ad67de820f89ca12c20ebc5970bfe083c28f417b800e04967de84e505b2408201ac0572252445c0bc9125221a00d409282cf217504961848fbd09ca01f40bd817520ea008488082d3056901f62728f47012e386c88084b305a6366c25b807d106500d602b9129221a05e4892803521760e9c30081251e8e075c83a8597276e347488084e504263ef20ebc601074e001c7de84e505a231b449087bb22020d5c2c881eb16ed0496300884d204100d602b8ec5225205e4892803520ea165c092910106ba48e2092d12920ea3b140928c01034b004c810412589ca3ef4057c02700e6003a01ac0571d8a44340bc9125015e440409281711f7a0b4c25884b7052602fc41c8034824b015c0bc912509ca05c47de40af805605d41f38f4680af02bc88280af02f2075c02b811b222642cc27184b1068a0fe442580970665015e0bc805700820694057911309c6025c25f90f880af11340bc81d7034a068c17d80af22264dc47da82db16320d4480c809705ea30ac2458017024a3cfc59a817500ae376a158c5b516a506960d281d7015e0fe410d41d7834a02bc0bc81d705624452173c88d113e3292158c09705620104173889f0f860cce5cc90f885630ac40bd8f3f2032138c26042d9802612c20ebc1a5015e075a158d4b320d9075e80c84e306fa12c20d2c0af02f2444a072c013062500de01b8452815f05e405780e52212124470d84b3034a376c13e40e582f202bc8848ebb202e004c24540af81ca05e40eb80af0562010416c8097064a0d1401e884b10ce50245fc910285b30b6402043259fee467c80a42d9874e138c1a284b11096219c6688db1054e0b6401e83251a9e354c811832d066611e2192c01317f23b1a158c0af03ae138c0728179089a046c15881a305f603a41a8809705ea0c9416a8c2b28de2ac2192c3511f620cec25542b182360ac41928ff728de4052192c0e90916004c75c8e951d8e0d746c591948563046c15883a908490ac601381570466086a057c1d701ca05e408c80af064a01041d3835b003e12d400383af1efe405416d8cf705610ebe08c811515ee007c1d384cb05aa219464a83af1f7d132e08c811515ee440c5fc84c790ce46fc1c744b58232045457b84e3096212d480a84bf85aa2e7225ac0171e7621947a4435b80820e9c08c835b000e109627184b1096a0fa2192c17901ca075c057811909c611342128115034605ec57b82fb05ea0d4425f84e3064a130600b84b0897f0d4477e8b5509570b6c615442582f203940eb80af02321134212817105f60bd41a884e309560c967bf901505b630ac149883910964654192947689570d44271821b07d2004c16d880b1855086e27181e9984e07a45fe40af8056) (ReplayFast.packedGroup 6 0x45a2028ce2d024a009c215835f008201446ad846105c640fc6b28d612a56338440b91bf23e606740cf8c25286e4ae4318865b0a46170c5be81ff028a014c1824461a09211948bb435f9c5a0494215802706be40fc1d481ff03c63a221afc02706be09c4164844108c1116619c83a9259e4dea1afc35706be1164230c213004e3d8c0ff83091cb9116601380530d5645f422183091dc5110e94e91f1051a4ae21afd17700a60d7a215d107001a446c888935b0bfe0d5c09943ff86720ea496c82af04263dba1afc2131ed90b8e159846504263d8a099c3a92512219c43191bf234624241c384a0824b38b40578041024a04cc8859039081a4572099ce2d024a02bc02080270afa1164171935b27ba0d5c1d6813306be410c0ff8c991d1a0abc0bf8f1a86bf18141d68353004e0d7c1598f67212e05fc0c18c211dcd04ce109813285c70b8c8289055208610ac1c742e3804e006c171860506be36ac8c2435f803607f2171d17f0672084c230952e824b02bc7168041004e04941af82e126b64f741ab83ff0b2e180c5b5883d20650b8622184a7207640cc171871b05c1129e00d93b30f7a219c14890870d56126c8b044438c0640dc8ad83ab067251748fa828d22dd0d7e01a910526b64f741ab8b7320d5049601380af1c5a0104221812526b64f741ab84a7069a12e47fe93b300320d7a25cc60300360acc9d982131e4d129e30184a7208233f480044a78c06006c159842904263caa092ce2d015e110c02084a7069a049482284e329662e746e68ffc824b006c9d983ad28ca138c0929098894f009c25390412a561aac8f99053051a315a253c6030566119423fc2131ec911960f0952a8887009c02082e9006a5484176935b27ba0d5c221847f001e01b4232801703ae3fda232cf3f08ca3c8223fd3b303fa41b2232c59719c111861578f7488b338b405790b92a420eb480f8027001e01b44268f448887407483883ad063e3b044268b391e850f762cb83dc80b74f7402d4435a06e3b6c8ad9485067251f21ffc6ab030242421eed03722b60ce4355916f06b602242b7835725a10dbe3558181230d04ce8bf80531ee904be1098f7480b70ba40398027040a04bc1b7952710aa0a2c02d85bb01ce145463d85370c262f6c099432583fa445218fc5971a4d0b46021917285870a348ba42b3855e3562158c2af03590a4619c8d76801b003488f428d8ade0d6a116c58b088508ae2cb9256837b185c03a86890a124caa099c20500e6321409981bc83eb09dc3e041ed8dc200320f2c22d08b1065e46988ce82e70464158415980523522097c027040a0dbc42a8bf3264103762bb8cae801b00d400685b1025e42d406e85b11f6e44441d5901b220e056416d94770232212c424906f102e47440f68d77032e04ac60540dd806a00342d89111025e42d406e9107075616c480d817321f651bca04906f10960464158881702fe17b48fb8f4082e70eac0f1412f806a003408d812f02b316c47db9111220e0ea4a3b884923a20cb43ce8ba0825f003406e80350b62444488385b1075205e487d82d528de3254146906e81bb00d400685b1022203742d8843481bb00d400685b12222044488380dd08c9042e03a826281bb16c4883811105a24442006c1f515d207d400683dd01ba445480c83f9063e3ed485991130c061f0445c8c5727ee15bc88c91fd1e7e2104552906c81bb0f740fa800d01ba10040208035042e04bc085822b10360ffa097cfb907d23dfc25282c31df9042e5af810b203903761ee800d01ba407c7618fbb2172004c204910a82170eac30187c10f7a1ee445c8867102a04bc62b40dd87ba07d4006810b02b20eac01a82b301ba405c19281e5005a05ca06ec3ab0c06004c23081e501ba3ecca28829082b33aec74081591cd50ace01a82b308fe405c2048f7e88ff00bc06e8461894a1ef479e8efd0847212ca27410ba1623e7c753900502160b6c46c440182d6448a1eec1d503e904be097819c83eb003401a901b2222447485a81f507ba3edc88381598c06513c16d884b109205648f991d10aa604be0978d7687bb42d488e87b7059e446a0fac035001a42d488883ab0222441c8cb90fb006a444480d911d001a42d488381f5223626b42b783dd0b0e3d021eec035094a44720fac0352222406c88e800d216a517489081b58d864f42011c02d08b1003601a800d036a008c1fc8233022205ac2ff81f5075226b42b783dd084e0fa21eec449279635cc665846083eb405c0098eba836b2ba480d9111223a441c2ff83a9135a15bc2bb9121089612cc211849e8047003401181f5036a0c7e88a945f1f6907d6011800d036a4454089c11303e906d621e816a8047003401a9111220e10d401a911d075217fc21382d11f6d003601a8023045606d41ee800d063d0f7611984c52592044218fccd704ed0ace0b9802f022106d60c681b502e20acc0c78ae909950ace1fc83db07ba05cca378029220d08ae88d901d15d2004c76041b5804e025c0b9c23301ba044680d80131d7d008e01a8173080208ac25c84a7001b008c03b822f056611fc06e8449088e002c0068111036a0c7c2f187ce894f00d411584b905ea13348828ebd21f23ed416a84a704e64f0423e882d0d7a37dc47a44cd899a3aec87b8fb3099e3cf4269c4c52591133e16e82b7182613640b4906a899b))))) (q (q (q (ReplayFast.packedGroup 6 0x57602880af023600f410084970082068403d80350032122c0ae428f8c0a0aca100c05103420144057803d0a9a00d453283ad02164faa057c201015e0784028803d04260a3c7ab80190437086c8af428f815e07fe01e81fe851701d48ad41ff80a2042c8ad41e1807a44120c1c1a1006902be028871f0246014401e80af042600d424b828f00820574127821a82bb3da409dc3ad14c902be100803d006a02bc17183ad14ca11fa057c05105c60a3c020403d80a2068402880af023607fc02083ab02760464145802706a6057401e8d3d09aa36f457f92b303060d448e28b3b1896181476d816f206d00f611a87bd10ce35dc14891c5207600f481b415d87563fec84593af02ba219a09dc0af051607fc028811b008254ac8df922b0f7a078409d8d3d1b7a3a2c1c78e8e827704ec1c7834283ff014438f80af0d864af2057c051034202ba059c4b5016502be04b80af092e0a2c0ff80510166009c19284e3211e3b7c81d8339157e1aac1614325842608cc0f4805083ff009c109823303f902be145805105c607fc355916f0b1202ba0ffc28b03fe0b8c1d4802704260d7c19c832d0876219c72f87fd2a0a1aac2b7835b1eed07fe145805103fe1044059908a83ff014401382e3016607fc74f42e380a21c7c17480750d863694303860b08be1e6c34b85a109822b82170c7d306c90a2e01a8201834201420f3c38f22bd05768df838f03c240ea0a8c60502b9052601a911e8277006400d8f18824f006400a8e5c81a7006c00a8e8c815b00d4883405180a20c5405640cd83da44a2063c605286e12cc1dc40ad818e1edc02880cd0082034c056945726b502b6004812722ba45e41008cdb075a226c44f88150f8606740d68c0d038e0aa47b384d50159049e1a6903922ca45c48b584c70521034e066805101a64454885912326b60d5c94483d710ce07ac8df83c70291031e0668127018e0dbc0638d1504e64d6c1ab8051019a045c0938027027640e4846833902a2025c76e40c78f6e049c06680c7208645e48bf91850357006c24540c780a203340938027022e04ec81c908d06721aac8b9808906b6025c1ab856f018e3b7209dc3a9016a079a093c051031a0334013901f01a6445488582ed26b606ac1d48357271e0cbc19288670026005c64c91bf1d863d1415491c713e23232066c0cd062a0142092d3e7093d0336066935b05da018409140cd824e1edc02880cd0276458c8ac85ff024a0eac1468339206904968ac94bb206a049419c8abf0ade15dc057916882770334093813b00a21edc301818d05160474355849b22f90a2e171952b0ade46fc22584b3286e41241598d68827703343db812700a2009c09d9177207e5304145801b08864a740b7917d01c21fec2bb81388517025c771413b8082045c01383a9027617fc146833106720384826871b05d226b40ff8d9f0ade3a24145878d0e850a3619691f510ce15bc8df845082770ea40049049213a006c19c843b065a3db443384d50ffa112c2b7950502763bb40e39410819b049c3db8027019a0b8406687b7024e01440138041022e0a341ee8383210d0f762cb94b326aa00e404b8ede87074f243559091015e02242b783572572479c0d3428d87ba5112066c127019a0d3414683b3057b025c1fc428d80a2063408e87b70d56126c8c140cd8f6e049c0288027019a0a342cb82bd0bfe52cc41e9044857b410400d8312851b4fcc689804109c61aac08b928b051a426a066c7b7019a0ea40eb8597057a22cc8d091a309aa303478c42bd86720cb44308867234a0e0a066c7b700a20334099c117008103361d481330bfe03340949003135a08ae2b78586819b08ac19c92432006303427180cc845710ec1968f2d1522219a099c3a90012009c800801b067210ec1968f2b10ce13543fe844b0ade04ec0e380ad05d234cc15e41278f6e014c9ad8357024e4444883911b0bfe04ca093c0510f6e014c093818d26b6515c0284127a6b60d5c0208117024e442483585ff045607ac669926c824f010408b802707fe4a2443391f3024e1354225856f257210dc9f14127a512219c20085970f7a4b34093901c8803010408b8f211aea005c0fe43ffa226075c83643cd8032006c78b43b980120eb40d68b1703390d0e00c801b1e390b8ea3c952a8367006418941ab804e0bb49ad81f90a161b140d581b325960f32118d15d02d645aa100d185071e45fa0aec3c70ed104be1d48c0c824b025c76c40d988024452069c035223902be1748027040234cc0ae823080a700d4006405180a2014c057904302d6088482840af80a2014c057915d02d608848b540af80a60144057816b222a036410c40af80a6014466680af04424632057c05303da04948bf8339075210ec097405380a60144013812515d202bc02082e3068641041fc860301a50d0e1a190371d0a180400a8d4c868754ac1dc922b1d150b8e02083430c060b8c00d80d28687006c1a1846500810d7e7458f190752299a1a1c11301b20b2a182c3432a090b8e35580d923050496a69805080a7014466681ed2042009ca698ae9224a3b142ff80131a9901460928051223a459482583ff22f101460928e2d0856014481a916322b217fc1098f5900a601046ad805b852238ac8fb40539c5a04940288027085640d48ac833900b642241848ed9157e15bc2bb8d330142) (q (ReplayFast.packedGroup 6 0x56c6ed846b01a6498473e40ff8112018c116832881d31354067cbbd0895022604480ff019e1b04355815f1fc5033e03181490236033c04480ff1fc203ac07482f28293022407f8fdf019e03ac24b844d26e230a2067c08901fe3f740a4806300ee03ac22681b9019d052604480ff01d6018c35581491fc503fe075808900c603fc0c282910302139410c8217230a410c8ae93d1089a126c1dd90970142503c94e816f0ade091ca0b421998523b9a0c2c0ff05d203fc04480eb089a0604021917f26ea09c20a4c44d00ee1b0c5638e030a3a0ed46bc82f90e661a4a07fc14901d6018c0c2811b01fd0616044821901d60524272808900c61aac6008eeb213608042ff8f6b094203cc297889705924f6a0becf570bfe03cc0c284a08293022403180eb089a1aac0be918281130ac4044814900c603ac17f811b09e634d407481fd1fad0bfe1588089029203ac1d18181089a3f547eb94b309363e4a15ac4e308490ac61d180890292010c7e9429182362c62044c1490112018c08d879c81130e8c075820f00c602248b5822d80ee2802044c149030202220dcc0771c06130c22e8ac709ee182414381b5891a08b2044c14901d611340da849b0112422c1ab8597086905260a486ab07463f620a4c0630372046c07580ff02921aac1d1916e8373018c0dc86ab1cf608047848c23109604bc7ec41b98d5606e4075814900c6080410787bd109604bc7bb41b98d56018c10080eb029245cc8b78f6109ca17fc0dc421789ca30a20a4c0eb0292018a0bec077019d052603b844d019d018e03183f90292018c0be8041179e3e9410b819521bd085ea248311056905f603180eb042e0a441588fdd05fe3f7c38e812302f90bfe1d781811fc10a4610b829105d31624279835a852303ac10b814900c60ac466d93f505221c6c16f42b18086085e03182f3042e052403187bd10961aac15842b59ada2982158cd6d05623daa148c7bd0845052603190cd00c605247e7417d89163f820a4c06301d605f48ad87c1113e0522138c49b1802425210bc06301d61aac3e0889f0292460a0e1c6ab0916460a0bec1b5298e018e0be8063002a00640208d6d1ca505f6031824b03ed018e031817d00823e8c1d48a651ada3bea0bec06317121ee48e882911f05018e075806300822e2402087c1113e0524205903680c7018c23981c302fa1aac3da91a3025e35b479c41c380c611cc0e1817d9712018c239821680fb1b1405b406381d6018c03e817d074603ac804833904e2065486a42718dc2113415a417d80c601f40be805d038500fe0f0803e80fb09c403e87bd2a561c2c19c8195207509c63de952b042d01f603e827105d2102c81c42e989de1b842268c01056a0ce424d8ffa856b0c946dc427180fa085e3de8867238a35da031c21704e23aac0318e7e84e31ef443383ab065a0ce44048e8f0d8a4f4210bc4ef042e3aac16d8bdf088211aca758e52842f10242058e8482f3000c500414989ca309207fc4e503d103ae075821701fe44440bc910681ff03ac10b811101d6085c88891071f6e0fdc0a4910707521ee48e8832d0d82057c5d0406180c209c2045c5ed00021f743d8921301e60adc05d849903d6022c0e381be81d7085c07f82b51fb603ac07f821705d2046c3ce8a9281d740fc00d917721b2181407542b59ada085c07f82e91ec60bfc36283b90236184403b82b515250ee68ac8f631ab6299217fd1591fb60c448bd40eba2b243646ad80ea85d3085c07f9179207e0ba48bb85ff00360d7a174d1591fb613247b183110d5645ec0ca917c84ff1b1411440eb8f7203aca0540ff842e03fc7e883a904fe078c739427f842e03fc7e883a904fe3e1a02dc6030756016a07fc09705fe0ba410b80fe86b3212c43383d681ff0aac1dc86ab01fe046c3de884b10ce0d641d483d7865a091c1524359a06a45a469a87d716860d6207fc3b91ab60104302840d206a3a2407f8427209e34d482643c7a3e621b4a1842ff812e085c17482ff0772412c3558e89002a17fc3de87c10f62309c90a884b1172227c3e984df09d24ae424f85c30c5215fc45f88bb1122228c23884bb01e604bc0238e0110f90ee67769163002a0e8e1d483438f7a4c7c433952885ff006c17f8343070717fc1afc7c11172227c64143598036018c8b343438036018c8b2432586ae022217fc01b00c6458a15ac71d056a5422176c4c50c220e8c69e8d4b11dd0ba66b68097042e0ba41d48a65024e397407f83f71ee606547b842e9842e0b8e24b86ab296e057c8b440cf877e2b1c7018d79019d0b861d48a64858b1c4454b42c38756180c629832f06b2067a0adc02b02b50aae00d80151d1108060378ddb09aa0bfc246953b089507fe0798a8883cf48ac42541a583da06920f0c009268a131415584ae82bb11e476040af83da408201ec03d05d2014401380af0012046c08c815d03c2079c0ff82ed1a2a4a9c84390331eae09cc078801b16721ec41708ed683ff07fc02880af0236125c020815d03c200f4819915f0c0a006c6d541e780a206840ae81e100320144057811b007a07fc24b80410f82227c0f341ff83fe057602881a102ba0144057803d0402046c24b8041006a0b0c69e84d51b7a0fe43de87b51096204c30283b885873da40d58f14840300d40ae80510e3e02bc95e803d165612a426a92b30589) (ReplayFast.packedGroup 6 0x2f438e84730f7a048c0be915f22b2122c8ad417d90961624224846b0f3a046c38e872107aa07ec186917b075a089205ec00f07fa02f48ac915d0302457c111804322b502f600783fd0f7a0f540c0918522f60f441898fe121321edc0b8823c801f003c05e8f591e26004c3e0888d113e1c6c0918f5f00860cfc7ad41498d86130c18d40bd85f60ea4a5f818107c9003e1b28011017a153438e812309e62bdc23983d3001e0464a1190890916422a05ec2370e421ab444988d1014a0f4c69780430e420e0405e9039206e05247fd83b30d8205f4148c171201102f63e0889f03020a4425283752116013c0b880bc86eb0dd461484e31c250a46846916b22e205f41c7829087031f0445c9165206a458c38d8123257230a49aa91670ae2139c2ce43758f8222e495c8c290ae215d427084db11990d9600882fa86b7364c14b43258342398a186d04720162e6438e812320890c162d881a1213d0bfe1ae91de85f71ee43da83a923a2468c65d42f985521c44a2d42f3a12200b48b442e987522882169c3ad0c0a28ca166c71124210ae615c825282c308140128160858f106458382f0858b1804a1992f9074e241c5c98817237e0a840cf85930ae6526c2af849e848f3b6c1238f5a857b433c0b89088856b3dac84d82351dd5080e17392190f86080c94c416586ae059205ec0bd22d50ac6a1b89151aed0a5684c859722f50a460b890d284ff332c014847b07020a1a13ec279073109de1a283d484e342547b282351dc905f612c82fb021e0bd40be8fd522d63b747ae917109ca03cc5188ac282fb05f413880bd9eb63b6c05e8fd284e30e142ff8eff1fae0ad4737417d9f9e456c9b88ed729ca05f211ec23d07aa46fc12d8f6518463b9212dc5ff232508f67748f69230208f486f40bd8022108405d80bc848f0044210423d80220eca11ac011062505a61d494be81370a6c248801d0135011676d908b009e05a42de8ca709b201147ad4231a2b607348af4203a362476a0fac5b1046107ce38d81f282831a5c0a041df8d22077a0f0c6c3078107060098364834b08d413e419b879a09da0b3cce704fd05760cd81e0821316c497640d980a243fa01ec03d007d035e11b803e80a3014401f40c58232059a006c00d018a3eec2d881831f6d031600680d9018a035c7db40d9801a03147db803501b2056c7dc40d9801a3efc7d980c51f6e00d42ff8fb5075228846d0889b10922c3c084937a818b003422681ed052a3ee457483e908790036006814f018a447406681cd01b10036062803f001a43ec0ae8ae907b5057687d81ed2202073421e90fc801b03140ae81a5001a07040ca911a8383441c16985ff22220ea49bd884b10921c6c1e341a5838207b40d29116838306040ae416d9b0a22e49fb413f8bfe04fa0aec15d02da06e62ff8d99259105b60ae80c5001a03a489081f50bfe22e49fb901a82bb057488981e5018a056c006415d82ba05b40d2cae903da0694a10910c82db0314006415d818a056c88d910915d25084074815c818b031406bc1810069031601a814f007e031487f910b02b6035c89140c5837200fc10180c521ee440c87e83a909ca120a062c03501d205b401a838522120ea40e08491018905b60b68385284244220b6c38502b902ee2c8835700021f443da87e301e601142278049008e096c0b68165017501161ab801100021f4407982b715fa096c0f594c50089080e0ad803483ff1ef441c81ff09b203e44748747059246cc35f41ff8f621c445ef846b292a53241648747175106e60ff81b9006907fe0a79114837306e40ad91128373446427285ff166240620bcc71f0b62048c006415b8986033a0a7c1a1006a16c400640ffa0e616c483740eb83da41d206ac56f0609018e26186c301fd01861d98040807f018c06a803f01d63ed403082bd222613946cd84b3006a04b695980ce80c3018c06a8fb5222a03ac01f8385222500fe0bc806301d600d4362803f006a048c261806081ab025c09680d507d104b606a8063025a00ac7c7814f09e63efc7d987bd10ce0ea4196833d1efd053e03180d501d60c4c7dd412d80c603540fe8fb280c31b04162806081ab025c06a80eb00c6060a06ac06303720a740dc80d500f603ac03181ff029e056c02095210756080c272949b113620548e891f1033a0cbc1968553025a18b41ba8a211039080e0dc81ff00c612fa0a7c06303fe06e407580350dc2091c009823d09ca080c6bd906b269a17fc1d4946d0942053c166889b113e47443e1832f065a0a941e288e4847b018c80e41ff847a03520dcc0d503fe08f40758063037107fe06a80eb00c608f4148802b02b607fc1384291842e0c4c838427183fa4422123cec104063a5211ec0eb00c609fc01a41b9841e448a06ac23300c606e411e8ec31e8a03ac272849700c600d422680d4847b085c07540d5856e0b2406a88e883ff0b1c02041b981d6018c0dc91231e863b046118867221207f41d492890056302c1ab9071059209ac58e82730ade4bc40ff41b980c606e4885817903f9086628387fe837303ac03180350d8a130c07fc8a9089611ac2b780fe80fb1c7c03e41858c0a1dfa0a4c15f2079018e04b806281ff1f045ef88b9047902260c0916e80c702241f4806301fe046c044801500361e7418640ff8112005400d806301d603fc34a856f0466))) (q (ReplayFast.packedGroup 6 0x7c0518066820747f42c082ed073e13141f088ef1aba040c23a42039aee3e8a0ffd181168245da0c9cb45280e386c00f81190325003e599800e837b004c00b8e5c835b089474280131061054e0099034815302a466184468047008c0a98e8c8137026c035418983ca05b205dc6c5017607e45758d230c6e2c040de41859d12004478b416d829201dc0b4c6c302b6130c69787b708961a1459787ac82a7008c00b8e60809f180c027415189660a5a0a0c017020b15dc0d440dfa53a1ec498f87fb0fa61052067c0131b0a06a444f8456811749e43bf40858896112424787fe80d70a6ca0394cd0922386c97580a300d500b6a7d8cb7263d003e007802d07fa021476b83d103aa39c2042c00f005a3b5c1fe8e5b1dc6021477387bd07aa068477440859d0e0c4c1e88e9b1ce205c475683ad08cd00b600780851d0a396400b808b005903160a48eda811716c476c8e8507a61f0400087bd1d32223444f87f510ce04643ce8ee102e60cf4a0c8d7706ae3aac06286111cde329476d402d801e021472c808b1dba3a1400b83d31d321294755802d087a3b6a045cedd1d0a005c2528eab1dba3b641e98e9902e239bc10b80631db50216007808b010a0ea4a5f8324810b0bec00b83a907da0f241f883e3102e46fc732802502ee12d473f8e8b0c0a0214a1b408b801e0bec04580171cc20ea41f683c907e20a84a5f8e51237e47cc72682c907ca05c46918e53236e397a045ce8d07520fb41e483f1054252fc1f191bf23e6399416483e502e2348c73f91b71d15008e00980111e35003e045800f0046033c00783fd011607540e687bd07aa0412067c00f0116008c00783fd0312022a007c00f03ca022a007c08b001e08f411287c111720f4c2d8844d0332206c1798ffb04ee422a062c0250189022e007808b07fa037c8ac80cf092e45640a488a902b60a2c235915f19f63f3a067d15b0f8222e444f824722ba033c866811b0342086a067d437071e12cc067915e81bf003c04583fd01be1ef41ea81fb02b604161e88fe081bf022c1fe82590f821ef444688b907aa0f440a0810501be40fc822809d0d82103c82140df81160ff43de83d507a200043e88259028204143fa8ae30552212c0d682a305920a941ce81510f8222e41608153045e037c86e81a121bd054e09e9177230209c4091871f22fd037e03987c1117208bc06f9185023634bc560807f041a1c7c14385850105037e039815302ee046c03f80df11d1054e8bc94cf0961054612c800f01160ff43de83d507a20504082813d231245f415a81a1230d05067ee8fe11fb612c426c88e911ae0b1c21982f0820b003c04583fd0f7a0f5442587c1121e227c0a0810502e2054c822900b076e05448204105a132424c84a87110d8212c426c88e911ae0b2408282a305524d7a0a9c08b07fa1ef41ea817110961f04487889f02a63d947b48f3514c205420a9c1710f7a0f543dc88150f8222e40a981a12302106c86f415382a645fc027860302d9054e1178dd107e643720a0d1831ed6411c84d81710836438205dc50b15d607e40a08462811705a40078185011608941e987c1111a054c0fd81ff1e2640d47fd903b01763e0a0ffc7bd10ce0cf4a7d8d77115208b42358fa31ab633ec86a41fb80ea05220a9c2250f822234848917522d240f47b081531fb202ee8f280bb0889054e84882d702e24f1425290d6811705a411287bd001e061443387b10f8207ec0ff815304060cf404594fb1aee356c1738fa2840740d41738f8281170cf4439808a82a7458c8b681531fa5022e3e0889f111a022c173833f1fad022e3e0889f1fa2459c7ac82dd01164cb20ffc7bd07a6219c00087f50f82227c45c81ff040640d4804903b071e40da101d419067a0d5c6bb823120b907fe1e987c1113e22340c68171057a423c19f908a83f71f0444f888d22ea45a419f916e830b003c0ad8169001e089436087c1030a07ec8b181ff016d07ee44f88b908b6227c44681fb194a06848b241fb83423f520c2c3d3030a07ec7b041858f7a219c00087f50f82243c45c8203075653ec209872d0309080e1e9820328320cf41ab82312116068413bc22f211908c60b88025009e0314869822f8bfe4fda101c2911ff507ee848903d02e2068486b84a522e505a60fd816905f507ee007815b001e0bec00980111e3e33a478b8f1904060fb477c83e302e23c3416281a11e3506de3de884b0f82243c1d485ff070e30a2087c3a9153103d62ff82e8808b37dca6487870d7d003e007804503f6008e2d8915d07fa09643e087bd1172227c41c8247092e0734117823103aa3f3c17a810f29ca1f6c23e80f5004606dc36f424788b6456a0fdc00f008a0ff43de83d503f607341e881d51fc107ee007804507fa06261e881d50b623f7c21e8fdc808b09dc022402d805a045c0c4404583ca089402285b11eba10f47ad4045844a0c3413f85b104b2060415b871b07a610f40fd8fd3008a091a15bd1711faa45ac51884eb056d0c36268858d089505a60b483e484ef079411ec3650b620bec0098f1b1e320ea41f692fb07e20f8c78681711df1089600980111e2507ee3e088b90756315c301856f295505f61ae831e817b0b24691400f801e0ff405e8f571ec60f44780817d0a9a11cc3ce92b31eca4a8c2598aee82fb1edc7b2827703023da205ec00f07fa) (q (ReplayFast.packedGroup 6 0x1fe01f809100fe07fca5982431f2506b6390807f035a00fc1448b51007e09b420182f7057622520d6c03f0f9639cc14483a11fa23c0c0088fdb0516017203fc03f0512094401f87cb2a4e09ac1d0825305520aec20c8b5d050a09bc1d882c90006001412a8331072a0a4403f820307fa34940d642038f6a1ee48d191d10546080c7e742918fe62bcc3ae4251807e1b041608675059a0942135c2eb06d609aa145c33d1f0d07fe01f80ed1e0e0a2c0488e79046a3e6a0b4c1691f8e03547e481b91f0207fc736801303fa05a47e380d51f923f140c082231f9507f60c4816903fe07f20b4c0d500ee010c0a4829f02d101de03b814883ff03547e48a71027e3f1a0fece6d1f8e03547e48f810aee004c06a81a91f9106260c4800f1f9a1f2c73d81fd00263e2a0fec189001e3f3421f802f1fd202447ce831301723fca0c4c1ff1fe607f47f4800d1f16006c0c4848b03423fd20ffc00d1f16006c1c1818883fb06240068f8b003616c421e8ff283133fbc0c48ff314e239ec6b68f091f161b0c26187c51f5e4784425801302b63fd40ff8fd900062e647f181fd1f9908760a48003087d07fe0f284c31c060efc29d81fe831315340c440d581aa046c7e18fa11f020eac094800d1f820bec00982911a4903567c082951cda08747c8801300021fd47e0871f054200343ce808301aa3f32150c01305f63f0a10ecfc11f8638cc14a8e6d075216247e68f81067a087214ac2951666003214ac79d12750a4614d8e6c85171f2c01f427f887e00fa13bc393072e09520b0c11702c109c669b80830c7a111a12ec1ed220103e60fc8b2f25d5026663c9399013220fa06dc00f06ba003418b832a8143014487b4025801e00d401281a1221500960078035092e17fc012920709b206040079017006a0034887945d19de4ee4020835720d6048c07c874f17fd009680b8035092e16442cb906b0142036c88780250aee113c94540db82be1dac23b8cc8804b00348358025202e443c1a8945d0aee0cf4020943f189a0c2420f40a1a02e0034050910f28ba124424680db008102862448cc901421e542174243845e0f22112c22520f908be8df91f308b5089614f8225029241fa112cae91d2e16c4840843d00263fe20ffc4af26fe12b20d8d45f22a105ae2d8816b2299028638d938501421dac6e241018c0a0eaca1b91bf0945029e11b801b0a0501b6080806d0c0a0eb4053402980c20e2c0148225049e08bc030821f036210f47f081cd1fb900a6030802916460894127822f044a018422681b1022607fa117c22500c216c4821801b045e087c7ef422f83aa0182112c00f00c200340f68b41222d084600685b1168244a2105cb41001908161b48f8683c31364360821119d623a20cbc7c1111a1c44a018e4708d609cc22994d114e501860f0800f00c2065a0f0c00f00c200347c2801b03c21b0c0d88fe102be056a0f0c00f00c200347c2801b1fba07847ef85ff184e1aac9b881811fc50786007800d1f0a006c0f0871d001e00340d881231fc1078600783ce832f0034092c243043d021e24893a480c304940308087090d04960cb8125207e45dc067813f1dc504960cb812500c2021c00781e1040a082c1d983068417003c0c6811d040a002437087b923e21ed444c88130f7a212c09d8c57208215dc112420587f2006c09f904083c3065c0928061001e010408b82050d5607841054205803608bc8204197824a021c8bc917f2086006c245836f230906461d9813f055504960308087090e003c88a800f2226406488881d7019e34241678ebc814f029c0e3819d16922054154889b02490186043819100c245e40cb818f1dc609e426484c31ec62bac596917a832f003c0cb9177027e3b8c13c8c290f7a136441c81b104ba521c8bd4061801e065c030818f15b2081403a82ac840b46147738279165a13247b34061801e065c03082050d56082c00381b12302003c12c87c1036222e482291891ed24d5409f80c9051e164424680db21bd082e3e081b11172460414a9354840b003c0cb81b1230901861b786ab0dc208940078197040a0c2403042058d56060477580cf208d07863708181044a075c84d419787f205fc1274191810e003c88a9111006a06440c78ce703f20fe40aa85ed085241b20c8c00f010e44540079113203244446e18dc703ae41b40038f3f002e06a461485750ae215dc27084db032d054661487c10f7a136444f884b02a20c0a0bbc00f0081013e2ff804e82ab009405d40858206046408d8005001207e42858aeb0aba182c25e8084827718141d68c25187e067c26c82c903d6342a051c00f0246014a043c08708e61c7c0f0810300fa003c1fc827105aa014c2208204810f028c2798589256611240bb81550c86021a051c1a10146135469e813b0346392a09dc00f07f2028c0c884d5089615bc02981b123123ba410590448147003c02980a30346010409d836084e3003c17780528277003c09d80528147003c02982330d56460c051917c840b06c47b441739c6616d40b98d7113f6081499e42698e561cb455f40ab80e21314a758cc30155091e362850b04d108f61d5860323e2124a118c603102e47cc1be819c845f075c7fe422587360b7a04ac5910129003e076800e84370d24217420d802e4c72042c0851a75028e245918880cf124414d94071c36) (ReplayFast.packedGroup 6 0xc5484f8fff03a242220a0c141007a03a401a821103c206ac852823521160b541d491dd08821aac1ab8f2b1a5e429c2c3871b0ed6086a0d5c141007a07840748035049e423c0d58ffa849f0504074803507520d6409483452005078683d8029210d05060768005028103a600280e901da050621f800f042209b483d90791e460f24121881703c2105c9e6410583420142074c105030203a2082c1051e421aac0c08f2e820b08440d08181020a093c8388ff720e6050483b424f80321b0410886ab214e09d40db9090820b42548368ffd049e425c082909a84d3014483442638b621534a12803d211108460048263090d07f62a6818483c3416c08d908083a700140e0c43f007906a62438234830b2704028417b890e01020a1c17b028603b487d8015228e132411a85870ade06a20bdc0ed027243ea0a1c6791d9904e60e281b0808f004c00087d1253a1fec2bd85790ade1aac1348047027243ea023c2690d5615ec2bc85770ade004c00087d1253a1fec0b78033027a050c101844908962b8c23586d3173e4d3c023859904e623b412a88770daa2d320a1c1a1002600043e88d6710964a743fd80d90892112c571846b0daa2f7c0f091348273004c0b78033027a11242258ae31a5e134436a86d3151e11ac143817b008e19244768b4c826f003c0309104825b009c01f40f38422447205fc0bf07e9037e0de818480cb1c7c0e280df016e4d7c1c8839500c9037e1a783d90536409c076902507ea0bea05fc013002e395a040c027087d002e24b81c50016020406381fc810316c489d80812282138c89782db096e02fc0768f4d166603cc76540c7966605ca040d12f001604b425981c50d8202040b890c105f20b4a040c12d09aa3d340e285b1227607f4813828105cd002e89780c7001616c489d81c5204e359c8f08ecb1e9a05fc14981fc8017409c00580170101002e063907b001615bc38f80828017212c0e281590b6244ec005808181da3d32005c0010fea1f443da88130f82227c6f18de5082e43040058ecb15c6037c55f829105520e941de83310682074c151825504e64d3c0e0846f08da0c04040930710fd031e08d90c1204e04dc3e087b5113e204c8d180c7082e3d3209bc013002e3b2c5a28f4c823f409c01e903e8213006c57740f18052456a073c2350052458a06ad029067244ea02ac01b002a3a0a005c0170f6246943da889901ce165c06a848b22a601540058e1a81ab068c65280d481cf005c3da889901ce068c06a861b1946047a073c0170f6246946cb846922a6015422a400b8922005c3da88990966186c0b4801d00e6068c00087f50fba11242b7800b01e2244c1548257066204e45cf8597028636e489f4055802e039c8a387b5113211ac22384b3093a127c30d84d9089e17b40b4805516663b4202ac07300f600cc0b7805503d604dc56d40e7802e2ba4768816f253a00043fd87d10fba2b8c15480e7008e328c48940e781e203cc0b4810900e6323c288859101ce07ac02a429182de536c94e428b8f7a4be489a4285a80e3b420e3c1c702b109de014913a838f1aac10141b983ca06e411a41b18d56056209ac1c710a231fc09a417b84ee49320acc15922060a140ac910301da3d54008913905f6450a0acc1591daa005489c83a3228505660ac80190cf23d520acc17b046a10440ac915702f608d40e6914b00c645520bdc13f22aa05640d0915682b30a7c8a58159046a05ec2698f5482f70a7c8a58159046a44e40d89103062208840b441598362440c1458ed5002a0a7c8a5817b052245545af815902d10a7e0d89103053e005476a828b852245540bd82cf0516386a14fc17b052245541d7806304690a460d8910305223d5400c85b1229610442458234852316c48a581b12206104411a84e30cf23b5400a84b082f7432c1489085053e161c6ed856f08d611f48a5926102f6455214fd1390362440c7aa82af22860ea419d92d8852b10f411a4291a196450c08b81b122720ea41488169220644e40038f55067610ea148d139075206c48819477109247449d790308517130c11a428596663b520d8c1b102d20a148aa85b12296104411a84e305163b5416c9030851744e420882350b62452c0d190cb071e0eb4302889b102a40c48fb806d1ea90a1689c8285046a090c8a14285836207ec0b441b183624554142841104690a162d8914b09de40c42588013002e3b540c98f54836302c489c8b331daa0a140d89449075a08b48654285802640c211ac26d21fa316c13690fd046a44ca136c0ed04da44ca11ac235109644f4142812f1ea108d61428f51046a308c76742858516453411a8ecf01da43f400a85870ade376c235913d050a0e2c8a28181229e44cc93083f720fe001c0b44285862a0a12145c5890b0d0a1689e9145046a3b3c8158013050a376c26a858708d64acc2b7914d24c252045c49132850b03b487e4235a26619e411a8b3321f908d67a8913d046a0ea421d426da27a3d4459983651d9d09ae14d932284cb1ee43fd8db9236a04e2128c76b0eb6101c6644235880a44f2101c03521f507fe144825480ff01fc0c4803f013f35fc144809f06d6099203fc07f035b02e401f407f835a025c01f80ed087e02440018a0103fe01fc7ef81d71f2907fe7828e751fd608d47cc407f807e0a2412a833126b20aa403f8b0f1fa9)))) (q (q (ReplayFast.packedGroup 6 0x243c0cf819d0f021dfc0f781f1118e032c40c408b966602fa032c08b00ca042e17d902480cb02fc03294cc811701840458c1d0469022e1d5860509c630f43dd8145071901b6082805d01d2046c2d8810b0116014c75c800d215e018409e83ab00da08d412381f91a2e3cea036c3ab001a18144268f3b00da43da045c103023210441368133002e051c1d381c502b20cf45fc83cb25b2218c48791a3054e0bf42e786050562136c04541478266005c0768f4a827703b405f413382321ef497c813196663b2208cc11b16663aa2085c10500ba07140ac833d038a056403085b1008f011c55f410580c2017407481030236074c81390c121f20414765801301da3d3420e81c906620a4412b856f05524bdc1064105a25e041408d90c1280e0aa41724105a04e005c0c98f4c820716c40028103227610fc88841038b62001408194a72051040e2d8810521f6046c2d890c3020644c2082c005087e16c4082805282070e9c97c93231ace0a6c76640ef83ba3b62074c23701d2017408d8103092e01040778237007e00f402e85b1016e40d4a9581c52456413c74487f100da3c5a081c0e9046e00fc01e805d0b6202dc085904881df017411b803d0b62040481f40e981d2040481340e980ba046c07480b7200d03a607480b7204903a602e83a701d203bc053834281df03bc11a8119020605a208cc0ef046a0e9c0308e15023252bca28411980360574362902e81df0e9c03080ef02d2139458a40ef82362e2400d80151a7a36f474140e980ba0e9c2d881292051021e1248c9880bb0174043911501d2410a043c0ef00c2021c08c905528de40e208cc08700ba018409e811d26621aac82b86e10861021e04380ef80ba061481680e901b101760c2800f205a017489f404d8e36018409e804c80bb01740778357017903be002843f00ba018409e8347226a026c768801328e501764e08159067a44d402e8b0f00260aa41424087816e021c030835d0176003c895941910c24664066826104be0b24139812317521d1c35f408780c20d7400780b70176045c1978861233203bc761825f04e6021a077c0b7001e07b4079806102de0d74197886124e2051c0f5800f019a0034002800923ba0b2401d859101de332437a815e822f0ea488540bb801e053a05bc0e9020202ec08b81c50672046c2d8823700c2046401f871f1ab6084402080b7065a219c3fe881702620c2c69e85871b7a15bc35595051de504c619c834b23ee1814a5b4119a186050c898834b1e9d045e0e28237007a06c2080c0e90036071408081170422070a08bc1c503420bba080c1c50b622a4a074c0e900360c548bc836f230a121c245917e81d302ec19c801b01d102f618a8061027a02f2074c061046e014418a813d0d5605646dc8357017b1c6c3b5834901c61d6a034c00509224bac1b9806881770ce400d941b00c303a408c8487017603a408b811900c202f40078041203e448c006910b0262040400b837b1e890406007800d01d200243e081008263003c00680e9023202ec80f80091d860a746c281018f6a227c40991a3027502f60d580e9023202ec03080d9284a06ac074811901764f3408b90c7227e0a2c0098ed1035602ec0748119227e045c86383a704d501860748117046e010403080bb03564f3400d80e90232102c89f4061817603a408c80bd020201848ae4101817603a408b8119046e0104098840d0c0a0eac355905702be1dac08084a309661ef470d80d2826302ec0748117023208dc020905100362e248b540bd903603a205dc0e9103604c405e80bb0356086c11a9025059e0ccc764413182ee02f405d821b01f204c48ad8337206504c605d8177043603e405e8131206e0eac19c8603094a47d41158f5a826302ec0bb821b01f202f41d982cf03ed03e60079109004a441205ec17b017606aca2340bb81d2046405e82370176121c09980e8817702f40bb80bb0356086c11a80f9074e47241ac40f982ee02ec0d5821b046a02f419b9026817b086c0bb80bb035603a408b8235017a03e4860902702620ccc7654131835605dc05d812b827e08d207cc177017606ac1218234817b02ec0d58235291a43e480a83a70c0203e41d940bb81d20464014817b074e064405e80bb001e547c07c83b3040e1ee40e8912681f303e40958131033a499c2a940f9865a08c443340bb8232003c0c88035001a045c00286c519ce02ec0af80f8817b003c0bd8191017a086c80e40bd81d205ec05e800f032200d401483a70c0236840c09022817b003c0c88035001a00a41d38119065a219c43191bf23e6468c8db82a7017a40720c8c34d005105ee00780e9022e04640bd4177847a003c10d81e102ee06ac13b824f20360644824424f801e119488d8601001e014c1d3828d0302038211ec21b03c206ac13b8177074e4514814860125f60a3419c90fa843703a408c848682ef03a408c817683c303a408c81e102ef121c0748117035605dc86141e181d20464243916303c2064488341e18356003c89841d18e3608f20d5c0e9023206120a0d069007a03fa074c14101d2089410881ab09aa03b402885b1038a046c1a8804115fe42740708d5b06a631aa0d5c14101d2089410881ab046e01442d8811b0082098c84e8fff051e3ca20d5c14101d20894002843f02f20142074c25903c203a400780eb0282) (q (ReplayFast.packedGroup 6 0x174139826f06ae090404b81271b7101760e282370b62038402380d700ba03940e285b1012e049c18582af049a20bc915822680bb16c403e4047882216c4023808700ba022c87d80ff0b62040c5998ecc820716c41b28f4e81ff011c2d8805d011603b487d408b80ba022c2d88237038a071a045c05d030206c202ec087008e026c1ae808b01fe51cc2d880150036017408140ff8116003c02385b1001a02f4032808728f6026a045c09b06ba021c0239473001e16c40cd4087808e16c489885b1001e441c03ec6ab038a45a2023c07d0116046402380870261022e09c8087813601f40e280f90d56022c8e2810c80fb026c03e800f03060d741d4808728e501f60d081c502b201f407f8b33027503fe355803480fb1aac17d8034808f071407f809b0b6201f40078159020e409419e8046820f026c07f807d05f6004c008800f01da3c4203ec07d02b21aac0c1407d824203e401a835d00fa4a241d482c910ce32648df810681ff026c026823506ba071407f82790d5619ec82940ffa24e4074009941c813703fc208809b009a41c435581c5214d026e07f84112116026c099803c81ff03fc0078115026a04f407683df05f504f659980fe826b045407f81338512349208ac0ff0136125c00790790b621f2c144843f01da073c74c80271e4a11ac4fe801117bd03fe04d8497007a03fc08c81c5064503fe04d80ff0126060a07fcff7016b0ea405a8342813716c4844854d0136089400780ff1ffe116416a83048137153412c809b028216c408a409b8b6204cc7cb80270f96026c74e8f2900221ef42d881331f2e009c844884b10ce33b2099c0b10b62071485081ad0a9a089400786ab01fd0476035800c823716c413b9158823316c487b80f9220d037627280dc822b1aac0e290a08223003c558832c8217130c0da406b8d560622033c06700d500160028270820b00141324103800a0812080c005058503a6002816281cb001410940e3800a0c2206ec00503d1036e002836281ab001408a4007800a001a041c0050105034e002818e81a300140c340cb800a38b205ec00502fd02ee0028174813700140ab40858d5605640e284c91ea501f65e4802880d3034c14e406585560442030c71b04a101765688028809b003c136403981620032012c00500e60c62004c05121f5001602e8069004a15340d48025027e001403e806900ba009403280851d71001602e8069004a1534030803900ba01a4002819920520174034800902b20194012854d00c2004c0b7857701ba1fd445792b903510026002819900d2017404d8009017640a4030816f002600942a6813d068e0474002819900ba013405e859101c6312441d83550cd60d5c1b8948507f620040df87d10fea04d457140bb804a1534030809b00d2017401cc59700724d540d4400980fa00140cc806900ba009403090fb040600e4004409b80fa00140cc806900ba018409e809b21f6080c0068eb90012124445c81bb19e6405204dc06900ba00940328061027a0d1c04d8211046a02161218ec880130184012859700d20174004843726aa15542b782350bda112c5478219278d01f60308025010a165c03e806900ba1534243823526aa00e409f8ec8810b01f4002819900d20174898407d80d20174012854d090e08d4002819900ca01f42ff83a901aa0a3203ec06900ba00942a68487046a075c030406980ca0094065806100fa0ddc002819906ba02140d3801b067219ec433827304f21ff403494731db1021603280250196018403e8377000a0664007854d010a3afc24880ba810b003c002819900ca0094065806100fa0ddc1ae801328e6441a03ec0cb004a1534030813d023a01941ae800f00fa165c04280d108aa4814444862124464744a5a8d1b02960cac19783eb06fe1cc412083bd0396354c13d407d804a1534030800503320194007901b090e01f42488e89055610b2065c0250a9a11ac05dc48700f902de00681f900a501f6012854d00c204f408e84490ade0214002819900ca0d74007807d2092446c0d3801b0672219c6aa87fd1dda2ec4034408580ca01841ae8025000a165c21b8c67116222e426c9271233221a40a68261061e036a03ec447096611242b7835b004901960128061000a01940078029220a40cc0cc801b06264562032c02500c201748978005033209dc03e8ecb0072019487c80150f82223404e407d80ba019487c912f000a066413b807d0cf23d3203ec06103660092032c05d00ca2ccc765406580ba44bc002819904ee009403080e5204d01760fe802580ca0094014805d0b6204dc0809032804b0194007805d0b6202dc029800d010a02dc03e8065001e01742d89107004a442205bc07d00ba1aac05b808b838a40f203ec07d00ca0c74030407d80ba046c032800f00fa022c802806106ba0e9c64a82c910ce218c8df91a31b620aa4032800f001a01742d88053010a33fc80e408b80ca01841ae808b0176032c193886110c646648d1825f047636c2065c35d048a08fc6d8919b04bd02ee030835d1be20db411c91a68117019403e800f00ba046c030804128de2b44a2a80851ef901f605b805d01760192036c1c51dc10196032800500ba03a40e0810280cb041402e80e9020601b49c9901500ca40bc03e806504da032c045810a819718141d5806100f6409497c83cb102e) (ReplayFast.packedGroup 6 0x14400a8019006e00b400dc00500361aac168401b800a08dc028803d22ba0ce400a8019006e45ac0fa80090f821aac4468db922e60d5c0c0876b0e3645c4979875a8033376c00d86ab0b0e15bc6ed846b0032001c01584c900f612ac012402b800a45cc9309090804b15bc21781810ed61c6c1a48357004a4984845908f2572480c0ed4025800a08dc028801501b645ac8b8827903b6483c12f4019800a13246ed802b08d6006400284c90b0e15bc6ed846b00560094248844d046e014405d80310bbe077c255828704120804037918f0b2206040f9806101d100ae24881f6804b00940278b0a804b001400ccfd501ee45aa00ac6ab02b2006401f8043004a00ac03980e31d92005402a807d046901562ff8113001210a4019c17120f1009600c803f008602c40128ec9002a00b411a843d070a0022016c1e50065009609f822d04690066021801900aa08d4574802502d201943558159005a06041d48359084e48ac7694065803201545748ecb002a0a5402140258032009401f405583ca0062021c005008500fe002803f008708dc89a8019227e05ac0e69153044213240b483111ea500fe11b803f0086010485f84c9098600647988821025e079c7544043869a010c7a5805b2049010e2c3856f204a0ce45ad403fa25e430400c860307163d3415990268067018c004402d8bfe08d200dc47d00110066004802d006608d400c801b00c500668138009005a00cc11a84c901263c4400c8062806708d4019807b010900ce0028033227d00b60168005227e024c8164033800a10e2016c02d0066029c1d14033805a0024019802b017a01541d1802c8067085c24b8237002a006c125804100de3a0c06a80fd1ff100b611b8009023e006c3e0889f04b605448a04009800a00b4028803322620024814809304ed00ce002803f005a00cc8838043223a00a40cd81b700a5010e01f802d0086446a01fc033007e0194170802880cb019400291650bfe00cc01f801906bd01960219162806700140389165006617fc0329035003629ec2c34071800a01c4032803300520ea403b8129209501de1d4822f06b10196038802d220e003401480bd000e0194a3d906e806700cc038c005005a01440a14033800a00cc01680510086446c776916301ce0ca413c821f1fca0ea417f8007213900fe0028f59005a01447a780291e820ea40948f16805b01c40168f63001e3d3c099803e805b00b401f807904ed00b603c802d001e01dc11a40798f9601e40418005005a45dc8bc80110705020e03c801105f600fa03cc005007e00b47768ee304863bba03bc005007e003c121914680e3003ca6b8142807f003c898803f000a45648b2800f226245a481a833d0aee025c0488ed9157e4222016c21d001e00b403b90c280d71efc02e402d805a01ac10e827680d7003c10e9130805b003c01691310196125c019802d1db23f440a9800522ca003c898809128a64222016c497006607ec1d3818d264600b406f8071098a47f405580a9035e0afc9584009800a0022021c00f00d601e40218ad900a5010e01483a9008501f6701845d02162b2a021c6ab14ca13240218f7280f3003c0068029024a0ea43618a6504523c0a035c00f05c6441a019c033012e01e4069806b01c6039c8b1804d0082446c1a58339209101e604b8067001a386c2619163046a04947f2406d81c60cd2035cf6d017a3bb2023c0d1046500fe002809f00a100f60029038806f003c0d2403580524502015c0d702d1004e07c82348017003c01a8f5b22da09f476d4005807a00fc009800b000a00a2005c01300160714a63800583420012009c00b038a16c462e85b1038a002c11b803d0026046c07083a90b62071421d86ab0cf23dca009c03d00160714009802b0362071401b812500d500de2d88c5c8057004c01e800b046e071409c8037024a07dc06e84110595004e01e81c5001600ac00981b0807f04e4005403d801608dc0e285b101ae00f4059803f1525002e005807d02f2002c0238091007d011e00585b101724442005c5b10016011c0368b3321f501b6023800f02f1011e0058b330305002e2d884110016046c02390fb226240a40a183a9037a00b2023c5b1038a046c007811920364484032810e80171c7c023823500da002c87c406d82460012023c5b10145004e01494c6800b004c002802b882205cc01f4013802600ac01bc1c5023900ae0098035000a00ac35581c5024a08540364005806e124433c80470e3e03040024047807e03545388078806f004c01a80bd006e071470d81a301a612cc02083a714ca1aac78f81091eed00de0098035017a07140d180d3034a471438580408057004c01a802b0271004e599800f005600dc7649137008e004c208804c802705a410780132049011e007803f000e12d47a582350022122a01bc02b001e2b041e483a911161f9c9918299008e05a43de8083002640bc27782db006d020e1d4803f1da613bc16d8c4f01862f242c8818b02c9011e01f84b5018d00ae01f802b038100fe023803f00fb02e401e405d8cfa33ac9ac403f807e01f42d8805d01da3d6202ec047026600fe03e805d008e16c401f80e51e8101f602e8047013616c403e9107038a45a481a833d0e3e020c3e580ee80fb017402385b1075204cc0f1812d07ce3afa02ec047046e04b406b85b101ca))) (q (ReplayFast.packedGroup 5 0xa40f6800d03b22ba440d8b41008e03ac0578ba52835004e00280510f96006c000800500a203b4009870f00320174004802309020f8a00cc001000a004c0358050802700140288081000a014407d800500a2019c00c8013003601fc004820f0f721ec43fd87d3003a0c4c0319094803b00140288ee72086425c571836706d6106200dc0050122014200cc013000a01441b3836b07fa0a2415c401380260014076805080270014000801300a200241ab801904a6095415483312a5e0cac43388632346006c6dc800500a2095419883570656219c8f98861234a02741298059012e2b9c1f1401b800200140288253055235fc03f8293246a1ef40118021050602648c6849521e10066133827e80270014028801307120d3c14483d8802700140ff80508023065c895400b801e08ca001c16110460d5c3a680948003001400580131dba0004885800f226a10fc001802f004e03b40a480091faa3d748b58011041d004e002800b0002442c00787cb2269002e00280190002007c0058009003602840b48b3301da1edc7648f4b002600441d983130039006e00280090002003c09b80f9001a02b480b80d3016e339c75d85ed02aa05f4835400b80020094007801b001500960ea8168803f000401c800f0162019c76480ed1e9606e4008800900c6083c136401d806642fa00dc00103d9006600280510512287c004843f004e000c04880191f260e140a4908a80330014028828904a60aa450f8009087e009c00180970b2e22cc8d087df096601fc8d680c501da46b404681491eb5002e105910c8003001400d823700a2005400c8037004a002c0008ae901c6007400480410f820c4c3de87b91172219c40a83b301e204048454001800a009411b8051002a006c00c80370d56007c00480011db63b8411181811dbd0006002801f0012002c058823700a2005400c803700361ed444c87b9121647c43d89199234a00043e880a504f2213c12f82c907de0d5c01585ff18524ae49aa82970446075c27084db011e164c3148883009601243c0877d06f20c043d083c2805700140058025046e014400a801b00323d6c81b80f100b60c840208b092115007e002823700a2005400c80370036002c35580250226007a005c005004a08dc02880150036006401b800b001210f4355801f83b245ba005c005003208dc0288015003600dc3e0888d1172002c975809d0ade2c2c93585910bfe0014012823700a2005400c8037206e03c48458339003e0412005c005003608dc0288015003200dc01286ab00163f4c08e822303023f5a005c005004a006c11b8051002a006401b82170112002a012c005046e) (q (ReplayFast.packedGroup 4 0x1c02682430011002e5998002801300140018013000e01340078ecb019e409a002c0050006003c009800901da3d4a004c0050002004c001800f16663b441b2913e800f0794001800701a6019a003c00502da000400380090006003c00981fb02d2065405f82fb0002000c0078013006a3d3402b8eca800f03b4001c005001a004c00180d904ba2d04004800b000e059c13481d70469002e002800d0026000c12e8b410012036480a8f3b002e002c3e08011046a01d40aa86c5151a09a2008c0050002004c001825d01b2405400b81508017004c069812a8007000400281ed0052000c066901f01e6045c0058f45002e2a64008400b800a00040018029001a02f4003806928f641ca001c00d000602f400380d10012014c0b3800b03ae3a540678ff6801700040148ec120e20d742cb803b10c24a22001c001001a000c07180d325d60104036856f203a12147a1400380320024029801300161ef441c800302be1c6c3b580c908d62e7c2c8875b19920d5c376805f04bd000e00080290032002c3dc80530006408c07a815b2039000e002800100520064004800b0f7a219c3d88053001a006c00e815500062a640a89126800700040298009005200341d58041008a000a00ec00100520ea4088401b800200a41ae941b0b2e38a440540198002) (ReplayFast.packedGroup 1 0xa000405a8002800b00140148000800b004c00a80038002002c00280030026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40866 : (runProg 6 (evenMask 217) (s40866,get4 s40866 0) p40866).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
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
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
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
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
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
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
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
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 24] [63] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 36] [15] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 36] [15] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6479 := (m.poolC false [20, 54] [63] 0 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6601 := (m.poolC false [36, 40] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h61 h66 h74 h85 h89 h98 h116 h118 h123 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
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
  have u115 := (R u123 (R u116 (R u113 Z2603 113) 116) 123)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have u59 := (R u123 Z2999 123)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s40866 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33),Z3422,(R Z7180 u74 74),(R (R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17) u33 33)⟩,⟨Z748,Z4490,Z748,Z748⟩,⟨(R u96 Z1602 96),Z5312,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2313,(R Z6459 u85 85),Z2313,Z2313⟩⟩,⟨⟨Z262,Z3620,Z7325,Z262⟩,⟨(R Z1015 u52 52),Z4757,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u116 Z1850 116),Z5785,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u48 Z2469 48),(R Z6750 u74 74),(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z380,Z3863,Z7497,Z380⟩,⟨(R u32 Z1209 32),Z4920,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2014,Z6065,Z2014,Z2014⟩,⟨(R Z2836 u115 115),(R Z6890 u89 89),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z601,Z4178,(R Z7708 u89 89),Z601⟩,⟨(R u32 Z1426 32),Z5137,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u98 Z2164 98),(R Z6245 u85 85),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R u61 (R (R Z3131 u53 53) u57 57) 61),(R Z7040 u74 74),(R u61 (R (R Z3131 u53 53) u57 57) 61),(R u61 (R (R Z3131 u53 53) u57 57) 61)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3456,(R Z7211 u74 74),(R u65 Z117 65)⟩,⟨Z777,Z4562,Z777,Z777⟩,⟨(R u96 Z1643 96),Z5484,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2349 48),(R Z6501 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩⟩,⟨⟨Z288,Z3672,Z7367,Z288⟩,⟨(R (R Z1064 u17 17) u53 53),Z4776,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5865,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2487 112),Z6772,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z471,Z3881,Z7536,Z471⟩,⟨(R u96 Z1245 96),Z4938,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2030,Z6111,Z2030,Z2030⟩,⟨Z2946,Z6918,Z2946,Z2946⟩⟩,⟨⟨Z645,Z4274,Z645,Z645⟩,⟨(R u61 Z1476 61),Z5194,(R u61 Z1476 61),(R u61 Z1476 61)⟩,⟨(R u123 Z2218 123),Z6298,(R u123 Z2218 123),(R u123 Z2218 123)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7069,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z160,Z3514,(R (R Z7240 u74 74) u89 89),Z160⟩,⟨(R u50 Z898 50),Z4658,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u98 Z1749 98),Z5565,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2387 112),Z6616,(R u112 Z2387 112),(R u112 Z2387 112)⟩⟩,⟨⟨(R Z325 u3 3),Z3716,(R Z7412 u89 89),(R Z325 u3 3)⟩,⟨(R u118 Z1139 118),Z4817,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u98 Z1955 98),Z5966,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6798,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z519,Z4022,(R Z7584 u89 89),Z519⟩,⟨Z1323,Z5002,Z1323,Z1323⟩,⟨(R u112 Z2070 112),Z6156,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2996 u114 114),Z6950,(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z668,Z4358,Z668,Z668⟩,⟨(R u32 Z1522 32),Z5237,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2242,(R Z6353 u85 85),Z2242,Z2242⟩,⟨Z3327,(R Z7095 u85 85),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z187,Z3555,Z7298,Z187⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4734,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1812 u97 97) u115 115),Z5706,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2429 112),Z6724,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z345,Z3820,(R Z7441 u89 89),Z345⟩,⟨Z1173,Z4884,Z1173,Z1173⟩,⟨Z1988,Z6020,Z1988,Z1988⟩,⟨Z2787,(R Z6826 u85 85),Z2787,Z2787⟩⟩,⟨⟨Z559,Z4102,(R (R Z7640 u85 85) u89 89),Z559⟩,⟨Z1381,Z5065,Z1381,Z1381⟩,⟨Z2121,(R Z6197 u74 74),Z2121,Z2121⟩,⟨Z3052,(R Z6979 u85 85),Z3052,Z3052⟩⟩,⟨⟨(R Z718 u74 74),Z4422,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R u96 Z1560 96),Z5277,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2280 112),(R Z6404 u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3384,(R Z7124 u89 89),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3432,(R (R Z7190 u74 74) u85 85),(R u65 Z28 65)⟩,⟨Z763,Z4510,Z763,Z763⟩,⟨(R u96 Z1606 96),Z5368,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2330,(R Z6464 u85 85),Z2330,Z2330⟩⟩,⟨⟨(R Z268 u5 5),Z3647,(R Z7334 u85 85),(R Z268 u5 5)⟩,⟨(R u116 Z1019 116),Z4761,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u116 (R u98 Z1856 98) 116),Z5813,(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨(R u112 Z2474 112),(R Z6755 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z389,Z3869,(R Z7504 u85 85),Z389⟩,⟨(R u32 Z1216 32),Z4924,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2018,Z6072,Z2018,Z2018⟩,⟨(R (R Z2861 u52 52) u54 54),Z6898,(R (R Z2861 u52 52) u54 54),(R (R Z2861 u52 52) u54 54)⟩⟩,⟨⟨Z616,Z4198,(R Z7727 u89 89),Z616⟩,⟨(R u96 Z1440 96),Z5145,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u98 Z2170 98),(R Z6252 u89 89),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R Z3184 u54 54),(R Z7045 u74 74),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3464,(R Z7218 u74 74),(R u65 Z127 65)⟩,⟨(R u48 (R u32 Z797 32) 48),Z4586,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1647 96),Z5508,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2359 48),(R Z6520 u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩⟩,⟨⟨(R Z295 u66 66),Z3683,Z7379,(R Z295 u66 66)⟩,⟨Z1095,Z4782,Z1095,Z1095⟩,⟨(R Z1918 u97 97),Z5872,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115),Z6780,(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115)⟩⟩,⟨⟨Z475,Z3886,Z7548,Z475⟩,⟨(R (R Z1276 u17 17) u57 57),Z4958,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R u48 Z2039 48),(R Z6121 u85 85),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2962,Z6923,Z2962,Z2962⟩⟩,⟨⟨Z650,Z4294,Z650,Z650⟩,⟨(R u61 Z1484 61),Z5211,(R u61 Z1484 61),(R u61 Z1484 61)⟩,⟨(R u123 Z2225 123),(R Z6307 u89 89),(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7074,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3522,(R Z7257 u74 74),(R Z164 u3 3)⟩,⟨(R u50 Z902 50),Z4682,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5601,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨Z2401,Z6642,Z2401,Z2401⟩⟩,⟨⟨Z330,Z3724,Z7419,Z330⟩,⟨Z1148,Z4838,Z1148,Z1148⟩,⟨(R u118 Z1960 118),(R Z5982 u85 85),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 Z2764 118),(R Z6806 u85 85),(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4050,Z7601,(R (R Z534 u3 3) u9 9)⟩,⟨Z1351,Z5023,Z1351,Z1351⟩,⟨(R u112 Z2076 112),(R Z6172 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u123 Z3031 123),Z6956,(R u123 Z3031 123),(R u123 Z3031 123)⟩⟩,⟨⟨Z676,Z4374,Z676,Z676⟩,⟨(R u32 Z1532 32),Z5247,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2249 48),Z6365,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3335,Z7100,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3561,Z7307,(R Z191 u66 66)⟩,⟨Z979,Z4742,Z979,Z979⟩,⟨(R (R Z1817 u97 97) u115 115),Z5723,(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,⟨(R u112 Z2433 112),Z6733,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z349,Z3827,Z7458,Z349⟩,⟨Z1191,Z4903,Z1191,Z1191⟩,⟨Z1992,(R Z6035 u74 74),Z1992,Z1992⟩,⟨Z2807,(R Z6835 u89 89),Z2807,Z2807⟩⟩,⟨⟨Z563,Z4122,(R Z7657 u85 85),Z563⟩,⟨(R u123 Z1396 123),Z5070,(R u123 Z1396 123),(R u123 Z1396 123)⟩,⟨(R Z2133 u97 97),(R Z6201 u74 74),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R Z3078 u52 52),(R Z6988 u89 89),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R Z723 u74 74),Z4438,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u32 Z1574 32),Z5293,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2287 112),Z6414,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3392,Z7142,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3437,(R Z7198 u74 74),(R u1 Z36 1)⟩,⟨Z767,Z4526,Z767,Z767⟩,⟨(R u32 Z1630 32),Z5423,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2339,(R Z6478 u85 85),Z2339,Z2339⟩⟩,⟨⟨Z273,Z3656,(R Z7340 u85 85),Z273⟩,⟨(R u116 Z1024 116),Z4767,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u116 (R u98 Z1860 98) 116),Z5831,(R u116 (R u98 Z1860 98) 116),(R u116 (R u98 Z1860 98) 116)⟩,⟨(R u112 Z2478 112),(R Z6761 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z403,Z3873,(R Z7513 u89 89),Z403⟩,⟨(R u96 Z1229 96),Z4928,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2022,Z6088,Z2022,Z2022⟩,⟨(R u118 (R u116 Z2867 116) 118),(R Z6904 u74 74),(R u118 (R u116 Z2867 116) 118),(R u118 (R u116 Z2867 116) 118)⟩⟩,⟨⟨Z622,Z4214,Z622,Z622⟩,⟨(R u96 Z1450 96),Z5160,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2189,Z6265,Z2189,Z2189⟩,⟨Z3211,Z7055,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z139,Z3498,(R Z7224 u74 74),Z139⟩,⟨(R u112 (R u96 Z823 96) 112),Z4614,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1651 96),Z5534,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2363 48),Z6570,(R u48 Z2363 48),(R u48 Z2363 48)⟩⟩,⟨⟨Z300,Z3699,(R Z7399 u85 85),Z300⟩,⟨Z1103,Z4801,Z1103,Z1103⟩,⟨(R Z1923 u97 97),Z5895,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u116 Z2672 116),Z6785,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z479,Z3990,(R Z7569 u85 85),Z479⟩,⟨Z1307,Z4969,Z1307,Z1307⟩,⟨(R u48 Z2047 48),Z6134,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u50 Z2966 50),Z6933,(R u50 Z2966 50),(R u50 Z2966 50)⟩⟩,⟨⟨Z656,Z4314,Z656,Z656⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),Z5222,(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,⟨(R u123 Z2229 123),Z6318,(R u123 Z2229 123),(R u123 Z2229 123)⟩,⟨Z3319,Z7082,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z173,Z3531,(R Z7265 u74 74),Z173⟩,⟨(R Z931 u114 114),Z4698,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5649,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u48 Z2405 48),Z6715,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z334,Z3760,(R Z7426 u85 85),Z334⟩,⟨Z1159,Z4853,Z1159,Z1159⟩,⟨(R u118 (R u98 Z1967 98) 118),(R Z5988 u89 89),(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,⟨(R u118 Z2775 118),Z6811,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z541,Z4066,Z7609,Z541⟩,⟨(R (R Z1357 u74 74) u89 89),Z5056,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6178 u74 74),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u123 Z3038 123),Z6963,(R u123 Z3038 123),(R u123 Z3038 123)⟩⟩,⟨⟨Z681,Z4390,Z681,Z681⟩,⟨(R u96 Z1546 96),Z5259,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2259 48),Z6370,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3351,(R Z7109 u85 85),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3579,Z7312,(R u65 Z227 65)⟩,⟨(R Z988 u115 115),Z4749,(R Z988 u115 115),(R Z988 u115 115)⟩,⟨(R (R Z1839 u34 34) u52 52),Z5730,(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨(R u112 Z2437 112),(R Z6737 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨Z353,Z3831,Z7470,Z353⟩,⟨(R Z1195 u85 85),Z4910,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2001,Z6042,Z2001,Z2001⟩,⟨Z2822,Z6852,Z2822,Z2822⟩⟩,⟨⟨Z568,Z4142,(R Z7669 u85 85),Z568⟩,⟨(R Z1407 u89 89),Z5094,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2140,(R Z6218 u74 74),Z2140,Z2140⟩,⟨(R u123 (R u116 Z3087 116) 123),Z7005,(R u123 (R u116 Z3087 116) 123),(R u123 (R u116 Z3087 116) 123)⟩⟩,⟨⟨Z737,Z4454,Z737,Z737⟩,⟨(R u32 Z1578 32),Z5299,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u61 Z2303 61),Z6420,(R u61 Z2303 61),(R u61 Z2303 61)⟩,⟨Z3397,Z7154,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3451,(R (R Z7204 u74 74) u89 89),(R u1 Z41 1)⟩,⟨Z772,Z4542,Z772,Z772⟩,⟨(R u32 Z1637 32),Z5453,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R Z2345 u125 125),(R Z6482 u85 85),(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨Z281,Z3665,(R Z7349 u89 89),Z281⟩,⟨(R u116 Z1030 116),Z4771,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1873,Z5849,Z1873,Z1873⟩,⟨(R u112 Z2482 112),(R Z6767 u85 85),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u65 Z447 65),Z3877,(R Z7519 u89 89),(R u65 Z447 65)⟩,⟨(R u96 Z1238 96),Z4932,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2026,(R Z6104 u74 74),Z2026,Z2026⟩,⟨(R u118 (R u116 Z2879 116) 118),(R Z6909 u74 74),(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4254,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u96 Z1457 96),Z5185,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2207,Z6282,Z2207,Z2207⟩,⟨(R u123 Z3256 123),Z7060,(R u123 Z3256 123),(R u123 Z3256 123)⟩⟩⟩,⟨⟨⟨Z156,Z3505,(R (R Z7231 u74 74) u85 85),Z156⟩,⟨Z894,Z4638,Z894,Z894⟩,⟨(R u96 Z1655 96),Z5540,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2377 112),Z6588,(R u112 Z2377 112),(R u112 Z2377 112)⟩⟩,⟨⟨Z320,Z3706,Z7404,Z320⟩,⟨Z1133,Z4810,Z1133,Z1133⟩,⟨(R Z1948 u54 54),Z5958,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),Z6793,(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩⟩,⟨⟨(R Z483 u9 9),Z4006,(R Z7575 u85 85),(R Z483 u9 9)⟩,⟨Z1315,Z4974,Z1315,Z1315⟩,⟨(R u112 Z2061 112),Z6140,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2988,Z6943,Z2988,Z2988⟩⟩,⟨⟨Z660,Z4334,Z660,Z660⟩,⟨(R (R (R Z1518 u85 85) u89 89) u125 125),Z5227,(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125)⟩,⟨Z2233,Z6336,Z2233,Z2233⟩,⟨Z3323,Z7087,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z177,Z3540,Z7293,Z177⟩,⟨Z936,Z4718,Z936,Z936⟩,⟨Z1796,Z5671,Z1796,Z1796⟩,⟨(R u48 Z2409 48),(R Z6719 u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z341,Z3764,(R Z7435 u89 89),Z341⟩,⟨Z1163,Z4868,Z1163,Z1163⟩,⟨Z1977,Z6002,Z1977,Z1977⟩,⟨(R u118 (R Z2782 u114 114) 118),(R Z6820 u85 85),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨Z548,Z4082,(R (R Z7634 u85 85) u89 89),Z548⟩,⟨Z1362,Z5061,Z1362,Z1362⟩,⟨Z2113,(R (R Z6185 u74 74) u85 85),Z2113,Z2113⟩,⟨(R u123 (R Z3047 u115 115) 123),(R Z6973 u85 85),(R u123 (R Z3047 u115 115) 123),(R u123 (R Z3047 u115 115) 123)⟩⟩,⟨⟨Z695,Z4406,Z695,Z695⟩,⟨(R u96 Z1556 96),Z5264,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2273 112),Z6388,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3357,(R Z7115 u85 85),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3616,(R Z7320 u85 85),(R Z244 u85 85)⟩,⟨Z992,Z4753,Z992,Z992⟩,⟨(R u98 Z1845 98),Z5744,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u48 Z2460 48),Z6744,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨Z374,Z3859,(R Z7490 u89 89),Z374⟩,⟨Z1199,Z4915,Z1199,Z1199⟩,⟨Z2007,(R Z6053 u85 85),Z2007,Z2007⟩,⟨Z2829,(R Z6884 u74 74),Z2829,Z2829⟩⟩,⟨⟨Z588,Z4158,(R Z7698 u89 89),Z588⟩,⟨(R u32 Z1419 32),Z5104,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2152,Z6234,Z2152,Z2152⟩,⟨(R u61 Z3115 61),Z7018,(R u61 Z3115 61),(R u61 Z3115 61)⟩⟩,⟨⟨Z742,Z4470,Z742,Z742⟩,⟨(R u32 Z1582 32),Z5304,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u61 Z2307 61),Z6440,(R u61 Z2307 61),(R u61 Z2307 61)⟩,⟨Z3415,(R Z7175 u74 74),Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3424,(R Z7184 u74 74),(R u65 Z24 65)⟩,⟨Z749,Z4494,Z749,Z749⟩,⟨(R u96 Z1603 96),Z5330,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u61 Z2314 61),(R Z6460 u85 85),(R u61 Z2314 61),(R u61 Z2314 61)⟩⟩,⟨⟨Z263,Z3642,Z7328,Z263⟩,⟨Z1016,Z4758,Z1016,Z1016⟩,⟨(R u116 Z1852 116),Z5788,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u48 Z2471 48),(R Z6751 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z383,Z3864,Z7498,Z383⟩,⟨(R u32 Z1210 32),Z4921,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2015,Z6066,Z2015,Z2015⟩,⟨(R Z2838 u115 115),Z6892,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R Z612 u74 74),Z4182,(R Z7709 u89 89),(R Z612 u74 74)⟩,⟨(R u32 Z1430 32),Z5139,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2165,(R Z6246 u85 85),Z2165,Z2165⟩,⟨Z3158,(R (R Z7041 u74 74) u85 85),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3460,(R Z7212 u74 74),(R u65 Z118 65)⟩,⟨(R u48 (R u32 Z787 32) 48),Z4570,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1644 96),Z5487,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2350 48),(R Z6504 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩⟩,⟨⟨Z289,Z3675,Z7370,Z289⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4777,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1899,Z5868,Z1899,Z1899⟩,⟨(R u113 Z2515 113),Z6775,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z472,Z3883,Z7539,Z472⟩,⟨(R u96 Z1247 96),Z4941,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2032 48),Z6113,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u50 Z2957 50),Z6919,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z646,Z4282,Z646,Z646⟩,⟨Z1477,Z5197,Z1477,Z1477⟩,⟨Z2219,(R Z6301 u85 85),Z2219,Z2219⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7070 u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z161,Z3515,(R (R Z7241 u74 74) u89 89),Z161⟩,⟨(R u50 Z899 50),Z4662,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5583,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u112 Z2388 112),Z6617,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3719,Z7414,(R (R Z326 u3 3) u5 5)⟩,⟨(R u118 Z1140 118),Z4818,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u118 (R u98 Z1956 98) 118),Z5970,(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6799,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z522,Z4030,(R Z7585 u89 89),Z522⟩,⟨Z1327,Z5004,Z1327,Z1327⟩,⟨(R u112 Z2071 112),Z6158,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z2997 u114 114),Z6951,(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z669,Z4362,Z669,Z669⟩,⟨(R u32 Z1523 32),Z5239,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2243 48),(R Z6357 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3328,(R Z7096 u89 89),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3557,Z7299,(R Z188 u66 66)⟩,⟨Z967,Z4736,Z967,Z967⟩,⟨(R Z1813 u97 97),Z5707,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u112 Z2430 112),Z6727,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z346,Z3821,Z7453,Z346⟩,⟨Z1180,Z4896,Z1180,Z1180⟩,⟨Z1989,Z6029,Z1989,Z1989⟩,⟨Z2795,(R Z6830 u89 89),Z2795,Z2795⟩⟩,⟨⟨Z560,Z4106,(R Z7652 u85 85),Z560⟩,⟨(R Z1383 u59 59),Z5067,(R Z1383 u59 59),(R Z1383 u59 59)⟩,⟨Z2128,(R Z6198 u74 74),Z2128,Z2128⟩,⟨(R (R Z3073 u52 52) u59 59),(R Z6983 u89 89),(R (R Z3073 u52 52) u59 59),(R (R Z3073 u52 52) u59 59)⟩⟩,⟨⟨(R Z719 u74 74),Z4426,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1561 96),Z5279,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2281 112),(R Z6405 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3385,(R Z7125 u89 89),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3433,(R (R Z7191 u74 74) u89 89),(R u65 Z29 65)⟩,⟨Z764,Z4514,Z764,Z764⟩,⟨(R u96 Z1607 96),Z5414,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2332,(R Z6465 u85 85),Z2332,Z2332⟩⟩,⟨⟨(R Z269 u5 5),Z3649,(R Z7335 u85 85),(R Z269 u5 5)⟩,⟨Z1021,Z4762,Z1021,Z1021⟩,⟨(R u98 Z1857 98),Z5815,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u112 Z2475 112),(R Z6756 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z391,Z3870,(R Z7505 u85 85),Z391⟩,⟨(R u32 Z1218 32),Z4925,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2019,Z6074,Z2019,Z2019⟩,⟨(R (R Z2862 u52 52) u54 54),(R Z6901 u74 74),(R (R Z2862 u52 52) u54 54),(R (R Z2862 u52 52) u54 54)⟩⟩,⟨⟨(R Z617 u74 74),Z4202,Z7769,(R Z617 u74 74)⟩,⟨(R u96 Z1444 96),Z5146,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u98 Z2176 98),Z6257,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨(R u118 Z3201 118),(R Z7050 u74 74),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3465,(R Z7219 u74 74),(R u65 Z128 65)⟩,⟨(R u112 (R u96 Z813 96) 112),Z4602,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1648 96),Z5513,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2360 48),(R Z6522 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩⟩,⟨⟨(R Z296 u66 66),Z3684,Z7380,(R Z296 u66 66)⟩,⟨Z1098,Z4785,Z1098,Z1098⟩,⟨(R Z1919 u97 97),Z5875,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z6781 u85 85),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨Z476,Z3974,Z7549,Z476⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4960,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2041 48),(R Z6122 u85 85),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u50 Z2963 50),Z6924,(R u50 Z2963 50),(R u50 Z2963 50)⟩⟩,⟨⟨Z651,Z4298,Z651,Z651⟩,⟨(R u61 Z1485 61),Z5213,(R u61 Z1485 61),(R u61 Z1485 61)⟩,⟨Z2226,Z6313,Z2226,Z2226⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7075,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R Z165 u3 3),Z3524,(R Z7258 u74 74),(R Z165 u3 3)⟩,⟨(R u50 Z903 50),Z4686,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5603,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u48 Z2402 48),Z6692,(R u48 Z2402 48),(R u48 Z2402 48)⟩⟩,⟨⟨Z331,Z3756,Z7420,Z331⟩,⟨Z1149,Z4840,Z1149,Z1149⟩,⟨(R u118 (R u98 Z1962 98) 118),(R Z5984 u85 85),(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,⟨(R u118 Z2768 118),(R Z6807 u89 89),(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4054,Z7602,(R (R Z536 u3 3) u9 9)⟩,⟨(R (R Z1354 u74 74) u89 89),Z5030,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2079,(R Z6174 u74 74),Z2079,Z2079⟩,⟨(R u123 Z3032 123),(R Z6959 u85 85),(R u123 Z3032 123),(R u123 Z3032 123)⟩⟩,⟨⟨Z677,Z4378,Z677,Z677⟩,⟨(R u32 Z1533 32),Z5254,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2253 48),Z6366,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3337,Z7103,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3564,(R Z7308 u85 85),(R Z193 u66 66)⟩,⟨(R Z984 u115 115),Z4743,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨Z1818,Z5724,Z1818,Z1818⟩,⟨(R u112 Z2434 112),Z6734,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z350,Z3828,Z7461,Z350⟩,⟨Z1192,Z4904,Z1192,Z1192⟩,⟨Z1993,(R Z6036 u74 74),Z1993,Z1993⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z6836 u89 89),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z564,Z4126,(R Z7660 u85 85),Z564⟩,⟨(R u123 Z1404 123),Z5071,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R Z2134 u97 97),(R Z6202 u74 74),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u123 (R u116 Z3080 116) 123),(R Z6989 u89 89),(R u123 (R u116 Z3080 116) 123),(R u123 (R u116 Z3080 116) 123)⟩⟩,⟨⟨Z724,Z4442,Z724,Z724⟩,⟨(R u32 Z1575 32),Z5294,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2292,Z6416,Z2292,Z2292⟩,⟨Z3393,Z7145,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3445,(R Z7199 u74 74),(R u1 Z37 1)⟩,⟨Z768,Z4530,Z768,Z768⟩,⟨(R u32 Z1633 32),Z5427,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R Z2342 u125 125),(R Z6479 u85 85),(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨Z275,Z3658,(R Z7344 u89 89),Z275⟩,⟨(R u116 Z1025 116),Z4768,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u116 Z1863 116),Z5833,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u112 Z2479 112),Z6764,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z404,Z3874,(R Z7514 u89 89),Z404⟩,⟨(R u96 Z1232 96),Z4929,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2023,Z6090,Z2023,Z2023⟩,⟨(R u116 Z2872 116),(R (R Z6905 u74 74) u85 85),(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨Z628,Z4222,Z628,Z628⟩,⟨(R u96 Z1451 96),Z5164,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2191,Z6266,Z2191,Z2191⟩,⟨(R Z3236 u59 59),(R Z7056 u85 85),(R Z3236 u59 59),(R Z3236 u59 59)⟩⟩⟩,⟨⟨⟨Z141,Z3500,(R (R (R Z7227 u74 74) u85 85) u89 89),Z141⟩,⟨(R u113 (R u65 Z866 65) 113),Z4618,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1652 96),Z5537,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2364 48),Z6572,(R u48 Z2364 48),(R u48 Z2364 48)⟩⟩,⟨⟨Z308,Z3701,(R Z7400 u89 89),Z308⟩,⟨Z1116,Z4804,Z1116,Z1116⟩,⟨Z1924,Z5919,Z1924,Z1924⟩,⟨(R u116 Z2673 116),Z6786,(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨(R Z480 u9 9),Z3994,(R Z7570 u85 85),(R Z480 u9 9)⟩,⟨Z1311,Z4970,Z1311,Z1311⟩,⟨(R u48 Z2048 48),Z6136,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2978,(R Z6934 u85 85),Z2978,Z2978⟩⟩,⟨⟨Z657,Z4318,Z657,Z657⟩,⟨(R (R Z1515 u89 89) u125 125),Z5223,(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,⟨Z2230,Z6322,Z2230,Z2230⟩,⟨Z3320,(R Z7083 u85 85),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z174,Z3533,(R Z7269 u74 74),Z174⟩,⟨(R (R Z932 u66 66) u114 114),Z4702,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5652,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2406 48),Z6716,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z335,Z3761,(R Z7427 u85 85),Z335⟩,⟨Z1160,Z4854,Z1160,Z1160⟩,⟨(R u98 Z1968 98),Z5996,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u118 Z2776 118),Z6814,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z542,Z4070,Z7614,Z542⟩,⟨(R (R Z1358 u74 74) u89 89),Z5057,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6179 u74 74),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u123 Z3041 123),Z6964,(R u123 Z3041 123),(R u123 Z3041 123)⟩⟩,⟨⟨Z689,Z4394,Z689,Z689⟩,⟨(R u96 Z1547 96),Z5261,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2260 48),Z6372,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3352,(R Z7110 u85 85),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3613,Z7313,(R u65 Z231 65)⟩,⟨Z989,Z4750,Z989,Z989⟩,⟨(R (R Z1842 u34 34) u52 52),Z5731,(R (R Z1842 u34 34) u52 52),(R (R Z1842 u34 34) u52 52)⟩,⟨Z2453,Z6739,Z2453,Z2453⟩⟩,⟨⟨Z354,Z3832,Z7471,Z354⟩,⟨(R Z1196 u85 85),Z4911,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2002,Z6045,Z2002,Z2002⟩,⟨Z2823,Z6853,Z2823,Z2823⟩⟩,⟨⟨Z569,Z4146,(R Z7670 u85 85),Z569⟩,⟨Z1413,Z5097,Z1413,Z1413⟩,⟨Z2142,(R Z6220 u74 74),Z2142,Z2142⟩,⟨(R u116 Z3092 116),Z7006,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z739,Z4458,Z739,Z739⟩,⟨(R u32 Z1579 32),Z5300,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2304,Z6422,Z2304,Z2304⟩,⟨Z3399,Z7155,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3452,(R Z7206 u74 74),(R u1 Z43 1)⟩,⟨Z773,Z4546,Z773,Z773⟩,⟨(R u32 Z1638 32),Z5459,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R Z2346 u125 125),(R Z6484 u85 85),(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨Z282,Z3666,(R Z7350 u89 89),Z282⟩,⟨(R u116 Z1031 116),Z4773,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5852,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u112 Z2483 112),(R Z6768 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R u65 Z450 65),Z3878,Z7531,(R u65 Z450 65)⟩,⟨(R u96 Z1241 96),Z4933,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2027,Z6106,Z2027,Z2027⟩,⟨(R u123 (R u113 Z2921 113) 123),(R Z6910 u74 74),(R u123 (R u113 Z2921 113) 123),(R u123 (R u113 Z2921 113) 123)⟩⟩,⟨⟨(R Z641 u9 9),Z4258,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u96 Z1458 96),Z5186,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R Z2212 u59 59),Z6284,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R Z3261 u125 125),Z7064,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨Z157,Z3506,(R (R Z7234 u74 74) u85 85),Z157⟩,⟨Z895,Z4642,Z895,Z895⟩,⟨(R u96 Z1656 96),Z5541,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2378 112),Z6590,(R u112 Z2378 112),(R u112 Z2378 112)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3708,Z7407,(R (R Z321 u3 3) u5 5)⟩,⟨(R u118 Z1134 118),Z4812,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R (R Z1950 u34 34) u54 54),Z5960,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z6794 u85 85),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩⟩,⟨⟨(R Z484 u9 9),Z4010,(R Z7579 u89 89),(R Z484 u9 9)⟩,⟨Z1316,Z4980,Z1316,Z1316⟩,⟨(R u112 Z2064 112),Z6142,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2991,Z6946,Z2991,Z2991⟩⟩,⟨⟨Z665,Z4338,Z665,Z665⟩,⟨Z1519,Z5228,Z1519,Z1519⟩,⟨(R u123 Z2234 123),Z6338,(R u123 Z2234 123),(R u123 Z2234 123)⟩,⟨Z3324,Z7088,Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z184,Z3542,Z7294,Z184⟩,⟨Z941,Z4722,Z941,Z941⟩,⟨Z1798,Z5679,Z1798,Z1798⟩,⟨(R u48 Z2410 48),(R Z6720 u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨Z342,Z3778,(R Z7436 u89 89),Z342⟩,⟨Z1164,Z4870,Z1164,Z1164⟩,⟨Z1978,Z6004,Z1978,Z1978⟩,⟨(R u118 (R Z2783 u114 114) 118),(R Z6821 u85 85),(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨Z550,Z4090,(R (R Z7635 u85 85) u89 89),Z550⟩,⟨Z1371,Z5062,Z1371,Z1371⟩,⟨Z2115,(R (R Z6186 u74 74) u85 85),Z2115,Z2115⟩,⟨(R u123 (R Z3049 u115 115) 123),(R Z6974 u85 85),(R u123 (R Z3049 u115 115) 123),(R u123 (R Z3049 u115 115) 123)⟩⟩,⟨⟨Z697,Z4410,Z697,Z697⟩,⟨(R u96 Z1557 96),Z5265,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2274 112),Z6392,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3359,(R Z7119 u89 89),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z247,Z3617,(R Z7321 u89 89),Z247⟩,⟨Z995,Z4754,Z995,Z995⟩,⟨(R u98 Z1846 98),Z5745,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u48 Z2462 48),Z6745,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z377,Z3860,Z7492,Z377⟩,⟨(R Z1200 u85 85),Z4916,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2009,(R Z6054 u85 85),Z2009,Z2009⟩,⟨Z2833,Z6886,Z2833,Z2833⟩⟩,⟨⟨Z590,Z4162,(R Z7701 u89 89),Z590⟩,⟨(R u32 Z1420 32),Z5106,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2155,Z6237,Z2155,Z2155⟩,⟨(R u61 Z3121 61),Z7019,(R u61 Z3121 61),(R u61 Z3121 61)⟩⟩,⟨⟨Z745,Z4474,Z745,Z745⟩,⟨(R u96 Z1599 96),Z5305,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2310,(R (R Z6449 u85 85) u89 89),Z2310,Z2310⟩,⟨Z3417,(R (R Z7176 u74 74) u85 85),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3427,(R Z7188 u74 74),(R u65 Z25 65)⟩,⟨Z761,Z4502,Z761,Z761⟩,⟨(R u96 Z1604 96),Z5341,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u61 Z2315 61),(R Z6461 u85 85),(R u61 Z2315 61),(R u61 Z2315 61)⟩⟩,⟨⟨Z265,Z3644,Z7329,Z265⟩,⟨Z1017,Z4759,Z1017,Z1017⟩,⟨Z1853,Z5795,Z1853,Z1853⟩,⟨(R u112 Z2472 112),(R (R Z6752 u74 74) u85 85),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z385,Z3866,(R (R Z7501 u85 85) u89 89),Z385⟩,⟨(R u32 Z1212 32),Z4922,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2016,Z6068,Z2016,Z2016⟩,⟨(R Z2839 u115 115),Z6893,(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R Z613 u74 74),Z4190,(R Z7714 u89 89),(R Z613 u74 74)⟩,⟨(R u32 Z1431 32),Z5143,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u98 Z2167 98),(R Z6248 u85 85),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R u61 Z3164 61),(R (R Z7042 u74 74) u89 89),(R u61 Z3164 61),(R u61 Z3164 61)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3462,(R (R Z7215 u74 74) u85 85),(R u65 Z125 65)⟩,⟨(R u48 (R u32 Z793 32) 48),Z4578,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1645 96),Z5501,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2351 48),(R Z6506 u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩⟩,⟨⟨Z293,Z3677,Z7373,Z293⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4778,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1905,Z5870,Z1905,Z1905⟩,⟨(R u113 Z2517 113),Z6776,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z473,Z3884,Z7542,Z473⟩,⟨Z1255,Z4956,Z1255,Z1255⟩,⟨(R u48 Z2035 48),Z6114,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2958,(R Z6920 u85 85),Z2958,Z2958⟩⟩,⟨⟨Z647,Z4286,Z647,Z647⟩,⟨(R u61 Z1481 61),Z5203,(R u61 Z1481 61),(R u61 Z1481 61)⟩,⟨(R u123 Z2223 123),(R Z6302 u85 85),(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7071 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3519,(R (R Z7244 u74 74) u89 89),(R Z162 u3 3)⟩,⟨Z900,Z4666,Z900,Z900⟩,⟨(R u98 (R (R Z1760 u66 66) u97 97) 98),Z5586,(R u98 (R (R Z1760 u66 66) u97 97) 98),(R u98 (R (R Z1760 u66 66) u97 97) 98)⟩,⟨(R u112 Z2389 112),Z6618,(R u112 Z2389 112),(R u112 Z2389 112)⟩⟩,⟨⟨Z328,Z3721,Z7415,Z328⟩,⟨(R u118 Z1141 118),Z4827,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u98 Z1957 98),Z5980,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u113 Z2719 113),Z6802,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z531,Z4038,Z7597,Z531⟩,⟨Z1333,Z5006,Z1333,Z1333⟩,⟨(R u112 Z2073 112),Z6160,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2998 u114 114),Z6952,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z670,Z4366,Z670,Z670⟩,⟨(R u32 Z1530 32),Z5240,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2247 48),(R Z6358 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3331,Z7098,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3559,Z7300,(R Z189 u66 66)⟩,⟨Z968,Z4737,Z968,Z968⟩,⟨(R (R Z1814 u97 97) u115 115),Z5712,(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,⟨(R u112 Z2431 112),(R Z6731 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z347,Z3823,Z7454,Z347⟩,⟨Z1181,Z4897,Z1181,Z1181⟩,⟨Z1990,Z6030,Z1990,Z1990⟩,⟨Z2796,(R Z6831 u89 89),Z2796,Z2796⟩⟩,⟨⟨Z561,Z4110,(R Z7653 u85 85),Z561⟩,⟨Z1394,Z5068,Z1394,Z1394⟩,⟨(R Z2130 u97 97),(R Z6199 u74 74),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R Z3075 u59 59),(R Z6984 u89 89),(R Z3075 u59 59),(R Z3075 u59 59)⟩⟩,⟨⟨(R Z720 u74 74),Z4430,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1572,Z5280,Z1572,Z1572⟩,⟨(R u112 Z2285 112),(R Z6407 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3386,Z7137,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3434,(R Z7194 u74 74),(R u65 Z31 65)⟩,⟨Z765,Z4518,Z765,Z765⟩,⟨(R u96 Z1608 96),Z5417,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2334,(R Z6466 u85 85),Z2334,Z2334⟩⟩,⟨⟨(R Z270 u5 5),Z3651,(R Z7336 u85 85),(R Z270 u5 5)⟩,⟨(R u116 Z1022 116),Z4763,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u116 (R u98 Z1858 98) 116),Z5816,(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,⟨(R u112 Z2476 112),(R Z6757 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z392,Z3871,(R Z7508 u85 85),Z392⟩,⟨(R u32 Z1219 32),Z4926,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2020,Z6085,Z2020,Z2020⟩,⟨(R Z2865 u52 52),(R Z6902 u74 74),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z618,Z4206,Z7799,Z618⟩,⟨(R u96 Z1445 96),Z5147,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u98 Z2179 98),Z6261,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R u118 Z3202 118),Z7053,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3467,(R Z7220 u74 74),(R u65 Z129 65)⟩,⟨(R u112 (R u96 Z819 96) 112),Z4606,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1649 96),Z5524,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2361 48),(R Z6524 u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩⟩,⟨⟨(R Z298 u66 66),Z3688,Z7392,(R Z298 u66 66)⟩,⟨Z1100,Z4790,Z1100,Z1100⟩,⟨(R Z1920 u97 97),Z5879,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54),(R Z6782 u89 89),(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54),(R (R (R u50 (R Z2548 u34 34) 50) u52 52) u54 54)⟩⟩,⟨⟨Z477,Z3982,Z7561,Z477⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z4961,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2044 48),(R Z6126 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u50 Z2964 50),Z6928,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z652,Z4306,Z652,Z652⟩,⟨(R u61 Z1486 61),Z5214,(R u61 Z1486 61),(R u61 Z1486 61)⟩,⟨(R u123 Z2227 123),Z6314,(R u123 Z2227 123),(R u123 Z2227 123)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7078,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R Z166 u3 3),Z3525,(R Z7261 u74 74),(R Z166 u3 3)⟩,⟨(R Z904 u17 17),Z4690,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1765,Z5610,Z1765,Z1765⟩,⟨(R u48 Z2403 48),Z6713,(R u48 Z2403 48),(R u48 Z2403 48)⟩⟩,⟨⟨Z332,Z3758,(R (R Z7423 u85 85) u89 89),Z332⟩,⟨Z1151,Z4848,Z1151,Z1151⟩,⟨(R u98 Z1963 98),(R Z5986 u89 89),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u118 Z2770 118),Z6809,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4058,Z7605,(R (R Z538 u3 3) u9 9)⟩,⟨(R Z1355 u89 89),Z5052,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2083,(R Z6176 u74 74),Z2083,Z2083⟩,⟨(R u123 Z3035 123),(R Z6960 u89 89),(R u123 Z3035 123),(R u123 Z3035 123)⟩⟩,⟨⟨Z678,Z4382,Z678,Z678⟩,⟨(R u32 Z1534 32),Z5255,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2254 48),Z6368,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3339,Z7104,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3566,(R Z7309 u89 89),(R u65 Z221 65)⟩,⟨(R Z985 u115 115),Z4745,(R Z985 u115 115),(R Z985 u115 115)⟩,⟨Z1825,Z5726,Z1825,Z1825⟩,⟨(R u112 Z2435 112),Z6735,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z351,Z3829,Z7464,Z351⟩,⟨Z1193,Z4906,Z1193,Z1193⟩,⟨Z1994,Z6038,Z1994,Z1994⟩,⟨Z2815,Z6848,Z2815,Z2815⟩⟩,⟨⟨Z565,Z4134,(R Z7663 u85 85),Z565⟩,⟨(R u123 Z1405 123),Z5072,(R u123 Z1405 123),(R u123 Z1405 123)⟩,⟨(R Z2135 u97 97),(R Z6205 u74 74),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u123 Z3081 123),Z7001,(R u123 Z3081 123),(R u123 Z3081 123)⟩⟩,⟨⟨Z735,Z4446,Z735,Z735⟩,⟨(R u32 Z1576 32),Z5295,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2295,Z6417,Z2295,Z2295⟩,⟨Z3394,Z7148,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3446,(R Z7202 u74 74),(R u1 Z38 1)⟩,⟨Z770,Z4534,Z770,Z770⟩,⟨(R u32 Z1634 32),Z5430,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2343,(R Z6480 u85 85),Z2343,Z2343⟩⟩,⟨⟨Z276,Z3660,(R Z7345 u89 89),Z276⟩,⟨(R u116 Z1028 116),Z4769,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u116 Z1864 116),Z5834,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u112 Z2480 112),Z6765,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z405,Z3875,(R Z7515 u89 89),Z405⟩,⟨(R u96 Z1235 96),Z4930,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2024,Z6092,Z2024,Z2024⟩,⟨(R u116 Z2873 116),(R (R Z6906 u74 74) u89 89),(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨Z634,Z4230,Z634,Z634⟩,⟨(R u96 Z1452 96),Z5183,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2200,Z6278,Z2200,Z2200⟩,⟨(R u123 Z3254 123),(R Z7057 u89 89),(R u123 Z3254 123),(R u123 Z3254 123)⟩⟩⟩,⟨⟨⟨Z153,Z3501,(R (R Z7229 u74 74) u85 85),Z153⟩,⟨(R u113 (R u65 Z872 65) 113),Z4630,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 Z1653 96),Z5538,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2375 112),Z6574,(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨Z309,Z3703,Z7402,Z309⟩,⟨(R Z1119 u54 54),Z4805,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R (R Z1945 u34 34) u54 54),Z5954,(R (R Z1945 u34 34) u54 54),(R (R Z1945 u34 34) u54 54)⟩,⟨(R u116 Z2674 116),Z6789,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R Z481 u9 9),Z3998,(R Z7571 u85 85),(R Z481 u9 9)⟩,⟨Z1313,Z4971,Z1313,Z1313⟩,⟨(R u48 Z2050 48),Z6137,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2984,(R Z6935 u89 89),Z2984,Z2984⟩⟩,⟨⟨Z658,Z4326,Z658,Z658⟩,⟨(R (R Z1516 u85 85) u125 125),Z5224,(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,⟨(R u123 Z2231 123),Z6324,(R u123 Z2231 123),(R u123 Z2231 123)⟩,⟨Z3321,(R Z7084 u89 89),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z175,Z3534,(R Z7274 u74 74),Z175⟩,⟨(R (R Z933 u66 66) u114 114),Z4706,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5658,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2407 48),Z6717,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z336,Z3762,(R Z7430 u85 85),Z336⟩,⟨Z1161,Z4857,Z1161,Z1161⟩,⟨(R u118 (R u98 Z1969 98) 118),Z5998,(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,⟨(R u118 Z2780 118),Z6815,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z544,Z4074,Z7615,Z544⟩,⟨(R Z1359 u74 74),Z5058,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6182 u74 74),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u123 Z3044 123),Z6968,(R u123 Z3044 123),(R u123 Z3044 123)⟩⟩,⟨⟨Z692,Z4398,Z692,Z692⟩,⟨(R u96 Z1548 96),Z5262,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2261 48),Z6373,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3353,(R Z7111 u85 85),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3614,Z7316,(R u65 Z233 65)⟩,⟨Z990,Z4751,Z990,Z990⟩,⟨(R Z1843 u52 52),Z5733,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u48 Z2457 48),Z6740,(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z356,Z3854,Z7483,Z356⟩,⟨(R Z1197 u85 85),Z4912,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2004,Z6046,Z2004,Z2004⟩,⟨Z2827,Z6859,Z2827,Z2827⟩⟩,⟨⟨Z579,Z4150,(R Z7682 u85 85),Z579⟩,⟨(R u32 Z1414 32),Z5100,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2143,(R Z6222 u74 74),Z2143,Z2143⟩,⟨(R u61 Z3108 61),Z7009,(R u61 Z3108 61),(R u61 Z3108 61)⟩⟩,⟨⟨Z740,Z4462,Z740,Z740⟩,⟨(R u32 Z1580 32),Z5301,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u61 Z2305 61),Z6434,(R u61 Z2305 61),(R u61 Z2305 61)⟩,⟨Z3412,Z7167,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3454,(R Z7207 u74 74),(R u65 Z115 65)⟩,⟨Z774,Z4550,Z774,Z774⟩,⟨(R u32 Z1639 32),Z5463,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R Z2347 u125 125),(R Z6497 u89 89),(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨Z283,Z3668,Z7362,Z283⟩,⟨Z1036,Z4774,Z1036,Z1036⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5859,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2484 112),Z6770,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3879,Z7532,(R (R Z455 u74 74) u89 89)⟩,⟨(R u96 Z1242 96),Z4934,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2028,Z6108,Z2028,Z2028⟩,⟨(R u113 Z2927 113),(R Z6913 u74 74),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4262,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1466,Z5189,Z1466,Z1466⟩,⟨(R Z2214 u59 59),Z6293,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3264,Z7065,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z158,Z3510,(R (R Z7235 u74 74) u85 85),Z158⟩,⟨(R u50 Z896 50),Z4646,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u96 Z1657 96),Z5558,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2385 112),Z6601,(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3710,Z7408,(R (R Z322 u3 3) u5 5)⟩,⟨(R u118 Z1137 118),Z4814,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u98 Z1951 98),(R Z5962 u74 74),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z6795 u89 89),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩⟩,⟨⟨Z512,Z4014,(R Z7580 u89 89),Z512⟩,⟨Z1317,Z4996,Z1317,Z1317⟩,⟨(R u112 Z2065 112),Z6153,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2993 u114 114),(R Z6947 u85 85),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨Z666,Z4346,Z666,Z666⟩,⟨(R u32 Z1520 32),Z5233,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u123 Z2235 123),Z6340,(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨Z3325,Z7091,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z185,Z3543,(R Z7295 u85 85),Z185⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4730,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1800,Z5692,Z1800,Z1800⟩,⟨(R u48 Z2411 48),Z6722,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨Z343,Z3780,(R Z7437 u89 89),Z343⟩,⟨Z1167,Z4873,Z1167,Z1167⟩,⟨Z1980,Z6014,Z1980,Z1980⟩,⟨(R u118 (R Z2785 u114 114) 118),(R Z6822 u85 85),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨Z551,Z4094,(R (R Z7636 u85 85) u89 89),Z551⟩,⟨Z1374,Z5063,Z1374,Z1374⟩,⟨Z2116,(R (R Z6190 u74 74) u89 89),Z2116,Z2116⟩,⟨(R u123 (R Z3050 u115 115) 123),(R Z6975 u85 85),(R u123 (R Z3050 u115 115) 123),(R u123 (R Z3050 u115 115) 123)⟩⟩,⟨⟨Z705,Z4414,Z705,Z705⟩,⟨(R u96 Z1558 96),Z5266,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2275 112),(R Z6401 u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3372,(R Z7120 u89 89),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z259,Z3618,Z7323,Z259⟩,⟨Z997,Z4755,Z997,Z997⟩,⟨(R u116 (R u98 Z1847 98) 116),Z5746,(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R u48 Z2464 48),(R Z6748 u74 74),(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z378,Z3861,Z7493,Z378⟩,⟨(R u32 Z1203 32),Z4917,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2010,(R Z6056 u85 85),Z2010,Z2010⟩,⟨(R Z2834 u115 115),Z6887,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z591,Z4166,(R Z7702 u89 89),Z591⟩,⟨(R u32 Z1424 32),Z5107,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2159,Z6238,Z2159,Z2159⟩,⟨(R u61 (R (R Z3126 u53 53) u57 57) 61),(R Z7038 u74 74),(R u61 (R (R Z3126 u53 53) u57 57) 61),(R u61 (R (R Z3126 u53 53) u57 57) 61)⟩⟩,⟨⟨Z746,Z4482,Z746,Z746⟩,⟨(R u96 Z1600 96),Z5306,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u61 Z2311 61),(R Z6457 u85 85),(R u61 Z2311 61),(R u61 Z2311 61)⟩,⟨Z3418,(R (R Z7177 u74 74) u89 89),Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3430,(R Z7189 u74 74),(R u65 Z26 65)⟩,⟨Z762,Z4506,Z762,Z762⟩,⟨(R u96 Z1605 96),Z5362,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2326,(R Z6462 u85 85),Z2326,Z2326⟩⟩,⟨⟨Z267,Z3645,(R (R Z7332 u85 85) u89 89),Z267⟩,⟨Z1018,Z4760,Z1018,Z1018⟩,⟨(R u116 Z1854 116),Z5810,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u112 Z2473 112),(R (R Z6753 u74 74) u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z386,Z3868,(R Z7503 u85 85),Z386⟩,⟨(R u32 Z1215 32),Z4923,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2017,Z6070,Z2017,Z2017⟩,⟨Z2840,Z6897,Z2840,Z2840⟩⟩,⟨⟨(R Z614 u74 74),Z4194,(R Z7715 u89 89),(R Z614 u74 74)⟩,⟨(R u32 Z1432 32),Z5144,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2168,(R Z6250 u89 89),Z2168,Z2168⟩,⟨(R u61 Z3165 61),(R Z7044 u74 74),(R u61 Z3165 61),(R u61 Z3165 61)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3463,(R (R Z7216 u74 74) u89 89),(R u65 Z126 65)⟩,⟨(R u48 (R u32 Z796 32) 48),Z4582,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1646 96),Z5505,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2352 48),(R Z6518 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩⟩,⟨⟨(R Z294 u66 66),Z3680,Z7374,(R Z294 u66 66)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4779,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1911,Z5871,Z1911,Z1911⟩,⟨(R u113 Z2519 113),Z6779,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z474,Z3885,Z7543,Z474⟩,⟨(R (R Z1275 u9 9) u17 17),Z4957,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2038 48),Z6118,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2959,(R Z6921 u89 89),Z2959,Z2959⟩⟩,⟨⟨Z648,Z4290,Z648,Z648⟩,⟨Z1483,Z5206,Z1483,Z1483⟩,⟨Z2224,(R Z6306 u89 89),Z2224,Z2224⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7073,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3521,(R (R Z7245 u74 74) u89 89),(R Z163 u3 3)⟩,⟨(R u50 Z901 50),Z4674,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5597,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2390 112),Z6640,(R u112 Z2390 112),(R u112 Z2390 112)⟩⟩,⟨⟨Z329,Z3722,Z7416,Z329⟩,⟨(R Z1142 u85 85),Z4833,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u118 Z1958 118),(R Z5981 u85 85),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 Z2763 118),Z6803,(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4042,Z7598,(R (R Z533 u3 3) u9 9)⟩,⟨Z1348,Z5007,Z1348,Z1348⟩,⟨(R u112 Z2074 112),(R Z6170 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u123 Z3026 123),Z6955,(R u123 Z3026 123),(R u123 Z3026 123)⟩⟩,⟨⟨Z671,Z4370,Z671,Z671⟩,⟨(R u32 Z1531 32),Z5241,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2248 48),(R Z6359 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3333,Z7099,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3560,Z7303,(R Z190 u66 66)⟩,⟨Z970,Z4740,Z970,Z970⟩,⟨(R (R Z1815 u97 97) u115 115),Z5720,(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,⟨(R u112 Z2432 112),Z6732,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z348,Z3826,Z7457,Z348⟩,⟨Z1184,Z4900,Z1184,Z1184⟩,⟨Z1991,(R Z6034 u74 74),Z1991,Z1991⟩,⟨Z2797,(R Z6832 u89 89),Z2797,Z2797⟩⟩,⟨⟨Z562,Z4114,(R Z7656 u85 85),Z562⟩,⟨(R u123 Z1395 123),Z5069,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R Z2131 u97 97),(R Z6200 u74 74),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R (R Z3077 u52 52) u59 59),(R Z6985 u89 89),(R (R Z3077 u52 52) u59 59),(R (R Z3077 u52 52) u59 59)⟩⟩,⟨⟨Z721,Z4434,Z721,Z721⟩,⟨(R u32 Z1573 32),Z5292,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2286 112),Z6413,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3388,Z7141,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3436,(R Z7195 u74 74),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z766,Z4522,Z766,Z766⟩,⟨(R u32 Z1629 32),Z5422,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2336,(R Z6477 u85 85),Z2336,Z2336⟩⟩,⟨⟨(R Z272 u5 5),Z3654,(R Z7339 u85 85),(R Z272 u5 5)⟩,⟨Z1023,Z4765,Z1023,Z1023⟩,⟨(R u98 Z1859 98),Z5830,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u112 Z2477 112),(R Z6760 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z401,Z3872,(R Z7509 u85 85),Z401⟩,⟨(R u32 Z1221 32),Z4927,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2021,Z6086,Z2021,Z2021⟩,⟨(R (R Z2866 u52 52) u54 54),(R Z6903 u74 74),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨Z621,Z4210,Z621,Z621⟩,⟨(R u96 Z1446 96),Z5157,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2185 u74 74),Z6262,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3207 u125 125),Z7054,(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3495,(R Z7223 u74 74),(R u65 Z130 65)⟩,⟨(R u112 (R u96 Z822 96) 112),Z4610,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1650 96),Z5531,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2362 48),Z6569,(R u48 Z2362 48),(R u48 Z2362 48)⟩⟩,⟨⟨(R Z299 u66 66),Z3697,Z7398,(R Z299 u66 66)⟩,⟨Z1101,Z4799,Z1101,Z1101⟩,⟨(R Z1922 u97 97),Z5883,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u116 Z2671 116),Z6784,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z478,Z3986,(R (R Z7567 u85 85) u89 89),Z478⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z4968,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2045 48),Z6133,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2965,Z6929,Z2965,Z2965⟩⟩,⟨⟨Z653,Z4310,Z653,Z653⟩,⟨(R (R Z1513 u85 85) u89 89),Z5217,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2228,Z6317,Z2228,Z2228⟩,⟨Z3317,Z7079,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z172,Z3528,(R Z7262 u74 74),Z172⟩,⟨Z920,Z4694,Z920,Z920⟩,⟨Z1770,Z5624,Z1770,Z1770⟩,⟨(R u48 Z2404 48),(R Z6714 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩⟩,⟨⟨Z333,Z3759,(R Z7425 u85 85),Z333⟩,⟨Z1155,Z4852,Z1155,Z1155⟩,⟨(R u118 Z1966 118),(R Z5987 u89 89),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 Z2774 118),Z6810,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z539,Z4062,Z7608,Z539⟩,⟨(R (R Z1356 u74 74) u89 89),Z5053,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2084,(R Z6177 u74 74),Z2084,Z2084⟩,⟨(R u123 Z3037 123),Z6962,(R u123 Z3037 123),(R u123 Z3037 123)⟩⟩,⟨⟨Z680,Z4386,Z680,Z680⟩,⟨(R u32 Z1535 32),Z5256,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2255 48),Z6369,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3341,(R (R Z7107 u85 85) u89 89),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3572,Z7311,(R u65 Z225 65)⟩,⟨(R Z986 u115 115),Z4746,(R Z986 u115 115),(R Z986 u115 115)⟩,⟨Z1827,Z5727,Z1827,Z1827⟩,⟨(R u112 Z2436 112),(R Z6736 u85 85),(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z352,Z3830,Z7465,Z352⟩,⟨Z1194,Z4907,Z1194,Z1194⟩,⟨Z1996,Z6040,Z1996,Z1996⟩,⟨Z2821,Z6849,Z2821,Z2821⟩⟩,⟨⟨Z567,Z4138,(R Z7664 u85 85),Z567⟩,⟨(R u123 Z1406 123),Z5091,(R u123 Z1406 123),(R u123 Z1406 123)⟩,⟨Z2136,(R Z6206 u74 74),Z2136,Z2136⟩,⟨(R u123 (R u116 Z3086 116) 123),Z7002,(R u123 (R u116 Z3086 116) 123),(R u123 (R u116 Z3086 116) 123)⟩⟩,⟨⟨Z736,Z4450,Z736,Z736⟩,⟨(R u32 Z1577 32),Z5296,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u61 Z2301 61),Z6418,(R u61 Z2301 61),(R u61 Z2301 61)⟩,⟨Z3395,Z7149,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3447,(R (R Z7203 u74 74) u85 85),(R u1 Z40 1)⟩,⟨Z771,Z4538,Z771,Z771⟩,⟨(R u32 Z1636 32),Z5432,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R Z2344 u125 125),(R Z6481 u85 85),(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨Z277,Z3663,(R Z7346 u89 89),Z277⟩,⟨Z1029,Z4770,Z1029,Z1029⟩,⟨Z1871,Z5837,Z1871,Z1871⟩,⟨(R u112 Z2481 112),Z6766,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u65 Z443 65),Z3876,(R Z7518 u89 89),(R u65 Z443 65)⟩,⟨(R u96 Z1236 96),Z4931,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2025,(R Z6102 u74 74),Z2025,Z2025⟩,⟨(R u118 (R u116 Z2878 116) 118),(R Z6908 u74 74),(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4234,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1456 96),Z5184,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2204,Z6280,Z2204,Z2204⟩,⟨(R u123 Z3255 123),Z7059,(R u123 Z3255 123),(R u123 Z3255 123)⟩⟩⟩,⟨⟨⟨Z154,Z3503,(R (R Z7230 u74 74) u85 85),Z154⟩,⟨Z883,Z4634,Z883,Z883⟩,⟨(R u96 Z1654 96),Z5539,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2376 112),Z6586,(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨Z310,Z3704,Z7403,Z310⟩,⟨(R Z1121 u54 54),Z4807,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R Z1946 u34 34),Z5956,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),Z6790,(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩⟩,⟨⟨(R Z482 u9 9),Z4002,(R Z7574 u85 85),(R Z482 u9 9)⟩,⟨Z1314,Z4973,Z1314,Z1314⟩,⟨(R u112 Z2058 112),Z6138,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2985,Z6938,Z2985,Z2985⟩⟩,⟨⟨Z659,Z4330,Z659,Z659⟩,⟨(R (R (R Z1517 u85 85) u89 89) u125 125),Z5226,(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125)⟩,⟨(R u123 Z2232 123),Z6334,(R u123 Z2232 123),(R u123 Z2232 123)⟩,⟨Z3322,Z7086,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z176,Z3536,(R Z7275 u74 74),Z176⟩,⟨(R (R Z934 u66 66) u114 114),Z4710,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5662,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2408 48),Z6718,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z340,Z3763,(R Z7431 u85 85),Z340⟩,⟨Z1162,Z4858,Z1162,Z1162⟩,⟨(R u118 Z1970 118),Z6000,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 (R Z2781 u114 114) 118),(R (R Z6818 u85 85) u89 89),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨Z545,Z4078,Z7627,Z545⟩,⟨Z1360,Z5059,Z1360,Z1360⟩,⟨Z2110,(R Z6184 u74 74),Z2110,Z2110⟩,⟨(R u123 (R Z3046 u115 115) 123),(R (R Z6971 u85 85) u89 89),(R u123 (R Z3046 u115 115) 123),(R u123 (R Z3046 u115 115) 123)⟩⟩,⟨⟨Z694,Z4402,Z694,Z694⟩,⟨(R u96 Z1549 96),Z5263,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2269 112),Z6385,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3355,(R Z7114 u85 85),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3615,Z7317,(R u65 Z238 65)⟩,⟨Z991,Z4752,Z991,Z991⟩,⟨(R (R Z1844 u34 34) u52 52),Z5743,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R u48 Z2458 48),Z6741,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z359,Z3858,(R Z7489 u85 85),Z359⟩,⟨(R Z1198 u85 85),Z4913,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2006,Z6052,Z2006,Z2006⟩,⟨Z2828,Z6860,Z2828,Z2828⟩⟩,⟨⟨Z580,Z4154,(R Z7697 u89 89),Z580⟩,⟨(R u32 Z1418 32),Z5101,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2146,(R Z6224 u74 74),Z2146,Z2146⟩,⟨(R u61 Z3109 61),Z7013,(R u61 Z3109 61),(R u61 Z3109 61)⟩⟩,⟨⟨Z741,Z4466,Z741,Z741⟩,⟨(R u32 Z1581 32),Z5303,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2306,Z6436,Z2306,Z2306⟩,⟨Z3413,(R Z7174 u74 74),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3455,(R Z7208 u74 74),(R u65 Z116 65)⟩,⟨Z775,Z4554,Z775,Z775⟩,⟨(R u32 Z1642 32),Z5473,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2348,(R Z6498 u89 89),Z2348,Z2348⟩⟩,⟨⟨Z287,Z3670,Z7366,Z287⟩,⟨Z1044,Z4775,Z1044,Z1044⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5862,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2485 112),Z6771,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z470,Z3880,Z7535,Z470⟩,⟨(R u96 Z1244 96),Z4935,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2029,Z6110,Z2029,Z2029⟩,⟨(R u123 (R u113 Z2933 113) 123),(R Z6914 u74 74),(R u123 (R u113 Z2933 113) 123),(R u123 (R u113 Z2933 113) 123)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4270,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u61 Z1475 61),Z5192,(R u61 Z1475 61),(R u61 Z1475 61)⟩,⟨Z2217,Z6294,Z2217,Z2217⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7068,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z159,Z3512,(R (R Z7239 u74 74) u89 89),Z159⟩,⟨Z897,Z4654,Z897,Z897⟩,⟨(R u96 Z1658 96),Z5564,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2386 112),Z6614,(R u112 Z2386 112),(R u112 Z2386 112)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3712,(R Z7411 u85 85),(R (R Z323 u3 3) u5 5)⟩,⟨Z1138,Z4816,Z1138,Z1138⟩,⟨(R u118 Z1953 118),(R Z5964 u74 74),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u116 (R Z2680 u114 114) 116),Z6797,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨Z518,Z4018,(R Z7581 u89 89),Z518⟩,⟨Z1321,Z5001,Z1321,Z1321⟩,⟨(R u112 Z2067 112),Z6154,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2994 u114 114),(R Z6948 u89 89),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨Z667,Z4350,Z667,Z667⟩,⟨(R u32 Z1521 32),Z5236,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2237,Z6349,Z2237,Z2237⟩,⟨Z3326,Z7092,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z186,Z3553,(R Z7296 u89 89),Z186⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4733,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1809,Z5704,Z1809,Z1809⟩,⟨(R u112 Z2428 112),Z6723,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨Z344,Z3782,(R Z7440 u89 89),Z344⟩,⟨Z1172,Z4875,Z1172,Z1172⟩,⟨Z1981,Z6016,Z1981,Z1981⟩,⟨(R u118 (R Z2786 u114 114) 118),(R Z6825 u85 85),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z557,Z4098,(R (R Z7639 u85 85) u89 89),Z557⟩,⟨Z1377,Z5064,Z1377,Z1377⟩,⟨Z2119,(R (R Z6192 u74 74) u89 89),Z2119,Z2119⟩,⟨(R u123 (R Z3051 u115 115) 123),(R Z6978 u85 85),(R u123 (R Z3051 u115 115) 123),(R u123 (R Z3051 u115 115) 123)⟩⟩,⟨⟨Z706,Z4418,Z706,Z706⟩,⟨(R u96 Z1559 96),Z5267,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2279 112),(R Z6402 u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3375,(R Z7121 u89 89),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z261,Z3619,Z7324,Z261⟩,⟨(R Z1014 u52 52),Z4756,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u98 Z1848 98),Z5749,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u48 Z2467 48),(R Z6749 u74 74),(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z379,Z3862,Z7494,Z379⟩,⟨(R u32 Z1206 32),Z4919,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2013,(R Z6058 u89 89),Z2013,Z2013⟩,⟨(R Z2835 u115 115),(R Z6889 u85 85),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z600,Z4170,(R Z7705 u89 89),Z600⟩,⟨(R u32 Z1425 32),Z5126,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2162 u34 34),Z6244,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u61 (R (R Z3130 u53 53) u57 57) 61),(R Z7039 u74 74),(R u61 (R (R Z3130 u53 53) u57 57) 61),(R u61 (R (R Z3130 u53 53) u57 57) 61)⟩⟩,⟨⟨Z747,Z4486,Z747,Z747⟩,⟨(R u96 Z1601 96),Z5309,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u61 Z2312 61),(R Z6458 u85 85),(R u61 Z2312 61),(R u61 Z2312 61)⟩,⟨Z3420,(R Z7179 u74 74),Z3420,Z3420⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40866 ok40866)
