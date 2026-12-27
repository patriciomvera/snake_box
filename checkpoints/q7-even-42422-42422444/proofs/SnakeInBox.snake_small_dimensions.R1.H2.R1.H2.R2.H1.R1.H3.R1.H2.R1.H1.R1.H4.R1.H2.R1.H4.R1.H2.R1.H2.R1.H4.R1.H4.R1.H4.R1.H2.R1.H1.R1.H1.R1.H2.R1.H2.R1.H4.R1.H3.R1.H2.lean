import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s40408 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195173) (lf 9003056021156922195982) (lf 90117)) (node (lf 3154436111) (lf 9371702679952213475356) (lf 9076843034835289964626) (lf 3154436111)) (node (lf 14631403723) (lf 8855392031758801862734) (lf 14631403723) (lf 14631403723)) (node (lf 16443547845) (lf 747674513084563468) (lf 16443547845) (lf 16443547845))) (node (node (lf 9961593097067841052682) (lf 3277139) (lf 7231862351899992031258) (lf 9961593097067841052682)) (node (lf 1499191) (lf 7895990176750040891422) (lf 1499191) (lf 1499191)) (node (lf 14027399313) (lf 725162012774154252) (lf 14027399313) (lf 14027399313)) (node (lf 131956832059566) (lf 945853787410153522) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 50029859659787) (lf 3539327) (lf 9076680879959936892964) (lf 50029859659787)) (node (lf 1126004373065261234) (lf 9371783751342576058408) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 8191327264458147414166) (lf 1157540563022135318) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775308983) (lf 9076491715581447454732) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 125355869667493) (lf 7526974227183351070744) (lf 8560181060790966075442) (lf 125355869667493)) (node (lf 1515681) (lf 9371909858729212428340) (lf 1515681) (lf 1515681)) (node (lf 14832853149) (lf 137450900168754) (lf 14832853149) (lf 14832853149)) (node (lf 1056893) (lf 8559964868217642598414) (lf 1056893) (lf 1056893)))) (node (node (node (lf 891803995751956616) (lf 3244331) (lf 7305649325995941199894) (lf 891803995751956616)) (node (lf 7583703081) (lf 9371765730346996776988) (lf 7583703081) (lf 7583703081)) (node (lf 14027432133) (lf 9372081013107238862932) (lf 14027432133) (lf 14027432133)) (node (lf 62129453998121) (lf 891790800672309262) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7674638256168252850316) (lf 3473761) (lf 7305712378589747757082) (lf 7674638256168252850316)) (node (lf 135802102669463) (lf 7896044219945569435678) (lf 135802102669463) (lf 135802102669463)) (node (lf 1744981) (lf 1044923633632083980) (lf 1744981) (lf 1744981)) (node (lf 16846348531) (lf 1107994369112064070) (lf 16846348531) (lf 16846348531))) (node (node (lf 1286173) (lf 7895909104260166680592) (lf 9003056033251550101540) (lf 1286173)) (node (lf 12685107357) (lf 9371900844932887904296) (lf 12685107357) (lf 12685107357)) (node (lf 14564384981) (lf 891801247240732698) (lf 14564384981) (lf 14564384981)) (node (lf 113643749955258445950943288) (lf 8560036924712169029644) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 57727112241189) (lf 7527046284777389129752) (lf 9076897060438632464434) (lf 57727112241189)) (node (lf 116561924391109) (lf 7896161326730020814902) (lf 116561924391109) (lf 116561924391109)) (node (lf 6375989279) (lf 137452108128324) (lf 6375989279) (lf 6375989279)) (node (lf 3326211) (lf 6567779558648170446862) (lf 3326211) (lf 3326211)))) (node (node (node (lf 122891) (lf 3522871) (lf 909824991330451478) (lf 122891)) (node (lf 102816619602099) (lf 8043699236229295472668) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027448519) (lf 16778535041) (lf 14027448519) (lf 14027448519)) (node (lf 9150666052579048063176) (lf 738675010411200538) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 47832447049751) (lf 3178869) (lf 945866982757646362) (lf 47832447049751)) (node (lf 3825655833) (lf 9371873817837565493278) (lf 3825655833) (lf 3825655833)) (node (lf 14295916741) (lf 1157515273717448718) (lf 14295916741) (lf 14295916741)) (node (lf 139104933028083) (lf 137455463366774) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 34636696838159) (lf 7379472327789397770256) (lf 9076680881059448520742) (lf 34636696838159)) (node (lf 8523341871) (lf 9372026947921477763116) (lf 8523341871) (lf 8523341871)) (node (lf 138003542139091) (lf 891802896977936420) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067032763) (lf 9002893890470824935436) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 128104984289417) (lf 8855364980474223640600) (lf 9076743947946906239044) (lf 128104984289417)) (node (lf 44535120453701) (lf 8043699252721969889338) (lf 44535120453701) (lf 44535120453701)) (node (lf 761937) (lf 141301338685522) (lf 761937) (lf 761937)) (node (lf 3408145) (lf 9076545759876487626766) (lf 3408145) (lf 3408145)))) (node (node (node (lf 112711552868493) (lf 3211591) (lf 1126008768560676886) (lf 112711552868493)) (node (lf 11363716799950966136882) (lf 9298140883638609985564) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 7583965263) (lf 141300532838470) (lf 7583965263) (lf 7583965263)) (node (lf 138554573095116) (lf 945846090828759076) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 1253401) (lf 3506553) (lf 9002758795676143108132) (lf 1253401)) (node (lf 16711622825) (lf 9372062969021915398174) (lf 16711622825) (lf 16711622825)) (node (lf 47834326425623) (lf 1157559254183215118) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827109511255) (lf 7231799293808627335180) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 270353) (lf 9371846788543219826704) (lf 1126015366704283686) (lf 270353)) (node (lf 499761) (lf 9298113871936450363438) (lf 499761) (lf 499761)) (node (lf 8191345281055680184474) (lf 945847192018108454) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599005) (lf 9076743917160580661260) (lf 16980599005) (lf 16980599005))) (node (node (lf 483339) (lf 7526983236581629083676) (lf 9003056051943247773766) (lf 483339)) (node (lf 128106595147913) (lf 9298113886230101524552) (lf 128106595147913) (lf 128106595147913)) (node (lf 2105561) (lf 1108000965712068690) (lf 2105561) (lf 2105561)) (node (lf 3244315) (lf 1126007668512161806) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 4630814725) (lf 3162407) (lf 1126034056791621646) (lf 4630814725)) (node (lf 12819226791) (lf 8043555121041219354652) (lf 1126035160866668626) (lf 12819226791)) (node (lf 51132458639373) (lf 9372026966613175435342) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577798375) (lf 111060070760460) (lf 16577798375) (lf 16577798375))) (node (node (lf 13892837519) (lf 3391829) (lf 8560027925209495666714) (lf 13892837519)) (node (lf 34638307680295) (lf 6863008537417445982238) (lf 34638307680295) (lf 34638307680295)) (node (lf 1522266157846528083) (lf 747686058225090572) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1657395039200477232) (lf 137450899963954) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 10404368998033204142090) (lf 6715299469142098378768) (lf 8560181053094384680996) (lf 10404368998033204142090)) (node (lf 1126004372998078618) (lf 8855337967672552390696) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9076798001593970114710) (lf 1157559254720086038) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9372063017957968363734) (lf 7305649320498383061004) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 30239724216359) (lf 6198817661073102192664) (lf 945866984368259122) (lf 30239724216359)) (node (lf 2105505) (lf 8043618185729653817398) (lf 2105505) (lf 2105505)) (node (lf 16980353229) (lf 111063828299809) (lf 16980353229) (lf 16980353229)) (node (lf 2105597) (lf 6051225688587089690638) (lf 2105597) (lf 2105597)))) (node (node (node (lf 11342651529) (lf 3359023) (lf 9002749780780306956310) (lf 11342651529)) (node (lf 16174686383) (lf 8043618171436002656284) (lf 16174686383) (lf 16174686383)) (node (lf 13758931085) (lf 9372062999808240975958) (lf 13758931085) (lf 13758931085)) (node (lf 1621357445551554600) (lf 1098956383531728910) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 14295474329) (lf 3178857) (lf 1125997773712670746) (lf 14295474329)) (node (lf 135801968418983) (lf 9297996769550045495326) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327672045651) (lf 1107962482066202636) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315699) (lf 134153975693428) (lf 16846315699) (lf 16846315699))) (node (node (lf 10478164998020239958028) (lf 6715326490739862650896) (lf 1126034058268016676) (lf 10478164998020239958028)) (node (lf 16980091061) (lf 9371909852132142661672) (lf 16980091061) (lf 16980091061)) (node (lf 14564368585) (lf 945844442769276954) (lf 14564368585) (lf 14564368585)) (node (lf 136905775554793) (lf 7231925394598193938444) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10920940896786848227364) (lf 9297978751853001097240) (lf 7748524331441874059332) (lf 10920940896786848227364)) (node (lf 1630279) (lf 8855401025763917086774) (lf 1630279) (lf 1630279)) (node (lf 17114587355) (lf 141300801781830) (lf 17114587355) (lf 17114587355)) (node (lf 3449251) (lf 7748371179367729233934) (lf 3449251) (lf 3449251)))) (node (node (node (lf 15944059559941) (lf 3408193) (lf 1125997773444235286) (lf 15944059559941)) (node (lf 1089973376620331187) (lf 8855364982673246896156) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 113813078204559) (lf 141296774742030) (lf 113813078204559) (lf 113813078204559)) (node (lf 9150666052579047833768) (lf 891797397742075930) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1252047979033116695) (lf 3342709) (lf 137452510724122) (lf 1252047979033116695)) (node (lf 8120639541) (lf 9298113863140357341214) (lf 8120639541) (lf 8120639541)) (node (lf 14832804037) (lf 882794047180668942) (lf 14832804037) (lf 14832804037)) (node (lf 139104933028021) (lf 6124958620587021942796) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 86441664369572614550765582) (lf 7895990169053459496976) (lf 8560181054193896308774) (lf 86441664369572614550765582)) (node (lf 12819325087) (lf 7896026214343152943150) (lf 12819325087) (lf 12819325087)) (node (lf 138003542139035) (lf 945846092506480676) (lf 138003542139035) (lf 138003542139035)) (node (lf 1144052860663513306) (lf 7748524300655548481548) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 8560081976655523119240) (lf 9371900836136794882072) (lf 1126027463345635396) (lf 8560081976655523119240)) (node (lf 57730333745223) (lf 8855419042361449857082) (lf 57730333745223) (lf 57730333745223)) (node (lf 663585) (lf 141302815080552) (lf 663585) (lf 663585)) (node (lf 3522833) (lf 909824990793580558) (lf 3522833) (lf 3522833)))) (node (node (node (lf 112161729937549) (lf 3342663) (lf 1107996569074843670) (lf 112161729937549)) (node (lf 134702591025331) (lf 9372062967922403770396) (lf 134702591025331) (lf 134702591025331)) (node (lf 5436448785) (lf 17248632968) (lf 5436448785) (lf 5436448785)) (node (lf 138553767592108) (lf 137449960439844) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 1261056277933719577) (lf 3391869) (lf 7305712384087305895972) (lf 1261056277933719577)) (node (lf 4094124059) (lf 8855220874082240544808) (lf 4094124059) (lf 4094124059)) (node (lf 103367511432038939215151126) (lf 725164212468531222) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1684415537923154006) (lf 8559964867118130970636) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1319057) (lf 8855391997673941401616) (lf 9076897053841562697766) (lf 1319057)) (node (lf 1056817) (lf 9298122879135705120814) (lf 1056817) (lf 1056817)) (node (lf 6241869901) (lf 1157560355305472038) (lf 6241869901) (lf 6241869901)) (node (lf 1720445434923302974) (lf 1126027459587538956) (lf 1720445434923302974) (lf 1720445434923302974))) (node (node (lf 3020201997) (lf 8043492070646436053020) (lf 1126034060549718086) (lf 3020201997)) (node (lf 119310502109321) (lf 9298122893429356281928) (lf 119310502109321) (lf 119310502109321)) (node (lf 9445732885817342951584) (lf 1157559260223012968) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3375389) (lf 9002902898769591320590) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1368201) (lf 3309863) (lf 7231817313704694988822) (lf 1368201)) (node (lf 1450033) (lf 8043564128240474112028) (lf 1126035163148370036) (lf 1450033)) (node (lf 14027432139) (lf 9150548947436481200212) (lf 14027432139) (lf 14027432139)) (node (lf 1892551) (lf 1107962483274858508) (lf 1892551) (lf 1892551))) (node (node (lf 44531361898509) (lf 3424599) (lf 7231871359099246788634) (lf 44531361898509)) (node (lf 65424633258007) (lf 7822239229252087496734) (lf 65424633258007) (lf 65424633258007)) (node (lf 120410953392339) (lf 891801246301208588) (lf 120410953392339) (lf 120410953392339)) (node (lf 1974481) (lf 1044942874817134660) (lf 1974481) (lf 1974481))) (node (node (lf 120407194837147) (lf 7895891089861657165840) (lf 945866983428735012) (lf 120407194837147)) (node (lf 8389107771) (lf 9371864816135868874792) (lf 8389107771) (lf 8389107771)) (node (lf 8120901719) (lf 738678859909857306) (lf 8120901719) (lf 8120901719)) (node (lf 9372063017957162926262) (lf 9002749775282748817420) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 100617059377319) (lf 7600770210677578252312) (lf 137452510920754) (lf 100617059377319)) (node (lf 46734143692805) (lf 7896107283534492270646) (lf 46734143692805) (lf 46734143692805)) (node (lf 6376087639) (lf 945863684692525124) (lf 6376087639) (lf 6376087639)) (node (lf 3187075) (lf 7305604285601620901902) (lf 3187075) (lf 3187075)))) (node (node (node (lf 110511187435657) (lf 3227955) (lf 7305658333195195957270) (lf 110511187435657)) (node (lf 16174686377) (lf 9371783744745506291740) (lf 16174686377) (lf 16174686377)) (node (lf 44535523106831) (lf 9372063014101892137072) (lf 44535523106831) (lf 44535523106831)) (node (lf 136904835915945) (lf 747680010642702358) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14228357272) (lf 3285391) (lf 8560172040397571784730) (lf 14228357272)) (node (lf 7010591510958326464662) (lf 7896107270340352737310) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12544308438262711230546) (lf 137449759145996) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 68727597867093) (lf 1098993766927073362) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 8117414157133615939724) (lf 7822131135164449013776) (lf 909824992404193318) (lf 8117414157133615939724)) (node (lf 1564735) (lf 9372080988917983051816) (lf 1564735) (lf 1564735)) (node (lf 14564270233) (lf 1098966830100152346) (lf 14564270233) (lf 14564270233)) (node (lf 9445854497302812360920) (lf 8560090967907697573900) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 128104447402149) (lf 7822320290746845429784) (lf 1126008771647684676) (lf 128104447402149)) (node (lf 179226167279687) (lf 9371927874227233570870) (lf 179226167279687) (lf 179226167279687)) (node (lf 14967038111) (lf 1157540566243360838) (lf 14967038111) (lf 14967038111)) (node (lf 3383707) (lf 1125990076325855246) (lf 3383707) (lf 3383707)))) (node (node (node (lf 42333143965709) (lf 3522881) (lf 8560172038198548529174) (lf 42333143965709)) (node (lf 1482805) (lf 8855392004271011168284) (lf 1482805) (lf 1482805)) (node (lf 14966972615) (lf 90170759118884) (lf 14966972615) (lf 14966972615)) (node (lf 16175112365) (lf 1098962980601495578) (lf 16175112365) (lf 16175112365))) (node (node (lf 12282175639) (lf 3277175) (lf 9076897047244492931098) (lf 12282175639)) (node (lf 12416639157) (lf 9298122870339612098590) (lf 12416639157) (lf 12416639157)) (node (lf 1761367) (lf 111060204134414) (lf 1761367) (lf 1761367)) (node (lf 139104664330421) (lf 909805199449767948) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7010483411371519295630) (lf 9371765723749927010320) (lf 945866983562952742) (lf 7010483411371519295630)) (node (lf 17114325175) (lf 7600959373956556062766) (lf 17114325175) (lf 17114325175)) (node (lf 138003676356811) (lf 882796790993436705) (lf 138003676356811) (lf 138003676356811)) (node (lf 1144052310303523002) (lf 1126008767889588236) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 3959808045) (lf 9372026936926361485336) (lf 1044946177512767558) (lf 3959808045)) (node (lf 12101532535098593321030) (lf 9372026955618059157562) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1827025) (lf 135253487173665) (lf 1827025) (lf 1827025)) (node (lf 3326231) (lf 9076599803072016171022) (lf 3326231) (lf 3326231)))) (node (node (node (lf 25840603766799) (lf 3457357) (lf 1126015365630541846) (lf 25840603766799)) (node (lf 134702322573477) (lf 7822176178857304195102) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027448525) (lf 141302814539880) (lf 14027448525) (lf 14027448525)) (node (lf 17114734799) (lf 945847190340386854) (lf 17114734799) (lf 17114734799))) (node (node (lf 14564139161) (lf 3506557) (lf 9002812838871671652388) (lf 14564139161)) (node (lf 11584834534455804051482) (lf 7379517376979811090472) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 135804250415303) (lf 801729254424723478) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204444672243) (lf 6051225687487578062860) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1315079681447624741) (lf 9372026932528314974224) (lf 909834888814297138) (lf 1315079681447624741)) (node (lf 1564849) (lf 9372026949020989390894) (lf 1564849) (lf 1564849)) (node (lf 8389369941) (lf 891810593559330866) (lf 8389369941) (lf 8389369941)) (node (lf 140204578889919) (lf 5682272792713718054926) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 11879686285) (lf 9371657643955939688476) (lf 1108000970611015762) (lf 11879686285)) (node (lf 7969930299079227113608) (lf 9298276015816687157320) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16242229476) (lf 1157560360539963508) (lf 16242229476) (lf 16242229476)) (node (lf 3490077) (lf 1044946173754671118) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1630351) (lf 3457321) (lf 1125984579304505366) (lf 1630351)) (node (lf 3288703017) (lf 7822239228152575868956) (lf 3288703017) (lf 3288703017)) (node (lf 112713566560397) (lf 9150666041026793046100) (lf 112713566560397) (lf 112713566560397)) (node (lf 15503777959) (lf 738668413341433870) (lf 15503777959) (lf 15503777959))) (node (node (lf 79724190736521) (lf 3318163) (lf 8560036932408750424090) (lf 79724190736521)) (node (lf 101717107957927) (lf 7379535385880762466334) (lf 101717107957927) (lf 101717107957927)) (node (lf 119861130461395) (lf 111060070703116) (lf 119861130461395) (lf 119861130461395)) (node (lf 16577896691) (lf 111063963074630) (lf 16577896691) (lf 16577896691))) (node (node (lf 119857371906203) (lf 6715317483540607893520) (lf 137452510806052) (lf 119857371906203)) (node (lf 8389107757) (lf 9371873823335123632168) (lf 8389107757) (lf 8389107757)) (node (lf 5973385241) (lf 801725404724740122) (lf 5973385241) (lf 5973385241)) (node (lf 66528440393817) (lf 7231871351402665394188) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1035927981531660455) (lf 9297870665461944008728) (lf 1126015367509590066) (lf 1035927981531660455)) (node (lf 1459212463588810756) (lf 9371846809433940754486) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 6376054863) (lf 1107993268392067105) (lf 6376054863) (lf 6376054863)) (node (lf 3260675) (lf 9002704740385986658318) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1006739467) (lf 3391797) (lf 9076545764274534137878) (lf 1006739467)) (node (lf 1378133375436881971) (lf 7896107269240841109532) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 12322848423588720590862) (lf 13557309569) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 128108474212521) (lf 945838394247364630) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1237015) (lf 3457393) (lf 7748524308352129875994) (lf 1237015)) (node (lf 9076653869361651826838) (lf 7896125284738862252062) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564368595) (lf 725164211931660302) (lf 14564368595) (lf 14564368595)) (node (lf 1675407239156768852) (lf 1108013060809736296) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 52228882915351) (lf 7379454313390888255504) (lf 909834888008990758) (lf 52228882915351)) (node (lf 8523341883) (lf 7527172396562072010796) (lf 8523341883) (lf 8523341883)) (node (lf 52232909905947) (lf 137449759260698) (lf 52232909905947) (lf 52232909905947)) (node (lf 9445854496202495295672) (lf 7305793435686459179020) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 128104984289445) (lf 7896125281440327368728) (lf 1107996572161851460) (lf 128104984289445)) (node (lf 14430052551) (lf 9372062982216054931510) (lf 14430052551) (lf 14430052551)) (node (lf 778333) (lf 1157560357452955718) (lf 778333) (lf 778333)) (node (lf 3244303) (lf 909818393723715598) (lf 3244303) (lf 3244303)))) (node (node (node (lf 42334217805837) (lf 3260741) (lf 909835986446893078) (lf 42334217805837)) (node (lf 64325255864357) (lf 9298122869240100470812) (lf 64325255864357) (lf 64325255864357)) (node (lf 8191291231262545068174) (lf 107761266884641) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980418765) (lf 801730902752641060) (lf 16980418765) (lf 16980418765))) (node (node (lf 14429708439) (lf 3408249) (lf 7305658340891777351716) (lf 14429708439)) (node (lf 12416622761) (lf 9298140884738121613342) (lf 12416622761) (lf 12416622761)) (node (lf 52232641470535) (lf 945844441963970574) (lf 52232641470535) (lf 52232641470535)) (node (lf 9150688575524852891828) (lf 9076437672385918910476) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1318945) (lf 7600959357463881646096) (lf 137452510822438) (lf 1318945)) (node (lf 516157) (lf 9371846805035894243374) (lf 516157) (lf 516157)) (node (lf 120410684874907) (lf 891803996489564198) (lf 120410684874907) (lf 120410684874907)) (node (lf 14020102025498824769596) (lf 1107996568403755020) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 368651) (lf 6346391615862070296604) (lf 8560235114981610897478) (lf 368651)) (node (lf 128106595147973) (lf 8855365006862502707272) (lf 128106595147973) (lf 128106595147973)) (node (lf 1810641) (lf 17249026250) (lf 1810641) (lf 1810641)) (node (lf 3473689) (lf 7748515294555805351950) (lf 3473689) (lf 3473689)))) (node (node (node (lf 43432789794827) (lf 3457359) (lf 9076897045045469675542) (lf 43432789794827)) (node (lf 12685058213) (lf 7527046288075924013086) (lf 12685058213) (lf 12685058213)) (node (lf 14027432137) (lf 141303754063990) (lf 14027432137) (lf 14027432137)) (node (lf 15503843503) (lf 137450094657574) (lf 15503843503) (lf 15503843503))) (node (node (lf 32437673631771) (lf 3408255) (lf 909834887874773028) (lf 32437673631771)) (node (lf 138001528610995) (lf 9150404808059149271080) (lf 138001528610995) (lf 138001528610995)) (node (lf 118211661586583) (lf 1157533965952270358) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204444672215) (lf 7305604284502109274124) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 99517413531813) (lf 6198808653873847435288) (lf 9076680887656518287410) (lf 99517413531813)) (node (lf 1548465) (lf 8043618184630142189620) (lf 1548465) (lf 1548465)) (node (lf 8389369885) (lf 1157540564901183538) (lf 8389369885) (lf 8389369885)) (node (lf 17114783935) (lf 7231799294908138962958) (lf 17114783935) (lf 17114783935))) (node (node (lf 12684992653) (lf 7822176177757792567324) (lf 137454524383336) (lf 12684992653)) (node (lf 8560262142083443753096) (lf 9150548943038434689100) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638241445) (lf 639588122027474956) (lf 15638241445) (lf 15638241445)) (node (lf 3440927) (lf 8560235084195285319694) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 17314168836) (lf 3260709) (lf 9076842997451894620174) (lf 17314168836)) (node (lf 11142112670088899641358) (lf 6862963500321660567580) (lf 1126027464285159506) (lf 11142112670088899641358)) (node (lf 14631420107) (lf 9298122896727891165262) (lf 14631420107) (lf 14631420107)) (node (lf 16443547813) (lf 801717708613107724) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961593105863934074890) (lf 3293523) (lf 7305649328194964455450) (lf 9961593105863934074890)) (node (lf 31339772796951) (lf 9297942726354516951070) (lf 31339772796951) (lf 31339772796951)) (node (lf 16174948497) (lf 1157507577001721868) (lf 16174948497) (lf 16174948497)) (node (lf 139654084542638) (lf 1044932979212484658) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 50031738740763) (lf 5756068777307456864272) (lf 1126007669988556836) (lf 50031738740763)) (node (lf 9224227824150620029082) (lf 7600959370658021179432) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9076798002144061571222) (lf 1044923634303172630) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 135805995245751) (lf 6125057699778824273932) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 125356406538405) (lf 7822122132363240767512) (lf 9002902918560800620594) (lf 125356406538405)) (node (lf 2105529) (lf 9372026952319524274228) (lf 2105529) (lf 2105529)) (node (lf 14832804045) (lf 141304022843442) (lf 14832804045) (lf 14832804045)) (node (lf 1056889) (lf 9002686725987477143566) (lf 1056889) (lf 1056889)))) (node (node (node (lf 10268844169) (lf 3260715) (lf 909817294748942358) (lf 10268844169)) (node (lf 7583703057) (lf 7379535384781250838556) (lf 7583703057) (lf 7583703057)) (node (lf 114912724033677) (lf 9150666042126304673878) (lf 114912724033677) (lf 114912724033677)) (node (lf 66527500509225) (lf 111060204978190) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7674638256168252850312) (lf 3490145) (lf 909824991598886938) (lf 7674638256168252850312)) (node (lf 105015642841255) (lf 8043618172535514284062) (lf 105015642841255) (lf 105015642841255)) (node (lf 48933972369477) (lf 1098955282677243916) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577880275) (lf 137452242141254) (lf 16577880275) (lf 16577880275))) (node (node (lf 33537051025421) (lf 8043483056850111528976) (lf 9076843009546522525732) (lf 33537051025421)) (node (lf 16980091067) (lf 8855401018067335692328) (lf 16980091067) (lf 16980091067)) (node (lf 14564384969) (lf 1157533966220705818) (lf 14564384969) (lf 14564384969)) (node (lf 113643749955258445950812216) (lf 9002758782482003574796) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 57727649128487) (lf 7895981166252251250712) (lf 1126034059207540786) (lf 57727649128487)) (node (lf 125358017413317) (lf 9150539923744552026166) (lf 125358017413317) (lf 125358017413317)) (node (lf 8523603999) (lf 137452107866180) (lf 8523603999) (lf 8523603999)) (node (lf 3350935) (lf 7231862345302922264590) (lf 3350935) (lf 3350935)))) (node (node (node (lf 221195) (lf 3391803) (lf 7748434234160559046678) (lf 221195)) (node (lf 133602945179827) (lf 9371864809538799108124) (lf 133602945179827) (lf 133602945179827)) (node (lf 114912858267791) (lf 88520082391052) (lf 114912858267791) (lf 114912858267791)) (node (lf 9150666052579048063144) (lf 747682209665957914) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1252030385236410391) (lf 3195253) (lf 1044946174559977498) (lf 1252030385236410391)) (node (lf 8120639543) (lf 7896161313535881281566) (lf 8120639543) (lf 8120639543)) (node (lf 16443416787) (lf 1157516373229092878) (lf 16443416787) (lf 16443416787)) (node (lf 134706483601589) (lf 5534662810227242549260) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 86441664234464075638292494) (lf 7600833256674315042832) (lf 1126007670122774566) (lf 86441664234464075638292494)) (node (lf 8523341855) (lf 9372062976718496792620) (lf 8523341855) (lf 8523341855)) (node (lf 121510733439131) (lf 1157533966891794468) (lf 121510733439131) (lf 121510733439131)) (node (lf 140204578857179) (lf 9076680866765797359628) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 128105521160329) (lf 7896161310237346398232) (lf 1126015368717549636) (lf 128105521160329)) (node (lf 48933166964805) (lf 8043708259921224646714) (lf 48933166964805) (lf 48933166964805)) (node (lf 729169) (lf 127556905664545) (lf 729169) (lf 729169)) (node (lf 3440913) (lf 1125991175837499406) (lf 3440913) (lf 3440913)))) (node (node (node (lf 112711552966797) (lf 3227975) (lf 945866982489210902) (lf 112711552966797)) (node (lf 11363716799950966136868) (lf 9371927859933582409756) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 5436465169) (lf 13557104673) (lf 5436465169) (lf 5436465169)) (node (lf 138554573095084) (lf 1044925282631090212) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 1261038684137005078) (lf 3187075) (lf 9076545771971115532324) (lf 1261038684137005078)) (node (lf 16711622809) (lf 9372080983420424912926) (lf 16711622809) (lf 16711622809)) (node (lf 65426781003799) (lf 1157560353694859278) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827109511223) (lf 7305586270103599759372) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1319071) (lf 7600977371862391160848) (lf 9003056034351061729318) (lf 1319071)) (node (lf 1056829) (lf 9371900848231422787630) (lf 1056829) (lf 1056829)) (node (lf 9224371956933029675162) (lf 1157540564095877158) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445872513900345000124) (lf 1126015364959453196) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1342104577880981514) (lf 7600770212876601507868) (lf 9076843028238220197958) (lf 1342104577880981514)) (node (lf 128107132035269) (lf 9371900862525073948744) (lf 128107132035269) (lf 128107132035269)) (node (lf 1777825) (lf 1157560358258262098) (lf 1777825) (lf 1777825)) (node (lf 3277083) (lf 909835985910022158) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1170973288927690757) (lf 3211559) (lf 1126035156303265806) (lf 1170973288927690757)) (node (lf 11745419407) (lf 9297933718055750565916) (lf 9076897090125446414440) (lf 11745419407)) (node (lf 12249052440094493409292) (lf 9372062995410194464846) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 15638257863) (lf 945832896689225740) (lf 15638257863) (lf 15638257863))) (node (node (lf 13892968591) (lf 3424597) (lf 9002749782979330211866) (lf 13892968591)) (node (lf 34638307680279) (lf 7379517371482252951582) (lf 34638307680279) (lf 34638307680279)) (node (lf 185823237144659) (lf 801729253753634828) (lf 185823237144659) (lf 185823237144659)) (node (lf 13577380161131920359472) (lf 891820487486259268) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 10404369013426366930954) (lf 7379382255796850196496) (lf 9002902910864219226148) (lf 10404369013426366930954)) (node (lf 4094124085) (lf 9150485872852442087464) (lf 4094124085) (lf 4094124085)) (node (lf 1777753) (lf 1107974029086474262) (lf 1777753) (lf 1777753)) (node (lf 9372063017957968363702) (lf 909817294077853708) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 161631296618535) (lf 6420178589958019465240) (lf 1044946176170590258) (lf 161631296618535)) (node (lf 9445588753034933305504) (lf 8855274924974350483510) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832738461) (lf 111063829061700) (lf 14832738461) (lf 14832738461)) (node (lf 2105593) (lf 6125012664882062114830) (lf 2105593) (lf 2105593)))) (node (node (node (lf 13490135177) (lf 3457327) (lf 9076536757075279380502) (lf 13490135177)) (node (lf 11879686313) (lf 8855274910680699322396) (lf 11879686313) (lf 11879686313)) (node (lf 14832738445) (lf 9372081014206750490710) (lf 14832738445) (lf 14832738445)) (node (lf 1621361843598065704) (lf 1107963582786486286) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 14295670937) (lf 3211625) (lf 7305793443383040573466) (lf 14295670937)) (node (lf 135801968418967) (lf 9371783745845017919518) (lf 135801968418967) (lf 135801968418967)) (node (lf 64327135158341) (lf 1107974028415385612) (lf 64327135158341) (lf 64327135158341)) (node (lf 16309182643) (lf 135253487321206) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537361549) (lf 6862900443329807499280) (lf 1126035157779660836) (lf 10537361549)) (node (lf 12684992669) (lf 9298239969427482083368) (lf 12684992669) (lf 12684992669)) (node (lf 16711885013) (lf 1157540563290570778) (lf 16711885013) (lf 16711885013)) (node (lf 136905775554777) (lf 7305712370893166362636) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 97318121824421) (lf 9371765728147973521432) (lf 8560181070686570725444) (lf 97318121824421)) (node (lf 47834058006599) (lf 9150548930943806783542) (lf 47834058006599) (lf 47834058006599)) (node (lf 14967070879) (lf 945864778902454305) (lf 14967070879) (lf 14967070879)) (node (lf 3482023) (lf 8560027918612425900046) (lf 3482023) (lf 3482023)))) (node (node (node (lf 24740152582149) (lf 3440961) (lf 7305793441184017317910) (lf 24740152582149)) (node (lf 133053122248883) (lf 9298086840443081441308) (lf 133053122248883) (lf 133053122248883)) (node (lf 14966972619) (lf 88520753479702) (lf 14966972619) (lf 14966972619)) (node (lf 9150666052578913616040) (lf 111061010284570) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10671562903) (lf 3162487) (lf 8560235090792355086362) (lf 10671562903)) (node (lf 3825541145) (lf 9371900839435329765406) (lf 3825541145) (lf 3825541145)) (node (lf 16443482325) (lf 882783600947789838) (lf 16443482325) (lf 16443482325)) (node (lf 136905641205973) (lf 6567680478356856487948) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 87421577519247) (lf 7379517363785671557136) (lf 9002902911963730853926) (lf 87421577519247)) (node (lf 17114325179) (lf 9150404811357684154414) (lf 17114325179) (lf 17114325179)) (node (lf 122610245066955) (lf 1044925282161328164) (lf 122610245066955) (lf 122610245066955)) (node (lf 1144052860663513274) (lf 8560181039900245147660) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 8560118005452542083208) (lf 8855401009271242670104) (lf 1126034060415500356) (lf 8560118005452542083208)) (node (lf 57729796874309) (lf 9150566947541339553850) (lf 57729796874309) (lf 57729796874309)) (node (lf 106390194915959185433296928) (lf 134153975898228) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3211543) (lf 7748434229762512535566) (lf 3211543) (lf 3211543)))) (node (node (node (lf 112161730035853) (lf 3408201) (lf 137452510691350) (lf 112161730035853)) (node (lf 12685058227) (lf 9372080982320913285148) (lf 12685058227) (lf 12685058227)) (node (lf 7583965257) (lf 115459526557778) (lf 7583965257) (lf 7583965257)) (node (lf 17114734823) (lf 882796795557085222) (lf 17114734823) (lf 17114734823))) (node (node (lf 10268893321) (lf 3416479) (lf 909824992269975588) (lf 10268893321)) (node (lf 34638576115739) (lf 9150368779262130241576) (lf 34638576115739) (lf 34638576115739)) (node (lf 103367511432038939215052822) (lf 738678859641421846) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1684415537923153974) (lf 9002686724887965515788) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1351717) (lf 9371900831738748370960) (lf 1126034058402234406) (lf 1351717)) (node (lf 96718788214909369626001440) (lf 9371909855430677545006) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369947) (lf 137450094862374) (lf 8389369947) (lf 8389369947)) (node (lf 14093889002893308837950) (lf 9076897039547911536652) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 4094009357) (lf 8855148809891132719132) (lf 1126035160061362246) (lf 4094009357)) (node (lf 128106595131529) (lf 9150666034429723279432) (lf 128106595131529) (lf 128106595131529)) (node (lf 1892581) (lf 1157560359734657128) (lf 1892581) (lf 1892581)) (node (lf 3391773) (lf 9076689875064563744782) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1630345) (lf 3326247) (lf 7305604289999667413014) (lf 1630345)) (node (lf 3288719401) (lf 9297942725255005323292) (lf 3288719401) (lf 3288719401)) (node (lf 114912724082829) (lf 9298122900026426048596) (lf 114912724082829) (lf 114912724082829)) (node (lf 1892519) (lf 137448349827084) (lf 1892519) (lf 1892519))) (node (node (lf 82209907429036952849072140) (lf 3359067) (lf 7305658335394219212826) (lf 82209907429036952849072140)) (node (lf 65425170161703) (lf 7896026205547059920926) (lf 65425170161703) (lf 65425170161703)) (node (lf 133605361361107) (lf 1157533965281181708) (lf 133605361361107) (lf 133605361361107)) (node (lf 1974449) (lf 1098986070345678916) (lf 1974449) (lf 1974449))) (node (node (lf 120409073885339) (lf 9297843639466133225488) (lf 1044946175231066148) (lf 120409073885339)) (node (lf 4094074909) (lf 7822347321140702724136) (lf 4094074909) (lf 4094074909)) (node (lf 5973401625) (lf 747686059164614682) (lf 5973401625) (lf 5973401625)) (node (lf 9372058511608756486326) (lf 9076536751577721241612) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 11745435815) (lf 7822131139562495524888) (lf 8560235103986494619698) (lf 11745435815)) (node (lf 1459212463857270853) (lf 8855337975369133785142) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6376087631) (lf 1157540566109143108) (lf 6376087631) (lf 6376087631)) (node (lf 3195139) (lf 909811796653850638) (lf 3195139) (lf 3195139)))) (node (node (node (lf 110512261177481) (lf 3277107) (lf 909818394260586518) (lf 110512261177481)) (node (lf 16174686353) (lf 7527172387765978988572) (lf 16174686353) (lf 16174686353)) (node (lf 52232104501263) (lf 9372081028500401651824) (lf 52232104501263) (lf 52232104501263)) (node (lf 128108608430249) (lf 882787999464062998) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14228553880) (lf 3375473) (lf 9076680874462378754074) (lf 14228553880)) (node (lf 9076653869361651925158) (lf 8043681222930297585694) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12544308438262509879364) (lf 141304022532108) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 68727597867061) (lf 1108000966181830738) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1302559) (lf 7895918111459421437968) (lf 7748434242956652068902) (lf 1302559)) (node (lf 4228341815) (lf 7895990184446622285868) (lf 4228341815) (lf 4228341815)) (node (lf 16711884953) (lf 1157559254988521498) (lf 16711884953) (lf 16711884953)) (node (lf 9445854497302812360888) (lf 9002812825677532119052) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 128104984289447) (lf 7896107267041817853976) (lf 945866985576218692) (lf 128104984289447)) (node (lf 179226167328839) (lf 9150666024534118629430) (lf 179226167328839) (lf 179226167328839)) (node (lf 17114587343) (lf 1157552660871446598) (lf 17114587343) (lf 17114587343)) (node (lf 3178765) (lf 6567788565847425204238) (lf 3178765) (lf 3178765)))) (node (node (node (lf 42334217707533) (lf 3547567) (lf 9002893895968383074326) (lf 42334217707533)) (node (lf 31339638579237) (lf 9371900838335818137628) (lf 31339638579237) (lf 31339638579237)) (node (lf 122609439662223) (lf 91270270746662) (lf 122609439662223) (lf 122609439662223)) (node (lf 16980517069) (lf 1107970179856252954) (lf 16980517069) (lf 16980517069))) (node (node (lf 14429659287) (lf 3309943) (lf 1126035157108572186) (lf 14429659287)) (node (lf 12416639145) (lf 9371909846634584522782) (lf 12416639145) (lf 12416639145)) (node (lf 48934106587207) (lf 111061480095758) (lf 48934106587207) (lf 48934106587207)) (node (lf 9298276040563618513108) (lf 7748272099076415275020) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 8191210140627843104918) (lf 7379535378184181071888) (lf 1044946175365283878) (lf 8191210140627843104918)) (node (lf 12819226783) (lf 7822320302841473335342) (lf 12819226783) (lf 12819226783)) (node (lf 122610245001371) (lf 882796797234806822) (lf 122610245001371) (lf 122610245001371)) (node (lf 2072701) (lf 945866981818122252) (lf 2072701) (lf 2072701))) (node (node (lf 385069) (lf 9372062965723380514840) (lf 1098989373041311814) (lf 385069)) (node (lf 12101532535098593321028) (lf 9372062984415078187066) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 2105567) (lf 135253487263862) (lf 2105567) (lf 2105567)) (node (lf 3375385) (lf 1125997772907364366) (lf 3375385) (lf 3375385)))) (node (node (node (lf 43432789811215) (lf 3490125) (lf 9003056025554968707094) (lf 43432789811215)) (node (lf 16443154611) (lf 8043537107742221467678) (lf 16443154611) (lf 16443154611)) (node (lf 14027448521) (lf 134151224230004) (lf 14027448521) (lf 14027448521)) (node (lf 17114734767) (lf 1044926382142717990) (lf 17114734767) (lf 17114734767))) (node (node (lf 7969822190145161576584) (lf 3539325) (lf 9076599815166644076580) (lf 7969822190145161576584)) (node (lf 138001394393267) (lf 7822239234749645635624) (lf 138001394393267) (lf 138001394393267)) (node (lf 135804653068499) (lf 1157522970835828758) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905775538391) (lf 6125012663782550487052) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1315075283132653572) (lf 9372062961325334003728) (lf 7748515314347014651954) (lf 1315075283132653572)) (node (lf 1564833) (lf 9372062977818008420398) (lf 1564833) (lf 1564833)) (node (lf 6241820701) (lf 111062621102130) (lf 6241820701) (lf 6241820701)) (node (lf 17114816735) (lf 6051207674188580175886) (lf 17114816735) (lf 17114816735))) (node (node (lf 103915460010125) (lf 6862945485923151052828) (lf 137453047988306) (lf 103915460010125)) (node (lf 8560226109437932765320) (lf 9372062992111659581512) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908965) (lf 141304023384180) (lf 1908965) (lf 1908965)) (node (lf 3522845) (lf 1098989369283215374) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1368215) (lf 3506473) (lf 6125057705276382412822) (lf 1368215)) (node (lf 3288702993) (lf 7896026204447548293148) (lf 3288702993) (lf 3288702993)) (node (lf 14832738507) (lf 9298239993616737894484) (lf 14832738507) (lf 14832738507)) (node (lf 1908841) (lf 747675612596191246) (lf 1908841) (lf 1908841))) (node (node (lf 97316510998665) (lf 3375457) (lf 9002758790178584969242) (lf 97316510998665)) (node (lf 101717107957911) (lf 7527109338470707314718) (lf 101717107957911) (lf 101717107957911)) (node (lf 133055269994707) (lf 141300801306636) (lf 133055269994707) (lf 133055269994707)) (node (lf 16846332147) (lf 945864782526431302) (lf 16846332147) (lf 16846332147))) (node (node (lf 981886983952629915) (lf 6862891436130552741904) (lf 8560235096289913225252) (lf 981886983952629915)) (node (lf 8389107741) (lf 7896161319033439420456) (lf 8389107741) (lf 8389107741)) (node (lf 8120901705) (lf 1157522971104264218) (lf 8120901705) (lf 8120901705)) (node (lf 66528440393785) (lf 7305658327697637818380) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1384489) (lf 9371657641756916432920) (lf 9003056040948131495986) (lf 1384489)) (node (lf 1459212463857246212) (lf 7822347328837284118582) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 8523604055) (lf 1107993269130674244) (lf 8523604055) (lf 8523604055)) (node (lf 3285391) (lf 9076491716680959082510) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1812045835) (lf 3424565) (lf 1125991176374370326) (lf 1812045835)) (node (lf 168228903354419) (lf 8855337961075482624028) (lf 168228903354419) (lf 168228903354419)) (node (lf 114912858300615) (lf 141302814277665) (lf 114912858300615) (lf 114912858300615)) (node (lf 136905372803273) (lf 1044917586049695766) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 30238650343447) (lf 3482023) (lf 8560181047596826542106) (lf 30238650343447)) (node (lf 9076653868811560468630) (lf 8043699237328807100446) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510330785989) (lf 738668406630522894) (lf 121510330785989) (lf 121510330785989)) (node (lf 1675407239156768820) (lf 137454523842664) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 34636696870927) (lf 7600815242275805528080) (lf 7748515307749944885286) (lf 34636696870927)) (node (lf 4228309023) (lf 7600977387255553949740) (lf 4228309023) (lf 4228309023)) (node (lf 12765570287955625000986) (lf 141304022646810) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 140204713140467) (lf 909834886264160268) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 101716168319113) (lf 9371864807339775852568) (lf 137452511068228) (lf 101716168319113)) (node (lf 14430101703) (lf 9372080996614564446262) (lf 14430101703) (lf 14430101703)) (node (lf 778329) (lf 137452242346054) (lf 778329) (lf 778329)) (node (lf 3293455) (lf 7748380186566983991310) (lf 3293455) (lf 3293455)))) (node (node (node (lf 80999653353768227677749252) (lf 3293509) (lf 7748524306153106620438) (lf 80999653353768227677749252)) (node (lf 64325524299813) (lf 9371909845535072895004) (lf 64325524299813) (lf 64325524299813)) (node (lf 1712209) (lf 107762945163332) (lf 1712209) (lf 1712209)) (node (lf 16980418733) (lf 882795696045457444) (lf 16980418733) (lf 16980418733))) (node (node (lf 118209782210711) (lf 3424633) (lf 909818395200110628) (lf 118209782210711)) (node (lf 12416622745) (lf 9371927861033094037534) (lf 12416622745) (lf 12416622745)) (node (lf 65427317907539) (lf 1157540562485264398) (lf 65427317907539) (lf 65427317907539)) (node (lf 9298262528114529304756) (lf 1125977981563551756) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 270367) (lf 7822320286348798918672) (lf 8560235097389424853030) (lf 270367)) (node (lf 516153) (lf 9298086850338686091310) (lf 516153) (lf 516153)) (node (lf 138003407855771) (lf 1157533967026012198) (lf 138003407855771) (lf 138003407855771)) (node (lf 1711438235534327868) (lf 137452510609420) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 3959808011) (lf 6715326497336932417564) (lf 9002956972751445442630) (lf 3959808011)) (node (lf 110514274869385) (lf 7896161336625625464904) (lf 110514274869385) (lf 110514274869385)) (node (lf 2105565) (lf 1157552661676752978) (lf 2105565) (lf 2105565)) (node (lf 3490073) (lf 8560172033800502018062) (lf 3490073) (lf 3490073)))) (node (node (node (lf 43433863536651) (lf 3162451) (lf 1126034057328492566) (lf 43433863536651)) (node (lf 16443220149) (lf 8043555122140730982430) (lf 16443220149) (lf 16443220149)) (node (lf 16174948557) (lf 16778535048) (lf 16174948557) (lf 16174948557)) (node (lf 17114456239) (lf 882803392626851890) (lf 17114456239) (lf 17114456239))) (node (node (lf 50029859676187) (lf 3441023) (lf 7748515306650433257508) (lf 50029859676187)) (node (lf 138001528610971) (lf 9297978760649094119464) (lf 138001528610971) (lf 138001528610971)) (node (lf 135804116164759) (lf 111061480161302) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204444672183) (lf 7748326142271943819276) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 125906229502117) (lf 6346382606463792283672) (lf 1126007670928080946) (lf 125906229502117)) (node (lf 1548449) (lf 9371846808334429126708) (lf 1548449) (lf 1548449)) (node (lf 14832853205) (lf 1157552659529269298) (lf 14832853205) (lf 14832853205)) (node (lf 9445881521099733975230) (lf 7305586271203111387150) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 846773498580074636) (lf 7895963154052764991516) (lf 1108019662308687988) (lf 846773498580074636)) (node (lf 120410416455883) (lf 9372026965513663807564) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007269) (lf 675616919046504460) (lf 2007269) (lf 2007269)) (node (lf 3490079) (lf 9002956941965119864846) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 2483134469) (lf 3309861) (lf 1126027459721756686) (lf 2483134469)) (node (lf 11879702695) (lf 7379472334386467536924) (lf 9076897078030818508882) (lf 11879702695)) (node (lf 1679437) (lf 9371909873022863589454) (lf 1679437) (lf 1679437)) (node (lf 15369543845) (lf 882782501905924108) (lf 15369543845) (lf 15369543845))) (node (node (lf 9961593105864873598986) (lf 3342675) (lf 909817295017377818) (lf 9961593105864873598986)) (node (lf 31339772698647) (lf 6862999530218191224862) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728595) (lf 725164211797442572) (lf 1728595) (lf 1728595)) (node (lf 139653413453998) (lf 1098976174741028914) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 50031738707979) (lf 6198790635077291409424) (lf 909835987386417188) (lf 50031738707979)) (node (lf 1126004373065261210) (lf 7822320299542938452008) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9076770979996205891734) (lf 1157552657650221078) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140204310192311) (lf 6567779557548658819084) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 125356406571173) (lf 7895909108658213191704) (lf 9076689894855773044786) (lf 125356406571173)) (node (lf 1450145) (lf 9372062981116543303732) (lf 1450145) (lf 1450145)) (node (lf 16980353237) (lf 891820489163980868) (lf 16980353237) (lf 16980353237)) (node (lf 1056881) (lf 9076473702282449567758) (lf 1056881) (lf 1056881)))) (node (node (node (lf 11342585993) (lf 3309867) (lf 7748371183765775745046) (lf 11342585993)) (node (lf 11879702701) (lf 7527109337371195686940) (lf 11879702701) (lf 11879702701)) (node (lf 14027432077) (lf 9298239994716249522262) (lf 14027432077) (lf 14027432077)) (node (lf 1621361844068098120) (lf 945833996200853518) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 7674638256168252833928) (lf 3514795) (lf 7748434236359582302234) (lf 7674638256168252833928)) (node (lf 135802505322675) (lf 8855274911780210950174) (lf 135802505322675) (lf 135802505322675)) (node (lf 64327403610195) (lf 1098966829160628236) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577880243) (lf 115462278021202) (lf 16577880243) (lf 16577880243))) (node (node (lf 51129237069837) (lf 6198817656675055681552) (lf 1126027461198151716) (lf 51129237069837)) (node (lf 12685058221) (lf 9150548923247225389096) (lf 12685058221) (lf 12685058221)) (node (lf 16711885015) (lf 111061480194074) (lf 16711885015) (lf 16711885015)) (node (lf 113643749955258445145505848) (lf 9076545758776975998988) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 57727649128485) (lf 7379517368183718068248) (lf 1126035158719184946) (lf 57727649128485)) (node (lf 125358554284229) (lf 9298113876334496874550) (lf 125358554284229) (lf 125358554284229)) (node (lf 14967070935) (lf 141304022990916) (lf 14967070935) (lf 14967070935)) (node (lf 3416479) (lf 7305649321597894688782) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1155085) (lf 3350935) (lf 8560090973405255712790) (lf 1155085)) (node (lf 133603213615283) (lf 7896134290838605381660) (lf 133603213615283) (lf 133603213615283)) (node (lf 122609439695047) (lf 141296640524300) (lf 122609439695047) (lf 122609439695047)) (node (lf 8855486620552901755048) (lf 801725405194502170) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1252047977422454807) (lf 3277173) (lf 1098989370088521754) (lf 1252047977422454807)) (node (lf 3825639465) (lf 8043735266125826129950) (lf 3825639465) (lf 3825639465)) (node (lf 14564368581) (lf 1157522970298957838) (lf 14564368581) (lf 14564368581)) (node (lf 139104933028069) (lf 5682236762817187397644) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 86441664369572614550798358) (lf 7895981161854204739600) (lf 909835987520634918) (lf 86441664369572614550798358)) (node (lf 12819325111) (lf 7379517380278345973806) (lf 12819325111) (lf 12819325111)) (node (lf 138003542139083) (lf 111061681578020) (lf 138003542139083) (lf 138003542139083)) (node (lf 140204578660539) (lf 1126007668377944076) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 6789194545579406164104) (lf 8855392002071987912728) (lf 9003056050843736145988) (lf 6789194545579406164104)) (node (lf 57729259987013) (lf 8043735281518988918842) (lf 57729259987013) (lf 57729259987013)) (node (lf 1056857) (lf 127556906131560) (lf 1056857) (lf 1056857)) (node (lf 3457297) (lf 7231925395697705566222) (lf 3457297) (lf 3457297)))) (node (node (node (lf 94568470151309) (lf 3260743) (lf 1044946174291542038) (lf 94568470151309)) (node (lf 101716973740197) (lf 9298239962830412316700) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436448841) (lf 13557309576) (lf 5436448841) (lf 5436448841)) (node (lf 131956697825452) (lf 1098968478159634468) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 10330573028833030774806) (lf 3219847) (lf 1125991177313894436) (lf 10330573028833030774806)) (node (lf 1531963) (lf 7379481348182792060968) (lf 1531963) (lf 1531963)) (node (lf 65427317907527) (lf 137449759162382) (lf 65427317907527) (lf 65427317907527)) (node (lf 66528440148023) (lf 909809597496344588) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1319069) (lf 7896125277042280857616) (lf 9076843010646034153510) (lf 1319069)) (node (lf 466993) (lf 8855401021365870575662) (lf 466993) (lf 466993)) (node (lf 9224371956933029609626) (lf 1157552658723962918) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2089087) (lf 9003056020057410568204) (lf 2089087) (lf 2089087))) (node (node (lf 1417261) (lf 7822131141761518780444) (lf 1126027463479853126) (lf 1417261)) (node (lf 114912455598217) (lf 8855401035659521736776) (lf 114912455598217) (lf 114912455598217)) (node (lf 2105553) (lf 137453047652434) (lf 2105553) (lf 2105553)) (node (lf 3293467) (lf 7748524301755060109326) (lf 3293467) (lf 3293467))))) (node (node (node (node (lf 1171593) (lf 3227943) (lf 6051225692985136201750) (lf 1171593)) (node (lf 12819226767) (lf 7822203199355556839452) (lf 1126034062831419496) (lf 12819226767)) (node (lf 1495245659191222284) (lf 9372081009808703979598) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 15638257831) (lf 1044912088491556876) (lf 15638257831) (lf 15638257831))) (node (node (lf 1187857) (lf 3490133) (lf 9076536759274302636058) (lf 1187857)) (node (lf 30239992635415) (lf 7527091324072197799966) (lf 30239992635415) (lf 30239992635415)) (node (lf 185823505580115) (lf 882782497342234636) (lf 185823505580115) (lf 185823505580115)) (node (lf 13577380161131920359472) (lf 111063828856900) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 10404369013426501148682) (lf 7526956208386795044880) (lf 9076689887159191650340) (lf 10404369013426501148682)) (node (lf 4094124077) (lf 9298059825442386935848) (lf 4094124077) (lf 4094124077)) (node (lf 5973401685) (lf 1157560354231730198) (lf 5973401685) (lf 5973401685)) (node (lf 9372063017957968232630) (lf 7748371178268217606156) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 161631833489447) (lf 6862900447727854010392) (lf 1098989371699134514) (lf 161631833489447)) (node (lf 1613893) (lf 9150422830154240180278) (lf 1613893) (lf 1613893)) (node (lf 16980353181) (lf 111063828799556) (lf 16980353181) (lf 16980353181)) (node (lf 2105585) (lf 6567734522651896659982) (lf 2105585) (lf 2105585)))) (node (node (node (lf 13490266249) (lf 3162419) (lf 1125990076862726166) (lf 13490266249)) (node (lf 11879686289) (lf 9150422815860589019164) (lf 11879686289) (lf 11879686289)) (node (lf 8117504253868195217548) (lf 9372026973210245202010) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136905372803303) (lf 137448484044814) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14295670941) (lf 3309929) (lf 909834887203684378) (lf 14295670941)) (node (lf 135802505322663) (lf 7600959365160463040542) (lf 135802505322663) (lf 135802505322663)) (node (lf 64327672045637) (lf 1107962482805096460) (lf 64327672045637) (lf 64327672045637)) (node (lf 9224480056519836713138) (lf 16778870920) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12684861581) (lf 7379409277394614468624) (lf 7231925408891845099558) (lf 12684861581)) (node (lf 16980091053) (lf 9372026945722454507560) (lf 16980091053) (lf 16980091053)) (node (lf 14564368537) (lf 1044923634571608090) (lf 14564368537) (lf 14564368537)) (node (lf 136905775456473) (lf 909824990659362828) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 101716168335525) (lf 8043618169236979400728) (lf 9002902928456405270596) (lf 101716168335525)) (node (lf 1468220762757857351) (lf 9298122883533751631926) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 14967038159) (lf 945864784204152902) (lf 14967038159) (lf 14967038159)) (node (lf 3514795) (lf 9002749776382260445198) (lf 3514795) (lf 3514795)))) (node (node (node (lf 42332338626565) (lf 3473729) (lf 909834886935248918) (lf 42332338626565)) (node (lf 133053390684339) (lf 7896161312436369653788) (lf 133053390684339) (lf 133053390684339)) (node (lf 122609439694991) (lf 141297311612950) (lf 122609439694991) (lf 122609439694991)) (node (lf 16980517093) (lf 945840593270620186) (lf 16980517093) (lf 16980517093))) (node (node (lf 100615985504407) (lf 3211639) (lf 9076743924857162055706) (lf 100615985504407)) (node (lf 8120639529) (lf 8043744273325080887326) (lf 8120639529) (lf 8120639529)) (node (lf 16443416773) (lf 891801246435426318) (lf 16443416773) (lf 16443416773)) (node (lf 136905641205941) (lf 7231763265011608305676) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 105014032031895) (lf 7896026197850478526480) (lf 9076689888258703278118) (lf 105014032031895)) (node (lf 12819292335) (lf 9297978763947629002798) (lf 12819292335) (lf 12819292335)) (node (lf 138003676356819) (lf 141304022728740) (lf 138003676356819) (lf 138003676356819)) (node (lf 1144052860663316666) (lf 9002902897670079692812) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 8560118009301034123400) (lf 9298122867041077215256) (lf 1126035159927144516) (lf 8560118009301034123400)) (node (lf 57730333745221) (lf 9298140900131284402234) (lf 57730333745221) (lf 57730333745221)) (node (lf 1827037) (lf 134153975636084) (lf 1827037) (lf 1827037)) (node (lf 3277079) (lf 8560090969007209201678) (lf 3277079) (lf 3277079)))) (node (node (node (lf 918828892453732493) (lf 3490121) (lf 8560235088593331830806) (lf 918828892453732493)) (node (lf 134702859460787) (lf 6346436652957855711262) (lf 134702859460787) (lf 134702859460787)) (node (lf 5436416017) (lf 141301338144850) (lf 5436416017) (lf 5436416017)) (node (lf 16175128783) (lf 891803994811842598) (lf 16175128783) (lf 16175128783))) (node (node (lf 14563877015) (lf 3441021) (lf 7748434241857140441124) (lf 14563877015)) (node (lf 4228341787) (lf 9297942731852075089960) (lf 4228341787) (lf 4228341787)) (node (lf 135804250415315) (lf 747686058896179222) (lf 135804250415315) (lf 135804250415315)) (node (lf 1684412239320891446) (lf 9076473701182937939980) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 29140078370853) (lf 9298122862643030704144) (lf 1126035157913878566) (lf 29140078370853)) (node (lf 1564861) (lf 9150666020136072118318) (lf 1564861) (lf 1564861)) (node (lf 6241869853) (lf 141304022745126) (lf 6241869853) (lf 6241869853)) (node (lf 17114816759) (lf 1126034056657403916) (lf 17114816759) (lf 17114816759))) (node (node (lf 97318390243469) (lf 9150296715071022415900) (lf 1044950575827714130) (lf 97318390243469)) (node (lf 128107668906121) (lf 9298239987019668127816) (lf 128107668906121) (lf 128107668906121)) (node (lf 1990885) (lf 137454524047464) (lf 1990885) (lf 1990885)) (node (lf 3440925) (lf 1126008768023805966) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1237135) (lf 3408169) (lf 909811797190721558) (lf 1237135)) (node (lf 3288719377) (lf 8043591149838238384156) (lf 3288719377) (lf 3288719377)) (node (lf 121509793849541) (lf 9371909876321398472788) (lf 121509793849541) (lf 121509793849541)) (node (lf 16577781959) (lf 675618018558132238) (lf 16577781959) (lf 16577781959))) (node (node (lf 10035389090458612408334) (lf 3391835) (lf 909818394529021978) (lf 10035389090458612408334)) (node (lf 65424633159703) (lf 8043600158137004769310) (lf 65424633159703) (lf 65424633159703)) (node (lf 133605361377491) (lf 111060069916684) (lf 133605361377491) (lf 133605361377491)) (node (lf 16175145137) (lf 1107993269600436292) (lf 16175145137) (lf 16175145137))) (node (node (lf 120409073901723) (lf 5829873768000938803216) (lf 1098989370759610404) (lf 120409073901723)) (node (lf 8389107765) (lf 8855364989270316662824) (lf 8389107765) (lf 8389107765)) (node (lf 5973385289) (lf 1157516374034399258) (lf 5973385289) (lf 5973385289)) (node (lf 2039929) (lf 1125990076191637516) (lf 2039929) (lf 2039929))) (node (node (lf 12282306727) (lf 7895918115857467949080) (lf 9002956961756329164850) (lf 12282306727)) (node (lf 11953868503918762827780) (lf 9150485880549023481910) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 8523604059) (lf 1157552660737228868) (lf 8523604059) (lf 8523604059)) (node (lf 3219847) (lf 7748326143371455447054) (lf 3219847) (lf 3219847)))) (node (node (node (lf 110512261243017) (lf 3309875) (lf 7748380190965030502422) (lf 110512261243017)) (node (lf 1466419) (lf 7600959364060951412764) (lf 1466419) (lf 1466419)) (node (lf 12322848423588720590862) (lf 9372081032898448162936) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 132506789388489) (lf 891795198718820374) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 14228553884) (lf 3408241) (lf 1126007669317468186) (lf 14228553884)) (node (lf 9076653869361651925142) (lf 8855337962174994251806) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12544308438262711230532) (lf 725162012908371982) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 66528305913909) (lf 137453047447634) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 17044242358287) (lf 8043492064049366286352) (lf 1125997774517977126) (lf 17044242358287)) (node (lf 4228341807) (lf 7896044227642150830124) (lf 4228341807) (lf 4228341807)) (node (lf 1794139) (lf 1107974029354909722) (lf 1794139) (lf 1794139)) (node (lf 9445854497302812229816) (lf 9076599801972504543244) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 128104447402121) (lf 8855337958876459368472) (lf 1044946177378549828) (lf 128104447402121)) (node (lf 118211393167559) (lf 9298239977124063477814) (lf 118211393167559) (lf 118211393167559)) (node (lf 14966972575) (lf 1157559257941311558) (lf 14966972575) (lf 14966972575)) (node (lf 3293453) (lf 7231871352502177021966) (lf 3293453) (lf 3293453)))) (node (node (node (lf 42333143932933) (lf 3178821) (lf 9076680872263355498518) (lf 42333143932933)) (node (lf 33538661834789) (lf 8043744272225569259548) (lf 33538661834789) (lf 33538661834789)) (node (lf 13893165199) (lf 141298385354790) (lf 13893165199) (lf 13893165199)) (node (lf 16980517037) (lf 137449289351194) (lf 16980517037) (lf 16980517037))) (node (node (lf 118209782161559) (lf 3342711) (lf 6567788577942053109796) (lf 118209782161559)) (node (lf 12416639129) (lf 8855419026968287068190) (lf 12416639129) (lf 12416639129)) (node (lf 48934106587159) (lf 111060204920846) (lf 48934106587159) (lf 48934106587159)) (node (lf 9298276040563618513076) (lf 8559928838321111941132) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 8191210140627843104910) (lf 8043618164838932889616) (lf 1098989370893828134) (lf 8191210140627843104910)) (node (lf 17114325167) (lf 8855337970971087274030) (lf 17114325167) (lf 17114325167)) (node (lf 138003676356763) (lf 882796795087323174) (lf 138003676356763) (lf 138003676356763)) (node (lf 1711438235534524508) (lf 1044946173620453388) (lf 1711438235534524508) (lf 1711438235534524508))) (node (node (lf 3959791627) (lf 9372080980121890029592) (lf 1107996572296069190) (lf 3959791627)) (node (lf 114912455614661) (lf 9371864833728054919240) (lf 114912455614661) (lf 114912455614661)) (node (lf 1826977) (lf 141303754604662) (lf 1826977) (lf 1826977)) (node (lf 3408153) (lf 7305793436785970806798) (lf 3408153) (lf 3408153)))) (node (node (node (lf 43433863553039) (lf 3539277) (lf 9076843001849941131286) (lf 43433863553039)) (node (lf 12416622757) (lf 9297915704756752678942) (lf 12416622757) (lf 12416622757)) (node (lf 16174948559) (lf 141303619846260) (lf 16174948559) (lf 16174948559)) (node (lf 16174932143) (lf 1098969577671262246) (lf 16174932143) (lf 16174932143))) (node (node (lf 1269787) (lf 3359103) (lf 1125997774383759396) (lf 1269787)) (node (lf 138001394393243) (lf 7896026211044618059816) (lf 138001394393243) (lf 138001394393243)) (node (lf 122609976631447) (lf 882794047717539862) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905775538359) (lf 6567734521552385032204) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1315079681179164676) (lf 9372080975723843518480) (lf 8560172053591711318066) (lf 1315079681179164676)) (node (lf 2105535) (lf 9372080992216517935150) (lf 2105535) (lf 2105535)) (node (lf 8389369933) (lf 141300801617970) (lf 8389369933) (lf 8389369933)) (node (lf 17114816703) (lf 6124994650483552600078) (lf 17114816703) (lf 17114816703))) (node (node (lf 12684992677) (lf 7379454319987958022172) (lf 1099005865984163944) (lf 12684992677)) (node (lf 8560262138234951729288) (lf 9372081006510169096264) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443580645) (lf 137455463571574) (lf 16443580645) (lf 16443580645)) (node (lf 3359007) (lf 1107996568537972750) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1630359) (lf 3522857) (lf 6567779563046216957974) (lf 1630359)) (node (lf 7583703085) (lf 8043600157037493141532) (lf 7583703085) (lf 7583703085)) (node (lf 121509793849485) (lf 9372026969911710318676) (lf 121509793849485) (lf 121509793849485)) (node (lf 66528037642313) (lf 801718808124735502) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 6493974569610265067656) (lf 3408225) (lf 9076545766473557393434) (lf 6493974569610265067656)) (node (lf 135802102669491) (lf 7600896314765679738910) (lf 135802102669491) (lf 135802102669491)) (node (lf 133055538430163) (lf 945844441829752844) (lf 133055538430163) (lf 133055538430163)) (node (lf 16443662547) (lf 1044943974328762438) (lf 16443662547) (lf 16443662547))) (node (node (lf 119859250954395) (lf 7379400270195359711248) (lf 9076743930354720194596) (lf 119859250954395)) (node (lf 12685107381) (lf 9150539916047970631720) (lf 12685107381) (lf 12685107381)) (node (lf 5973286937) (lf 882794047985975322) (lf 5973286937) (lf 5973286937)) (node (lf 66528306077753) (lf 909818393589497868) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 26940786663461) (lf 6346436649659320827928) (lf 9076843017243103920178) (lf 26940786663461)) (node (lf 117111747322053) (lf 9298086854736732602422) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376054815) (lf 1157560357318737988) (lf 6376054815) (lf 6376054815)) (node (lf 3293443) (lf 1125984578767634446) (lf 3293443) (lf 3293443)))) (node (node (node (lf 106507) (lf 3359031) (lf 7231925400095752077334) (lf 106507)) (node (lf 168229171789875) (lf 9298059818845317169180) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027448523) (lf 141303619682337) (lf 14027448523) (lf 14027448523)) (node (lf 136905372803241) (lf 1098960781578240022) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 47830836387863) (lf 3506545) (lf 9002902905366661087258) (lf 47830836387863)) (node (lf 3825655861) (lf 7896134291938117009438) (lf 3825655861) (lf 3825655861)) (node (lf 14832804051) (lf 738678859104550926) (lf 14832804051) (lf 14832804051)) (node (lf 1675405039931916340) (lf 1108019657879502964) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 52228882915343) (lf 7895963147455695224848) (lf 8560172046994641551398) (lf 52228882915343)) (node (lf 8523341879) (lf 7896161321232462676012) (lf 8523341879) (lf 8523341879)) (node (lf 1558297154291458074) (lf 1157516374705487908) (lf 1558297154291458074) (lf 1558297154291458074)) (node (lf 140204713140443) (lf 7748515293456293724172) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 128105521160357) (lf 7822347312344609701912) (lf 8560235113882099269700) (lf 128105521160357)) (node (lf 1035945575865450695) (lf 8043681238323460374586) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 778321) (lf 141304023007302) (lf 778321) (lf 778321)) (node (lf 3326223) (lf 8560036925811680657422) (lf 3326223) (lf 3326223)))) (node (node (node (lf 95118293082253) (lf 3342661) (lf 9002902903167637831702) (lf 95118293082253)) (node (lf 11363464596172608782372) (lf 8855419025868775440412) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 5436465229) (lf 141300398620740) (lf 5436465229) (lf 5436465229)) (node (lf 15369609389) (lf 891802895300214820) (lf 15369609389) (lf 15369609389))) (node (node (lf 14429905047) (lf 3449251) (lf 7748380198661611896868) (lf 14429905047)) (node (lf 16711622837) (lf 9298239963929923944478) (lf 16711622837) (lf 16711622837)) (node (lf 52232641470487) (lf 1157552657113350158) (lf 52232641470487) (lf 52232641470487)) (node (lf 9298276040562678857908) (lf 6051207673089068548108) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 270365) (lf 7896107262643771342864) (lf 9002956955159259398182) (lf 270365)) (node (lf 516145) (lf 9371873826633658515502) (lf 516145) (lf 516145)) (node (lf 138003407790235) (lf 111061815795750) (lf 138003407790235) (lf 138003407790235)) (node (lf 14020102025498824769596) (lf 8560235083095773691916) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 483375) (lf 6862900449926877265948) (lf 9076743949046417866822) (lf 483375)) (node (lf 128107132035271) (lf 8855392028460266979400) (lf 128107132035271) (lf 128107132035271)) (node (lf 1810593) (lf 1157559258746617938) (lf 1810593) (lf 1810593)) (node (lf 3522841) (lf 9002893891570336563214) (lf 3522841) (lf 3522841)))) (node (node (node (lf 43433863667727) (lf 3195219) (lf 1126035156840136726) (lf 43433863667727)) (node (lf 16443154597) (lf 6862972508620426952734) (lf 16443154597) (lf 16443154597)) (node (lf 14027432081) (lf 725157614727577612) (lf 14027432081) (lf 14027432081)) (node (lf 139654084739278) (lf 891810591881609266) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 50031738724379) (lf 3473791) (lf 8560172045895129923620) (lf 50031738724379)) (node (lf 138001260109979) (lf 9371765736944066543656) (lf 138001260109979) (lf 138001260109979)) (node (lf 135804116066455) (lf 141300801388566) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775440087) (lf 8559982881516640485388) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 98967590600869) (lf 6715317487938654404632) (lf 909835988325941298) (lf 98967590600869)) (node (lf 2105533) (lf 9371864822732938641460) (lf 2105533) (lf 2105533)) (node (lf 14832853197) (lf 1157559256599134258) (lf 14832853197) (lf 14832853197)) (node (lf 2105473) (lf 909809597630562318) (lf 2105473) (lf 2105473))) (node (node (lf 1433647) (lf 8043537106642709839900) (lf 137455329689716) (lf 1433647)) (node (lf 119860593524939) (lf 9372062994310682837068) (lf 119860593524939) (lf 119860593524939)) (node (lf 1876165) (lf 693631317556019212) (lf 1876165) (lf 1876165)) (node (lf 3522847) (lf 9076743918260092289038) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 4630618117) (lf 3326245) (lf 9076897040647423164430) (lf 4630618117)) (node (lf 11879702671) (lf 7600833263271384809500) (lf 1126034061355024466) (lf 11879702671)) (node (lf 44535388872717) (lf 9298239990318203011150) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908967) (lf 891789701160681484) (lf 1908967) (lf 1908967))) (node (node (lf 13892722831) (lf 3375445) (lf 7748371185964799000602) (lf 13892722831)) (node (lf 65424767508519) (lf 8043591150937750011934) (lf 65424767508519) (lf 65424767508519)) (node (lf 50033618231379) (lf 738678858970333196) (lf 50033618231379) (lf 50033618231379)) (node (lf 1974385) (lf 1107983373995786290) (lf 1974385) (lf 1974385))) (node (node (lf 10404224882845128286218) (lf 6346364587667236257808) (lf 7748524313849688014884) (lf 10404224882845128286218)) (node (lf 1126003273486450842) (lf 7896107275837910876200) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 9076798002144061472918) (lf 1098966829831716886) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 135805189939383) (lf 7231862344203410636812) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1368103) (lf 8043483061248158040088) (lf 1126008770439725106) (lf 1368103)) (node (lf 2105521) (lf 7896044233139708969014) (lf 2105521) (lf 2105521)) (node (lf 14832803997) (lf 1157533969039278148) (lf 14832803997) (lf 14832803997)) (node (lf 2105599) (lf 1125982379744346126) (lf 2105599) (lf 2105599)))) (node (node (node (lf 13490069641) (lf 3326251) (lf 8560027923010472411158) (lf 13490069641)) (node (lf 11879702697) (lf 7600896313666168111132) (lf 11879702697) (lf 11879702697)) (node (lf 14832738501) (lf 9372026971011221946454) (lf 14832738501) (lf 14832738501)) (node (lf 1621361844068098088) (lf 1044913188003184654) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 12147990681) (lf 3539297) (lf 9002812833374113513498) (lf 12147990681)) (node (lf 100617327796375) (lf 9150422816960100646942) (lf 100617327796375) (lf 100617327796375)) (node (lf 51132995625029) (lf 1157559254048997388) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315731) (lf 127556905926760) (lf 16846315731) (lf 16846315731))) (node (node (lf 10478164998020239958042) (lf 6346391609265000529936) (lf 9076897052742051069988) (lf 10478164998020239958042)) (node (lf 12685058205) (lf 9298122875837170237480) (lf 12685058205) (lf 12685058205)) (node (lf 14564384921) (lf 141300801421338) (lf 14564384921) (lf 14564384921)) (node (lf 113643749955257345633878072) (lf 1125991175703281676) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10920940896786848227366) (lf 7600878297068635340824) (lf 909835989533900868) (lf 10920940896786848227366)) (node (lf 125358554316997) (lf 9371900852629469298742) (lf 125358554316997) (lf 125358554316997)) (node (lf 14967070927) (lf 111063963279430) (lf 14967070927) (lf 14967070927)) (node (lf 3424517) (lf 909817294212071438) (lf 3424517) (lf 3424517)))) (node (node (node (lf 42334217674763) (lf 3375425) (lf 9076599807470062682134) (lf 42334217674763)) (node (lf 102266796671155) (lf 8043708243428550230044) (lf 102266796671155) (lf 102266796671155)) (node (lf 13893198023) (lf 88520216608782) (lf 13893198023) (lf 13893198023)) (node (lf 9150634525732254580904) (lf 882790198487318554) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1252047979033067543) (lf 3309941) (lf 1107996569343279130) (lf 1252047979033067543)) (node (lf 3825639449) (lf 8855392005370522796062) (lf 3825639449) (lf 3825639449)) (node (lf 16443449557) (lf 882783596853862414) (lf 16443449557) (lf 16443449557)) (node (lf 139104933028053) (lf 6051171644292049518604) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 86441664369572614550798350) (lf 7379481334988652527632) (lf 7748524314949199642662) (lf 86441664369572614550798350)) (node (lf 12819325103) (lf 7822239238048180518958) (lf 12819325103) (lf 12819325103)) (node (lf 121510733373595) (lf 141300801503268) (lf 121510733373595) (lf 121510733373595)) (node (lf 138005018534075) (lf 909835985775804428) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 8560118009301034123428) (lf 9298113859841822457880) (lf 9076843027138708570180) (lf 8560118009301034123428)) (node (lf 57729796874311) (lf 9371900854828492554298) (lf 57729796874311) (lf 57729796874311)) (node (lf 1056849) (lf 127556905869416) (lf 1056849) (lf 1056849)) (node (lf 3490065) (lf 7305712371992677990414) (lf 3490065) (lf 3490065)))) (node (node (node (lf 112160656195725) (lf 3293511) (lf 1098989369820086294) (lf 112160656195725)) (node (lf 12416622771) (lf 9372026939125384740892) (lf 12416622771) (lf 12416622771)) (node (lf 7583965261) (lf 13557104769) (lf 7583965261) (lf 7583965261)) (node (lf 138554572898476) (lf 1107975677414391844) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 10330573028833030774806) (lf 3375485) (lf 7231925407792333471780) (lf 10330573028833030774806)) (node (lf 33539064487963) (lf 7822203205952626606120) (lf 33539064487963) (lf 33539064487963)) (node (lf 65426780905495) (lf 141304022548494) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975031351) (lf 7748308127873434304524) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1319065) (lf 9150503874056812068880) (lf 1126027461332369446) (lf 1319065)) (node (lf 1056825) (lf 9150548926545760272430) (lf 1056825) (lf 1056825)) (node (lf 6241869909) (lf 1157559255793827878) (lf 6241869909) (lf 6241869909)) (node (lf 1720445434923499614) (lf 9076842996352382992396) (lf 1720445434923499614) (lf 1720445434923499614))) (node (node (lf 4094009381) (lf 7895918118056491204636) (lf 9076897071433748742214) (lf 4094009381)) (node (lf 128107668906181) (lf 9150548940839411433544) (lf 128107668906181) (lf 128107668906181)) (node (lf 1712289) (lf 141304023105618) (lf 1712289) (lf 1712289)) (node (lf 3326235) (lf 8560181040999756775438) (lf 3326235) (lf 3326235))))) (node (node (node (node (lf 1237129) (lf 3260711) (lf 6125012669280108625942) (lf 1237129)) (node (lf 855780697969049742) (lf 7895990175650529263644) (lf 1126035162343063656) (lf 855780697969049742)) (node (lf 114912724082885) (lf 8855401042256591503444) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023655) (lf 1098955284020101132) (lf 2023655) (lf 2023655))) (node (node (lf 26939175854093) (lf 3359063) (lf 1125990077131161626) (lf 26939175854093)) (node (lf 65424633258023) (lf 7600878300367170224158) (lf 65424633258023) (lf 65424633258023)) (node (lf 185823505596499) (lf 882794047046451212) (lf 185823505596499) (lf 185823505596499)) (node (lf 1974505) (lf 945863683014803524) (lf 1974505) (lf 1974505))) (node (node (lf 102815008792731) (lf 7600743184681767469072) (lf 1126008769500200996) (lf 102815008792731)) (node (lf 4094124061) (lf 9371846801737359360040) (lf 4094124061) (lf 4094124061)) (node (lf 5973401673) (lf 137449759227926) (lf 5973401673) (lf 5973401673)) (node (lf 9150697582724241866934) (lf 8560027917512914272268) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 161631833538599) (lf 7379409281792660979736) (lf 1107996570953891890) (lf 161631833538599)) (node (lf 46734412161093) (lf 7822320307239519846454) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826911) (lf 141300801765444) (lf 1826911) (lf 1826911)) (node (lf 3162371) (lf 7231817309306648477710) (lf 3162371) (lf 3162371)))) (node (node (node (lf 92919001391241) (lf 3195187) (lf 7231871356900223533078) (lf 92919001391241)) (node (lf 16174686381) (lf 9297996768450533867548) (lf 16174686381) (lf 16174686381)) (node (lf 1695823) (lf 9372063002007264231514) (lf 1695823) (lf 1695823)) (node (lf 136904835915977) (lf 738672811387944982) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 12080873624) (lf 3342697) (lf 7748515301152875118618) (lf 12080873624)) (node (lf 135802505322647) (lf 7822320294045380313118) (lf 135802505322647) (lf 135802505322647)) (node (lf 12544200349672429731908) (lf 137448348983308) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2007157) (lf 1044950571398529106) (lf 2007157) (lf 2007157))) (node (node (lf 14832345229) (lf 7526983229984559317008) (lf 7305712385186817523750) (lf 14832345229)) (node (lf 16980091037) (lf 9372062974519473537064) (lf 16980091037) (lf 16980091037)) (node (lf 16711885001) (lf 1157552657918656538) (lf 16711885001) (lf 16711885001)) (node (lf 136905641238745) (lf 7748434228663000907788) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 92919941079177) (lf 7600959361861928157208) (lf 9076689904751377694788) (lf 92919941079177)) (node (lf 179225630408775) (lf 9371909859828724056118) (lf 179225630408775) (lf 179225630408775)) (node (lf 17114587351) (lf 945864782056669254) (lf 17114587351) (lf 17114587351)) (node (lf 3547567) (lf 9076536752677232869390) (lf 3547567) (lf 3547567)))) (node (node (node (lf 24740957921293) (lf 3506497) (lf 7748515298953851863062) (lf 24740957921293)) (node (lf 133053390700723) (lf 8043735265026314502172) (lf 133053390700723) (lf 133053390700723)) (node (lf 13893197967) (lf 88521021915162) (lf 13893197967) (lf 13893197967)) (node (lf 16175112397) (lf 1044919785072951322) (lf 16175112397) (lf 16175112397))) (node (node (lf 118208171548823) (lf 3252619) (lf 9003056027753991962650) (lf 118208171548823)) (node (lf 8120639513) (lf 8855401012569777553438) (lf 8120639513) (lf 8120639513)) (node (lf 9003002018649834406084) (lf 1157533965415399438) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 136905641074869) (lf 7305550241306580729868) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 105014032031887) (lf 9297978747454954586128) (lf 1126008769634418726) (lf 105014032031887)) (node (lf 12819292319) (lf 8043618181331607306286) (lf 12819292319) (lf 12819292319)) (node (lf 122610245066907) (lf 1157522971909570598) (lf 122610245066907) (lf 122610245066907)) (node (lf 1135045111048782010) (lf 9076689873965052117004) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 8560118009301034107016) (lf 9298239960631389061144) (lf 945866985710436422) (lf 8560118009301034107016)) (node (lf 99135754527527676485877828) (lf 9371927876426256826426) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1827033) (lf 141303620386932) (lf 1827033) (lf 1827033)) (node (lf 3293463) (lf 9002812826777043746830) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1171471) (lf 3391821) (lf 9076743922658138800150) (lf 1171471)) (node (lf 12148170917) (lf 6862945487022662680606) (lf 12148170917) (lf 12148170917)) (node (lf 7583965201) (lf 127554154463336) (lf 7583965201) (lf 7583965201)) (node (lf 16175128751) (lf 111061815590950) (lf 16175128751) (lf 16175128751))) (node (node (lf 12416393353) (lf 3473789) (lf 8560090981101837107236) (lf 12416393353)) (node (lf 3959840795) (lf 6863008542915004121128) (lf 3959840795) (lf 3959840795)) (node (lf 119311441748119) (lf 1157516373765963798) (lf 119311441748119) (lf 119311441748119)) (node (lf 1684415537855774774) (lf 1125982379610128396) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 29139809902597) (lf 9298239956233342550032) (lf 7305793456577180106802) (lf 29139809902597)) (node (lf 1564857) (lf 9298239972726016966702) (lf 1564857) (lf 1564857)) (node (lf 6241820749) (lf 882803394304573490) (lf 6241820749) (lf 6241820749)) (node (lf 140204578889951) (lf 1126035156169048076) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 11879686309) (lf 9297870667660967264284) (lf 1098993771356258386) (lf 11879686309)) (node (lf 8560262142083443769540) (lf 9372026963314640552008) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1990887) (lf 141304023285864) (lf 1990887) (lf 1990887)) (node (lf 3473693) (lf 945866981952339982) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1368207) (lf 3424553) (lf 9076491721079005593622) (lf 1368207)) (node (lf 7583703087) (lf 6863008536317934354460) (lf 7583703087) (lf 7583703087)) (node (lf 13758980293) (lf 9371927890719907987540) (lf 13758980293) (lf 13758980293)) (node (lf 16577781927) (lf 693632417067646990) (lf 16577781927) (lf 16577781927))) (node (node (lf 10035389090458612408332) (lf 3539291) (lf 7748380193164053757978) (lf 10035389090458612408332)) (node (lf 93696104730989123407757334) (lf 9297978755151535980574) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1089990970954121427) (lf 111061480079372) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16175145137) (lf 137452107923524) (lf 16175145137) (lf 16175145137))) (node (node (lf 102265185861787) (lf 6198808649475800924176) (lf 1107996570014367780) (lf 102265185861787)) (node (lf 4094009373) (lf 9298086847040151207976) (lf 4094009373) (lf 4094009373)) (node (lf 8120901717) (lf 801725399423000602) (lf 8120901717) (lf 8120901717)) (node (lf 66528440393833) (lf 6567788564747913576460) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 15503532199) (lf 8043492068447412797464) (lf 9076743938051301589042) (lf 15503532199)) (node (lf 1459208065542299652) (lf 9298059833138968330294) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 6376087583) (lf 1157559257807093828) (lf 6376087583) (lf 6376087583)) (node (lf 3227907) (lf 8559982882616152113166) (lf 3227907) (lf 3227907)))) (node (node (node (lf 900812294652559497) (lf 3326259) (lf 9002758787979561713686) (lf 900812294652559497)) (node (lf 32439284441139) (lf 7822320292945868685340) (lf 32439284441139) (lf 32439284441139)) (node (lf 1504253957957607438) (lf 88520082333708) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 136904835899561) (lf 111060741849110) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 116560313417880) (lf 3441009) (lf 909835986715328538) (lf 116560313417880)) (node (lf 9076626847213796245654) (lf 9298059819944828796958) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311307530437) (lf 1157507577135939598) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727329169461) (lf 1099005861554978920) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 34636696870935) (lf 9297870661063897497616) (lf 7305793449980110340134) (lf 34636696870935)) (node (lf 4228341791) (lf 8043618180232095678508) (lf 4228341791) (lf 4228341791)) (node (lf 51133398278171) (lf 1157560354500165658) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445854497302006923448) (lf 1125997772773146636) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 97318121808009) (lf 9298059816646293913624) (lf 1098989372907094084) (lf 97318121808009)) (node (lf 13893181639) (lf 9372026953419035902006) (lf 13893181639) (lf 13893181639)) (node (lf 17114587295) (lf 1107994370789785670) (lf 17114587295) (lf 17114587295)) (node (lf 3211535) (lf 7305658328797149446158) (lf 3211535) (lf 3211535)))) (node (node (node (lf 42334217674757) (lf 3195205) (lf 1126007669049032726) (lf 42334217674757)) (node (lf 64324987412517) (lf 8855401011470265925660) (lf 64324987412517) (lf 64324987412517)) (node (lf 14966972559) (lf 97867340513330) (lf 14966972559) (lf 14966972559)) (node (lf 16174915757) (lf 747687707224096804) (lf 16174915757) (lf 16174915757))) (node (node (lf 12282224791) (lf 3375481) (lf 7231871364596804927524) (lf 12282224791)) (node (lf 16711622839) (lf 9150566932148176764958) (lf 16711622839) (lf 16711622839)) (node (lf 65426915254343) (lf 141300801323022) (lf 65426915254343) (lf 65426915254343)) (node (lf 9298276040563618382004) (lf 9002650696090946486284) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 8191210140627843072142) (lf 7527172381168909221904) (lf 1107996570148585510) (lf 8191210140627843072142)) (node (lf 17114325151) (lf 9150485876150976970798) (lf 17114325151) (lf 17114325151)) (node (lf 138003407855819) (lf 1157532867514368038) (lf 138003407855819) (lf 138003407855819)) (node (lf 1711438235534524476) (lf 1098989369148997644) (lf 1711438235534524476) (lf 1711438235534524476))) (node (node (lf 483373) (lf 6198817663272125448220) (lf 137452511084614) (lf 483373)) (node (lf 119310502125765) (lf 7822347338732888768584) (lf 119310502125765) (lf 119310502125765)) (node (lf 1810649) (lf 16778870945) (lf 1810649) (lf 1810649)) (node (lf 3424537) (lf 909834886398377998) (lf 3424537) (lf 3424537)))) (node (node (node (lf 25840603750411) (lf 3359055) (lf 1126027460258627606) (lf 25840603750411)) (node (lf 16443187381) (lf 6862963501421172195358) (lf 16443187381) (lf 16443187381)) (node (lf 14027448465) (lf 135250735857782) (lf 14027448465) (lf 14027448465)) (node (lf 17114652879) (lf 1107976776926019622) (lf 17114652879) (lf 17114652879))) (node (node (lf 17044376608779) (lf 3383707) (lf 7305793448880598712356) (lf 17044376608779)) (node (lf 105015911276699) (lf 8855256902879259574312) (lf 105015911276699) (lf 105015911276699)) (node (lf 135804116164807) (lf 891801246972297238) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204444672231) (lf 7231817308207136849932) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1315079681447600132) (lf 5829873772398985314328) (lf 9002893911361545863218) (lf 1315079681447600132)) (node (lf 1548473) (lf 9371765743541136310324) (lf 1548473) (lf 1548473)) (node (lf 6241755165) (lf 945853789087875122) (lf 6241755165) (lf 6241755165)) (node (lf 17114783967) (lf 6567716508253387145230) (lf 17114783967) (lf 17114783967))) (node (node (lf 11611185293) (lf 7600815248872875294748) (lf 1108013065238921320) (lf 11611185293)) (node (lf 8560262142083443769480) (lf 9371900864724097204300) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241477) (lf 141304023400566) (lf 15638241477) (lf 15638241477)) (node (lf 3408159) (lf 137452510625806) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1630375) (lf 3195179) (lf 7231862349700968775702) (lf 1630375)) (node (lf 3288670225) (lf 9297978754052024352796) (lf 3288670225) (lf 3288670225)) (node (lf 13758980237) (lf 9372062998708729348180) (lf 13758980237) (lf 13758980237)) (node (lf 66528037642281) (lf 882783601417551886) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7674566190327676371080) (lf 3440993) (lf 1125991176642805786) (lf 7674566190327676371080)) (node (lf 135802102669479) (lf 7822257243650597011486) (lf 135802102669479) (lf 135802102669479)) (node (lf 133055538446547) (lf 1157540562351046668) (lf 133055538446547) (lf 133055538446547)) (node (lf 16443662515) (lf 1098987169857306694) (lf 16443662515) (lf 16443662515))) (node (node (lf 119859250970779) (lf 7600761199080276983824) (lf 1126015366570065956) (lf 119859250970779)) (node (lf 12685107373) (lf 9298113868637915480104) (lf 12685107373) (lf 12685107373)) (node (lf 8120901657) (lf 1157532866709061658) (lf 8120901657) (lf 8120901657)) (node (lf 66528305946681) (lf 7748380185467472363532) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 31338833174565) (lf 6420223625954293252120) (lf 1126027462137675826) (lf 31338833174565)) (node (lf 1026937276964864197) (lf 9371873831031705026614) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 8523604047) (lf 137452107366433) (lf 8523604047) (lf 8523604047)) (node (lf 3318163) (lf 6125057700878335901710) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1812062219) (lf 3424567) (lf 7305712376390724501526) (lf 1812062219)) (node (lf 168229171806259) (lf 7600977378459460927516) (lf 168229171806259) (lf 168229171806259)) (node (lf 114912858300559) (lf 134151224172660) (lf 114912858300559) (lf 114912858300559)) (node (lf 136904835670185) (lf 137449020915734) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 47832447000599) (lf 3539313) (lf 9076689881661633511450) (lf 47832447000599)) (node (lf 3825655849) (lf 9298086841542593069086) (lf 3825655849) (lf 3825655849)) (node (lf 134704470319301) (lf 738668412871671822) (lf 134704470319301) (lf 134704470319301)) (node (lf 1675407238955171892) (lf 137455329149044) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 52231030431771) (lf 9297915697060171284496) (lf 9002893904764476096550) (lf 52231030431771)) (node (lf 4228243487) (lf 9298122878036193493036) (lf 4228243487) (lf 4228243487)) (node (lf 121510733439179) (lf 882795697723179044) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067229403) (lf 8560172032700990390284) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 128104447385737) (lf 7896134288639582126104) (lf 9002956971651933814852) (lf 128104447385737)) (node (lf 1646665) (lf 9371846811632964010042) (lf 1646665) (lf 1646665)) (node (lf 761945) (lf 115462278226002) (lf 761945) (lf 761945)) (node (lf 3375377) (lf 9002758783581515202574) (lf 3375377) (lf 3375377)))) (node (node (node (lf 112710479126669) (lf 3162439) (lf 9076689879462610255894) (lf 112710479126669)) (node (lf 93091568025198314593337380) (lf 9150566931048665137180) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5436465225) (lf 108862456791110) (lf 5436465225) (lf 5436465225)) (node (lf 16980222125) (lf 111061681373220) (lf 16980222125) (lf 16980222125))) (node (node (lf 963870386419859607) (lf 3473785) (lf 8560036937906308562980) (lf 963870386419859607)) (node (lf 12416524441) (lf 9372026940224896368670) (lf 12416524441) (lf 12416524441)) (node (lf 65426781003847) (lf 1098966829294845966) (lf 65426781003847) (lf 65426781003847)) (node (lf 2023543) (lf 6124994649384040972300) (lf 2023543) (lf 2023543))) (node (node (lf 270361) (lf 8855337954478412857360) (lf 9076743931454231822374) (lf 270361)) (node (lf 499769) (lf 7896161322331974303790) (lf 499769) (lf 499769)) (node (lf 9224371956933029675210) (lf 141300801519654) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599029) (lf 9002956940865608237068) (lf 16980599029) (lf 16980599029))) (node (node (lf 385035) (lf 7379409283991684235292) (lf 1126015368851767366) (lf 385035)) (node (lf 128107668906183) (lf 9150539933640156676168) (lf 128107668906183) (lf 128107668906183)) (node (lf 1777873) (lf 1108000967859552338) (lf 1777873) (lf 1777873)) (node (lf 3195163) (lf 9076680867865308987406) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9961448981879765196810) (lf 3227987) (lf 6567779565245240213530) (lf 9961448981879765196810)) (node (lf 9002857885867424759972) (lf 7379481342685233922078) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16174948553) (lf 1157503178955145228) (lf 16174948553) (lf 16174948553)) (node (lf 139654084739246) (lf 111062620897330) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 32437673615371) (lf 3506559) (lf 9002893903664964468772) (lf 32437673615371)) (node (lf 855787295844221082) (lf 8043618178033072422952) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9076798002144061571270) (lf 945844442500841494) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775440055) (lf 9002704739286475030540) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1026919682631073957) (lf 6862891440528599253016) (lf 7748524321546269409330) (lf 1026919682631073957)) (node (lf 1515697) (lf 9371900851529957670964) (lf 1515697) (lf 1515697)) (node (lf 16980353243) (lf 1157560356110778418) (lf 16980353243) (lf 16980353243)) (node (lf 1056895) (lf 7748308128972945932302) (lf 1056895) (lf 1056895))) (node (node (lf 4228243495) (lf 9297915703657241051164) (lf 137455463907446) (lf 4228243495)) (node (lf 13826097355) (lf 9372081008709192351820) (lf 13826097355) (lf 13826097355)) (node (lf 1876133) (lf 738667313829806092) (lf 1876133) (lf 1876133)) (node (lf 3178789) (lf 1126015365093670926) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p40408 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c763c385b30bd14c6e31e8738a63308ac0bc81c494174c64188830d14154c665018319145d4c5e3c185110b22172a97ec47925f94bae9758128a62b1e1c33f531384023c62988c3750ba60552987c5f7074d4b8e2e592e309694bd60b2858125e94c363c3878d0cfd4c2e26680b2a61317f41d253078c0a060a982c5f903054c0e1ce80b4a6031aa412552ff8d3617c297ec39d07e14bee43083b0a5eb169c2f4471188e6169c97a87110bd20fec97cc529074d064e0c981c4a5ef174c2ea838aa5eb15ec2be83a696a30fec22c4aad90920daa388c4730e2217a253fcaad00ea01cc53f4aad955a01c45a852dba5b60daa979c179039d1c461eb84588e1b1c342f78710a5e31a9412652ef8f5e229a976c19105614bae2e587eb11d62272972c5670b224b9212ec33304b94ba60c9820ea5cf05942c5806302614b9628684870b9612bc971c89d25c323ac44448a38f5a228c2e548f58b96226c3d888f50ed54b7e2e78458a5bb0edc0104873914a21ca96dc84725af23dc47a47cb91ca1f2a12ec30b057a08dc1b592d704b94b664758838a5af20e44758848a5ab14bc39b48cf821a21fc3f0c8cf0fc14b4e2fb83a4a5a3133413f42a385f20a8c967c6a9049d4b3631f8738a59708ac192817903f54b260b392a90bc20e2a963c12904c61fb4962c8dd10754b0e35085f0a58305e4192827ea57f18342f852bd8be617c24c4c16302ce262295dc7750cfd4ae613a81ad03054ace05792b301694ade247926fa4de1f2a95ac26f04994ace29692a8a56309bc05752af8bfa17c2956c6a90be14aae0b3853101e54aa60b380f2a54f007c883415182c60d240a852a5a4de202a951c08525434a6c431529586364a5294fc60f0be14a76042880d901a4a6e46787b8a53309bc12552978eda183c389476b8efe1daa94ac7810af20dac0948849252723ac3f552918d160dac45c88bb10994a3e260849ca51b1a8c24f528b90de23ac45a528987b20ef293ec26f04e63c4293dc6030be1494e35285f0911f23dc447524b916648a647b88769a6f09f40c24d27901e1f3645887cc99271a8c9254795830e1e343c3838706ea1e5433e867f0116083a433d27f075d209e44c88668f2f1e5c0014795a4a617ac30786110c0e324c3ca8d2f1a6e1e243c386a90e921e343c585e50bc2174c1c3837d1a4e155c330866324ca107c69584ff07de347c0fd84df078a48a45f387171a651e8e409848f0f4622123cac60f0f2a209c6ea5235a4722022913c4e71755338e91787e0961717842e984c1093602c40758506904f1e542e9861124a61aa43c487870e921d2c2f586071926176c2b08dc9104e2c2a66dc00d03992c2e92986a90f121e1c3a485eb0c0e324c3ca85db0ba615846e486110f1a17941c4837d1b9e1c5c3308663161607dc098842d04de48d2585c1870f1617942f0838707060df40e3922703f610a41f78d8f078a2c2a413c1870f161e242f285e1070e0e0c91486d30daa12fc0e3849104820fbc6c79227078a2c1c58586e515e11e5664986070c22183c2f592530f121e1c35487490a6a061c3c685e10ba60e1c1ba855709fe209c66d8ce309be49dc247842f10fa1a0c3ca820f101621840c7818b07620a546118d23802a3412611c78d0f16308a671c1870f1a1e1c1c3837519c61a0c93d820e99c71e343c4927c99b71e343c381fd0d0610bc22792770402338a413c7890f0e494c35487490aae324c30385eb0e960b943c68ddb0086209c0fe82010d06113c66d48278f1a1e24330866324ca107c20281e51b26327c0f183c5000e209c1cb87a310b9324e30892531a461e243c386a90e96184402185eb05ca1e349448da90cc2198c932841f03ca361c64981e3000e20943cfc0030f3b1e7c3ce52898c221e343c381fd04021a0c667844f1b514a1e3d18812a50b204c1d9926d8f4621a292ec79510c20eca929c7890f0e0df41ba925d0bda494a3efc7df0f6f23943db525d86ea1e343c4878706fa49b492e5279a492063a936c3750f121e1c1be927924d94a0e3c6878b0c82190c1df819b075e4a060c5927f90ce226440852798f1a1e2493c927d87f6198293cc3750f121e1c2ed85d306fa49e42b0527b801a31e25d9c78d0f1618843118bb2984718843118c22a4f31a9c929525da4ba19f293bc4df24eb0ecc939c48f24e32184937c8e510f949b617f874ca4d71aa417f526987361e4642a87910f1f1e3c0015267801205da403c7a3100d49963c6878924a9498e20c83a6a4c318243058df109be36d292fd22510f54876001921d02ed49762f79252a4b7137c9285259801e0732441c8991105495e4588880a4ab105c330525385fe1d2a928c48f047e493e4418899106949360d0818ca4971e2c3c3838306ea1c2438584fb056149264058795105e08fa923c5eb0f1a1e2c2f285e10c160fc43255245a42e20ba921c23b248320bc3ca880b031948fe1468d0ca47b0a3c11f523b905a48e647187fea46f095c11e47b391c61eca91ac4c1016948ce3c5878909861b4a918c8b1106548be4678796a45b009c051522b89820e9a5b9c6e716e548a63c5878904e21b52913cd4703423722912c8e310a9488e13986d4a44305d490fc003243b1ffc471878ea43723944304821919e208290cc7090556140290bc8e51015485630b870aa4270e1c1c18191038d) (ReplayFast.packedGroup 6 0x1e2c0bd81790c9520763d7881c97331e343c587890bea1b4c2f7864096ef18041d34951812e1c6e3e187a90fae03a238cc3b109b70e641e7d22510bd097e3c3878b17721e245dd877d04be0f3c2f585ed0be617ec3858c3b1bd637a438d86b10d661c645d38b77015a02ac51089ab0af20c6c074886b0fa90f3e12f87870f162ee43c68bb70f122eec3be85e10bb6174c331866109b60f3c2df85c30a22145c28d851f175e2e9c5cc89ab073a133c35780a90156288436a831b0d321d7428188e901d61e9492388b512a22bf6111868c879f136c3c687890cc2097c3c3878b17722eec3be85e10bb62bf435786b10d662e9c5bb84cf015602b41c6839d135628845cc857906360f3c435c7a511d21d6a1e7c7870f1a2edc235878b17720b3c0af877d0bc2174c3ea886b11b203941e787250172139c36f8503175d2bf612f87870f162ee43c68bb70f122eec3be85e507120e1c9a08a2102ba15e418d93350eba0d9416682cf11d223c457e89ab0f4a1eb445a87f10d1a04a4235846f008a2e644a8803501494d0612f87870f162ee43be93410e4e236447087a50f5a23a43ed934513564d260af80e8a68f088c237868ca68b1e243c38bbb0efa02a40538ba716ee15c49a1c3150eb94d0616782c91356029c5bb5335863615e4393875d103323642e4c8eb11d1136e3c3878b1772136c57e82cd090a1e2412f8bbb0efa4cfc5d393352686172440c52478bca0e241c3934090331e343c58c710982491c32145c98f0e1e345db82210f162ee4166825f0efa06a440b88190f521eac45b87d90d1a1724235846f01d22e644a8803113554d0e3be87890f0e2eec3c58bb904be121426d8afd059a4cfc99a878d176e08842e1868d116e1ea440b81a8a6830184052533f8d62145c2b88727267712c497088d8a66b136c3c687890cc2101433181e504be1e1c3c58bb917762e9c99a84c3098237a46ca86b32673002491a839aa66b1e2c3c693338c0e190a91ac85d100e05da26dc4db0d3a48ca5d8d2350319216e40288559132216a26dc7870f162ee426d8b990a361e343c4866304be2eec1c1885516ee4b0435585f117621ac45d380ab015a26ac51087890f0e2eec18d85790f162ee4167815f0f1a198c0bc80e90faa1e943f58129008a4cd25d8c6071bd121563c3878b17721e343c4825f17761acc6f4883b8c0e190226dc78d0f12198433187870f162ee45dd83831076136c31985f10d561a9c9608b770d6637ca26dc7870f1a1e2433186611076097c3c58bb9177637a435984db16ed20ee3c587890bca178434e86d30be20e74319885507dd097e3c3878b17721e345db87890bca178430d861f0c3a2bf45cc825f107617ec34e86630cc21b4c42a839d07dd20ee12f87870f1a2edc3c58bb90c3a2e6430f8afd0c361e245dd85e50bc20e1c1c18bb11076198c9608b770d664ccc0e683f70c3217c43538df2a6671e1c3c58bb90f1a2edc30f8afd0c3a00b45cc483b8f0e1e345db878b177218745cc861f15fa186c2f285e110752ec612f87870f1a2edc3c58bb90c3a2e6430f8afd0c3617942f086ab0496136c41dc5fd005a0fe226dc78d0f120e1c1c1866302f200b40e7425f8f0e1e345db878b177218745cc861f15fa186c3c48bbb0efa0e1c1c184db176208d499c86630cc24ccc214839d174e1ac42b8933b039e05ac0bc8b77062a0b2412f875d10764cf646e88eca6771e1c3c58bb90f1a2edc30e8b990c3e2bf401a92cb01654cce3c3878d176e1e2c5dc861d1732186c3c48bbb0bca17842ed84cf07de2e9c3589332a673136c3c3878d176e1e2c5dc861d1732187c57e861b0f122eec3be85e50bc2176c2fe84cf07f22e9c01a86b10a2e15c44d58c3d059e03a43ea87a511d21d525d8c4db0f0e1e345db878b177218745cc861f15fa186c3c48bbb0efa17942f085db07060df45d885fd0bfe133c1fc827f174e00d45bb86b10a2e15c44d58315059230f43ae88f301d21f763d787dc9763136c3c3878d176e1e2c5dc861d1732187c57e878917761df41c186630cc24b045bb86b3062a2ec41c6839d174e145c2b8875d11da1ea444584b497631e1c3c58bb90f1a2edc30e8b990c3e2bf430d85e50bc2176c26783f9006a02ca26dc7870f1a2edc3c58bb90c3a2e6430f8afd0c361e242f285e10bf6198c330840517620fbc26d88558f161e241c383830be21b5430c86c382f2071a26dc7870f162ee43c68bb70c3a2e6430f8afd0bca186c2f083f9006a26ac28f82cf006625440b086af0f122eec3be84db0d862ddc18a80e90faa1e94474875689b71e1c3c58bb90a3e0b3c3c68bb708de088c0b086af0c3a1e245dd877d174e15c407487d50fae1f6c3d287a90f5a22243e1889f11c212d425880970b961c8c003839709b61bbc42a88e311952ec63c687890bf619843318787176e1e2c5dc861d1732187c57e861b0efa17842ed85d3070e0e0c1c68417073a1b4c36e8ba70d321a6c0bc855f039e2ec401983db12a213fc0b0846f25ca2eba99bc27d0da94cd63c4878d070e0df40fd8662a667004c63a53258d4e4c92998c6a905fa093a997c78d0f121982996c48f2657000c44088b10f314ca6307867ca64f0bf408b53258f121e1c3a4855b0f29204e409926da4da0ec2991c38706ea007c00c820ea6430a3493c531f870e0dd400d8015041d)) (q (ReplayFast.packedGroup 6 0x1f14450414791121e2c3c3877d0bca176c1c4838706fa10b409880f514d22bf40508403181625cc088811315c22f4c2d08073066e172c0a38b0b895e226a57ec7870f161e34618877d0ba60e241ba83fb185e21ac4b982230d1222e43d588a10b9616442cb8c2915c203640ab4a698f1a1e241c1800d002e4d445dc93190be6198a435c5e507120e1c43548898f0e1e2c3c68c310bca0e241c3846108de4cd46058973083e21ae04380a08fe71f5c46e889e8a771fd43c5878706b20e3c2b8888914d20c6c29d886a8f8b1eac3e2453b8f161e1c534878d18621df42f285e1070e0e0c1be837501962b8457e83f125922fcc069851508d630a42ce92eb008a1fcc29d4afd8f0e1e2c0658ae114d217942e9800d1616302c22c83fb083e046429d40cb8bc2174c1c4838306ea032c954800d02ad1fce2f285db085a1e2c3c38133170a04641fd8c0a8a7717942ed842d0f161e1c57e8ae1170a302c1fd8c2f01f6165c68f812709561fcc29d87af112d2e163c587870bca17841c4838707060df41ba8b0b07e202949648bf312e6034c00a807318520eac6674b0b8f0e1e2c3c68c3100460034015802912e62fcc597864900e6188466e4afd8ba60e241ba80cb02a521ae3c5878706b22224534831b0fea15c425087890efa176c2e9837d06ea1d7447887ad0fe2049c07a886b0bf64b1c369869b0d3a0c0c2b18bd301fa30ba444c78b0f0e4d6c0538b850d6e21ae6da8d970bca1784435802b07e121ae3c6878b0f0e2fcc1e28c751bd200a432447f58f161e1c0ae815f14d2274c9ad80a7187a1adc5c24359871e12843c587870bca0e241c385fd08520e9462e835902be05844e98973006202921acc78b0f0e317425085fd074a0e3c21485e107060d642dd85c30a1a146461489d310d603d43fa802b25511fd63c3878b0f1a30c43be85e50bc20e241c380b901d6035406780a507ee097c57089730c360cec3fa486b8f0e31743c583590a1a30a428c89d30b8616ec3c68c31094217f41d2838f0852105c2b8877d0bca17842ed85d307120e1c1be813114d20c6c4358561092a1d6c2f888e90f4a22d43078b0b014a0fdc4b9861b15f921ae3c587870bc2174c617886b0a0e1404351849c90d71e1c3c5878d18621df42f285e107120e1c05c80eb01aa033c05283f704be2b844b9861b067603ec3fac2230d1a051445984af91ee1fd21accc5d071e105c1c685710efa0d6443584af266a172a257c38f071a105c62e8359094217f41d284290bb60e241be85bd111204c425748898f161e1c3c685e50bc2174c4448c2f25ca2b842d08c0b08b2022c006867f0c0e0fda972c5e107060444058802b01964aa2444c78b0f0e17942e985930b2e302c570808908b112be2b8878b0f0e1df42ed85d3111230bc2b08485095e1d6c99e888a911312843c587870efa174c1c4837525ca165c6148ae102a6033c058486b8ae21df4435889c86b31e2c3c385710efa17842e9837d06b20c6c188831914d22f4c5a192e701ea044c0878c2f15c2165c99a85cb25ca226c44e8c290f621e943fa8889028a12bc05c84850a014cd63c3878b0f1a30c42f285d308c211bc6058973010e116262ec38d0ae21df43588517096a222c3d488ed0ea90e3e2509375266a290c4dd87870bca17841c38383265e17fc2f983ef18ba1ac46cb8de9071e187c5879373838e00440e74c5d8bca17841f7878b0f0e0e1c1c1937317e636543108b2f18ba00440e35335948626ec250878d0f161e1c2f285e118621ac49ba8d97071e2fbc99a83eea6eb17f41d353738f161e1c2f285e1071a0e3c1f78bf2a6e303a49a28128a6df20bc466c8e511994db60d7935ea6d7122c927823aa6d34cac24553678f32000a9b2c78b0f1209f49b1c6030da94cde2f085e507e21e343c587890bea1924320934f0bde4cda963c78b0f124b1a9b0c62316594d7e3018182a6bb187c587535b8f161e2405480a70dad4d663728c26a6af1e2c3c48787186a1b94615535584fa180c057802903054d4e1c3838306fa0dd4008801b25914d463c6878b0bc217941f886490f0e1b745f9523f8f1a1e2c324878718622cb45f7862318e135fe6bf923f1ad14d3e3c6878b0bca17841c38383038a0fc4306864096ef13345bb534d8d660c541308727107223ac46c52d187060df4968534b87d60e8a9a0c85b02e906d63c6878b0c1a06d432152c78d3e488a69bc28d04bd1f263d787c8989b0b3c38d4bfd82ba4b1a5fdc6031a6d2f562fc878d0f1618340d8864296fb08d41c183750c1a18246b38df105660a3c12f49bb93762df42ff932e96fb1e243c68c4d0ccd2c4642d817294871e343c4934093771e243c69341008a1e3452189bb266a1e1c3c58bfd17f637a430e861f17aa00b458849bb8f161e1c5fe878917fe1acc35889bb16f94d163f588eb0fa9290e3c5878717fa1e245ff93450d66290c5be53458f121e3433381f70f161e1c5fe8bfb070e0e0c99a81cf1622187c6f493418bf6198299ac7890f1a17cc3304bf78f5622e2521c789008a1e1c3c58bfd17fe1ac44ddcbf7015a02ac52189bb02ba15e418d81290a3e0b3c3f58c558f4a1f540744c4d870e0df40fd464b8c12183463c8c55052a005462646498c9617ac32446dd98c231741e28c708daf1b742f686d699b707dc3314bb9870e0e0c66d4baf8f1a) (q (ReplayFast.packedGroup 6 0x2f4072883d0faa1abc3d2871e90731e1c3c685d306ea0e240ab8adf0f1630c406589d1059e147c3be85e10776140428384850dbe20e435784c30e464cec60e488d8f5a223241cc5d30bc21e1c3c680cb13a20dd41c4815715be0eec28386df0a021a8c3c58c31059e147c0af80450f1230cc3be8839093a20ee074838f0faa1acc41d43bb8f1a1e1c2f28389070e0eec0098c09014625c4420c073189120f63c3878b0f1a30c406589d1059e147c0af80450f1230cc68480e50d621acc3ea8c1d10772e0c3d280ad0fd60c5453348398f0e1e342e983750712055c56f878918661e2c61885e10a0212442ac8c1d0d6234cc67081351a11102e3c3878b0f1a30c406589d1059e147c0af80450f1230cc3be85e50bc2174c1c48387070602e400d800f002a007407280a30faa1f5c4b887a50f521fac437884b113e0c54533812b26222b7c41c85cb0b2e16842ce8c2d1812309c22c83fb01ba26ec12f840b06760e341b583f1042a2fbc91f8b710dba071433c85f90c8120e63c3878d0bca0e1c1c480a312e217842e9846308da11a46048bef1376116420c83f081971e1c3c6878b1862032c00780d101a6097c3868c270dca31e23d5c7890f0e1e34619878b18621ac43598c1d01562e0a390c7af1081050647b883c81970e1c1c1837d06ea4b24022878d0f0e1e24619878b186200a401580cb00460034596864913a62b7c4b882cd1876341466e821f028204d494a8d2f0256299a38fc77d11d21d7229dcdb51a121e343c385e10ba63774280849589c2309a1c7c2cf0e460d6607488e104bb22943ed421d8f1a1e2c2f285e104ba0fc410e85f3107508762f085e504ba0fc43c6878b0f0e1b745f78bf30a76097436e85e10bca0fc43c3878b17e608741ac8de90d662dec3c68789070e0e0c0e788890bfe198a1acc25d043a17843c385e507e21b743c58bf3070e0e0c4e981cf0bfe1e2c3c38bf313a61e343c48c750d662dec0bc866284bb1e343c587870bca17842e98387070617f412e83f70746105c1ac8c3117e60e3c59781cd0c26082c22c867c871f188463843598bfa17942f0825d07ee0e8c20b85d3070e0e0c1ac845915c2082e3c687870c26082c33f43598bca0e1c2f0825d07ee1e343c383830cfa184c570425d8bfa1e343c5883b0bfa051c3c6878b0f121e1c2f0825d06b2307a12ec61b028e1e343c3877d0bca17841c48387070609741c789bb08524bf40528c1d182a25ac0b0846f04461a3445a88b711721e943d487ab11d21f5c46d884d092a2dfc390871f10720b3c16189c904be035495448398f0e1df42f085d30e4a1b7c28380b901ca20e44e4471f8f0e1df42f083830a3e1c7c4e492a91073029c06780d514a62b2c12f831b06760daa390c7870efa12545bf88390eba0d7c18d872714a6147c39048398f0e1df42df85790e4e294c1678721814e272224ac6b305920cd42df8726871f17f43c68789080a198218ac31b025109760a3821d062a186c2fe878d0f12178412e8359a5fa198212ec4d10f1a1e243c3877d0bca176c2e98389070e30749ba8417085202944b5816108de088c34688b511721e943d587eb1142097460b849b0abe15843a580f50226294c2bc831b024d0c5630d85fd0f1a1e2c3c487870efa17841c185ef0c861984331926525fa491c60e896b02c211bc111868d116a22dc45c87a50f521eac47488db11420d6460a825d062a305c354874725822f1c5bf830b0d661d5a1acc7870efa17842e9838306b213fc36f86a50e064b0412f8b7f05861acc39043598f0e1df41c184950d56305c960856b16fe0cd63599342862b1e1c3be85db0ba60e0c288825d182e157c35592c116fe1acc164872684bb15ac98b421d828e1e343c587890f0e1df42f285e10bb6174c1c48387148617ec10e84cd082e10a41d28c1d183e1b4c05283f70d321a6c34e896b0c3613fc2af816108de088c3468c15182e22e42b587ab11424c5a10ec78b0f0e17942f083f1266e1b745f993370bc217941f885fb258e290c357878d0f0e1df41c3838306fa0dd45f7821d039e07340b5827d26ca06145bd869b248e0b2418a82630602258441c8bbf02c2088c3d2825d1092097c1b58191066a2d6210ec5e10bca0fc499b8a68828f051c358835909421e343c5821d001e00441c785f316862df43048afd0c812df66b38d0907060dd415c8df1052a097a5a1c78d0f161e243698b990bde2bf60168642871f004400785e50bc20e0c1ba83ef15fa274c6f48d051aca17ec963838f1af52bf6008800f070e0e0c1ba8029038e02cc13e826f1a12359c6be838f856234da10ec1470d620e3c10e49738f1a1e243fac5fb0cc50e3e2f2838706b217841f88147071e12841c1865d0fea4d4c95480d301a2097c161897315c30734534cc7113a71e343c389d30c3a4d824e9c78d0f0e4d745f749738a2e1ac4250878d0f161e1c3be83830c362e643208649267e2df49309319269a2e023fac5e10bca0fc43c6878b01661fd43248baf269d1fd62f085e507e21e1c44487f5247d22261c3838325e51fd636e853b961e187c638421d8f1a1e2433185fb18e9051e1ac838f0ae212843c6878b0f0e30c43fa853b13a6146405880b31112051c022841f00c6017c0958b4312e60874534878b0f0e1df42f285d307124c4422c8ae11816168403985cb0126) (ReplayFast.packedGroup 6 0x1e341ba85d301720e240a98adf017602f43c58c310a3e03dc29a878918660c6c2bc815d05ca0b0c60e86b11a66049c36b82730fda346c3d492510593222c25842c38f0e1e341ba85d3005e02e41c4815315be1e24619878b18621df42f085db0a3e0b3c05e80bb184e097c24885030dbe1c1c38185f105861abc35984cf1706181412092d085870c6c2bc875910321c8a11cc7a50dbe236439140f78f0e1e341ba85d3005e02e41c4815315be04d402e80f7047226ec1ff886b12e2014463f800d188908e63c6878707f60b0c60440f7805e04d405c81210bc20e0c16480f725521eac9aa8ce081ef1e343c3802f01ee17941c3838900ba02844b8813518fe012400187990f3620cc07c812113a202bc05d825104de08e466242c981721e343c3838707060df41ba800d0032005c96489d1116a02f405d883b0bf2309c12f86090e0617c2161c7870f1a0dd42e9802f01720e240a98adf01f22f4407b8139026a01742f2838707060df416188e711d223b43d887a50f5221dc44e82c9001a005c05292c9038a25c44e88b2d081648fa164c7890f0e1e34619857902ba01743c58c310efa17941c48387014231fc6608971000a118c00185cb086a1e84288851b24d90b0e3c3878d06ea174c01780b90712054c56f802f0f121e1c3c68c33063615e43c58c310efa0e0c1be83350eba2e0c357827f04821eac12f80bb13a100be3c687870f1230cc18d802f0f4a23a42bc877d0eb5050e30283a481ab02ac01b40cd8f0e1e34474878918660c6c2bc878b18621df4358875c81230c6c2bc808f82ba04a2017c7870f1a05743c58c310faa00bc4e8851f059e0392017c7870f1a023c5c188d90f1630c41c3838306fa0dd404892c90f5602ac6848c1d04e6145c01782cd00522cb2017c3830f563424521805d19060e1c1ba837d25921e1c3c5878d18621df43938723005e1b7c4b882b5009e097c5a089610d3a1974919409180ba1e1c3c685e507120e1c048897101d60292048c7870f161e3461880d5184e144444e87f70f1230cc2bc815d00ba1df40a1835b0586097c06680eb15be16742e58149012231120a1c8d90f0e1e340478b830f1630c406a8c270a220b24424878918660c6c0ae805d0efa0df41ba836b0f5603ac39186e504be033456f833717a2090417f80f502863112164c78d0f0e0d9410f821b165a2d043c3878b0f1a30c43be87ab01d60b2439340d58f0e1e340478b8311b221243c48c330636057402e878b18621df42f28389070e033c06a8adf04be0b0c19d836b0f5603ac05580a5183a25c428b821f04361c9c5968b410593186c444408f90921fdc3ea87890f0e1e34619831b02ba01743c58c310efa17941c48387059229a44e88acb0b76144428d8c2717de2d0c06780d515be097c19d836b029201bc0508971011e2bf25a1c38707060df41ba802b2591023e3c687870bc20e0c1ae821f011e2cb40a4803515be033c9544afd8f0e1e343c58c311596146c5f78511184e1f5453489d1059221243c48c330636057402e877d1906033c06a8adf04be0cec1b5821f165a00d4622402f805e00c44e94143913a1fdc3c487870f1a30cc2bc815d00ba1e2c618877d0bca0e241c386e504be033456f859d0b96050c0378091014225c2565c7870f161e3461882c90f1230cc359877d11b21c8c36f87270faa29a456589d095c3309c372825e95972b2c3c487870f1a30cc3c58c310d6609441c1837515c2342436b84c312c217ec12f92c726a60ac2570c61b0f0e1e2c3c68c3104a2048402e85e507120e1c1c180eb014a25c402889bb15c2274c00d81cc95c317942f0930307f12b2e02e8c8301d63112534c2c902ba147c07249c98f161e1c30b82a90d4a1c2a4b5c15f26e125863c3878b0f1a30c42f085d31a1a140c9ac484b86d6039c42587d791ba1f5a4a8c84b06d5236e2fb8640902f083c5b841938f1a1e2c3c383870706181c32085f9032619fa1ddc78d0f0e1e2c2e98389070e0e0c1ba801d0032007c0ab81cd038a2b7c30585f90776190461383b7017a30240398cb68817087c3c3878b0f1a30c4167851f02be1df42f285e10fae205c46d80e70172032c1fb861b034e1c940c386df1075032e3c687870ba60e241ba83b700323024624815700e62b7a02ec7870f161e3461880cb13a20b3c28f80450f1230cc1be840b06c20c6c18c8a67168204ac973805d137625c4234883c88171e1c3c5878d1862032c4e882cf0a3e01143c48c33081617042bc857514ce26ec031805f168225c410d883d82be254238fc7d711ba1f0a205c7870f161e3461880cb13a20b3c28f877d08161c7c00c800d002e22d430d89610e4a1c9c36f86af107620f24b0c7870f161e3461880cb13a20b3c28f815f008a1e24619877d0bc2174c1c4838306ea236447087a50f5a1fac3ed831501ca299c095815315be02f405d8c2704be14041588485046a4cfc9a688b7983a02b45c148b58bca17841c38383039a0fdc91f483b8f1a1e1c2f085d307060dd428382b9184e02fc12f471f88161e1c3c680cb13a217842e9838906ea055c56f871f19fa02f461383bb0a0e1b7c3c3878b0f1a30c406589d1059e147c0af80450f1230cc3be81471076307241cc5fb24651c7e3c3878d0ba6102c1ba838902ae2b7c3c58c3101962744167851f02be1e246198839184e)))) (q (q (ReplayFast.packedGroup 6 0x1b7432481c50bf2190430482b90c962eea28bc6a10e951256409818c83270e241c18023002a178400680f3002e064c3d285f70f1a1e2c2e9838706ea145c24a82b90c121a943218727038a140413784c1016512563c3878907120e0c01180150bc2003407989d503261e943c58bbb092a1e2c3c385e10ba6140428386ab0c121c2a28bc7870f120e241c18023002a178400680f313aa005c0c987a50c361e2c61a85d306ea0ac45dd8517017e30ac28085070c12324a28bc51f059e057c3be80e519e633bc3ed828f114a23843924193804601bc3c487870f1630d401785e50bc21ea43818c210a2e1eb430e861f17ea2cc41fb8033006a064c4ba89d502c211bc62680948f5b008c0068c708e071ea43d68db300461e243c385e10ba613046ed80151a0a140438147ad8f52008c03787890f0e1e2c61a802f0bca178430e861f17ea2cc41fb839d0066064c01a8bff12ea2754233871b82c20b3c28f871b01291ea600c80228f4b1e343c5860b0f330f6446d475983f610b433342cd859a06a228dc41900cd0d662b9896a832700bc3c487870442088c598803312e9008e3c487870f1630d4017877d071217842e983750f322fd4235861d0a36064c009800f02ae2b8c3d28db31a0a0d644ea8023005225d45988223059a1a2c45c88bb11be1d64392435982b61e243c3878b186a146c017861d0efa17842e982cf017a30ac28386df06b21c923d2c7890f0e174c1ba83890326003c0ab8ae302b6004c017878b186a1e645fa861d08d61e343be87a50c9225d4014822313aa1a2c3c487870f1630d4167851b005e1874235877d0bc2174c45c88bd1176229446f87d910da1c9407383d10eb31b7c273875883271ea43cc81928f531e1c3c4802f0f1630d43cc8bf50c3a31c20c9c78d0f16064c32447998f1a17942f087ad076e1e641fb86070f5e4c523ccc7ad076e00bc3c387890f5225d4237822302c21e2c61a877d071217842e98375001e00b4015815716622754571861f059a147c34588b91176237c3ec872501ce1b7c3cc47af8f1a1e2c2f285e1070e0dd41fb83f10bee4ba432147ad8f5a4c7c3c3878d0d051eb63c48787181a1eb43d489750712174c1ba815710822b8a3d6c02f08c21e1c3c487a912ea088c0b0878b186a1df41c485d306ea003c016815716622b8c30f80730d16025445e87ab914a1f1a3d4c3890bca0e1c91647a58f1a1e2c1c485e5070e028c01380250c911e6e111846f01251e6605e87598a0e30aa393c78b0f0e1824384470d89220462381c4e118551ace26683a4892b1c3424a46b18d3217d4319c6090be1102e31985f0862b15e42058314892b1e243c39357092a30aa21ac579063610d229dc8a50fe1144634c85f0892b02fc68643bb8c0217c207bc0f714c628c408189f081ef03dc55580fb179d0b2669d82ef1b050b0e3c487870e9908e63d787fc843b00bc3c5878717a6187c58040f781fa03e456d40cd83123592065cd651bd60a3c6bd405d84fa07ea017c0cb00261e1c3c5878d186200bc53380cd00ba4d6c4e8815f01961df428f838f0dbe17842e9838306ea004400782b90a0e2b8202ec0cb019a01741c487870f1a17942e9838706ea0034008800f014233840ab897115be01c440b40cb81ee1e1c3c6802f14ce4d6c10e87870f1a27442f2838707120174052897107760074065923e843b1e343c38789043a30ca07bcc75019b1e1c3c6802f14ce1e24619878b18621ac435988b6805f1e243c3878d18660c6c2bc878b186208e460e802f019a274428f80f6819b00bc3c487870f1a30cc18d857902ba1df4288402f819a00bc05c878d0f0e176c2e9838906ea03d40a98adf01f203ec5e88c2d0aca15843a382c313a21eac41c8dce8473033401780b90f121e1c3c68c33063615e43c58c310efa176c2e9838906ea1ac428b823901ea054c56f80fb185a1584242875911da1ea416442398f0e1e2c3c68c310f1230cc358831b0af205743be843481ef057416780e9268a049a066c7870f161e346188239183a145c3c48c330d62033407b80f5063615e40ae81210efa049c05887eb005200ac3d28b2d13a6236416687268473033407b878d0f0e08e4616855901ea00bc3c48c33063615e40ae877d0bc2176c24a84cf0d5e10d224ac0b90f1a1e1c2f085d307120dd4006801302ae140456f8c27017a27443d584cd0a7503363c6878701ee00bc11c8c2d0ab212543c68787019a1c0c60e40cd8f0e1e2c3c68c31070e0dd41be8383005e02e496489d1059e147c0ae8c5501991c0e3c3878d0bca0e1c1c4805d014a25c401780b90bc23114065805125fa26ea24ac7870f1a0e1c1ba837d070602e496489d10bca0e2402e80a512e217842e9923f077631b4280849518c108e629a85d3005e02e41ba838901ee048408c81570112100a07bc78d0f0e03dc61687870f1a0dd42e9802f01720e240a98adf0b2e03ec3c48c33063615e40ae81270fd21ec4449853c81ef1e243c3878d18660c6c2bc815d0efa03dc11c89d10a231eac21ac12708171fc43d688f10eb908e607b87870f1a0dd42e9802f01720e240a98adf0f1230cc3c58c310bc2176c05e80bb184e097c2058239183a12442b185030e061d2a11cc2cf0a3e0c6c2bc815d0f161e243be838306ea12843588d33024e1b5c13987eb04720ad2205c02f0f0e) (q (ReplayFast.packedGroup 6 0x1872017c033032e236440b80cb0c361b841be8375060200bc3ca806f0bc2174c307821d1082141c12f89bb05911b8646d803284bf0dd41c182b30f1617842e989d10a0e097c5c386e11719236601985ef070e0e0c1ba86070c26183c46d81c705724a62019c6130065205e01785ef0f121e1c1be83750e961d242ad82fe81970e1c1ba879500de083c3c687870706181c3078683043a35945708db301960acc21788b709a2205a440d3251abd00ce019879500de181c42088df1bdd00ce019821d8f2a01bc307884111be37da019c6110dbe25843ca806f005e17842e988411102237c01982c91376156428380d9023d00ce3ca806f0c36210446f896111020dd41c3820f0066087436f837507060acc3c585e10ba627442838b8d0dc223624b0c79500de210430888df005e1b7c30d838706ea1e54037820f0bc2174c4b089bb0066141a4b0c61b070e0dd43ca806f041e17bc1c1837d060a093c15c803392c200cc1008d6c92eb1c5c37649718ab2100a46fc02f0bde23463c487870aae1d2245ac3b310171bb443286e391622342017c611005d187600981cc805f184c017438980ea01f4499402f8c1e00ba019c78b101500be017879500de17bc3c48787108222043a58877005e1e54037838706ea083c3038383056617842e984ff0dc62b8446f81cd11b60dd41c182b300de1e343c583890ba627440ab8ba9175622d430e80331721237e1ba83830566033446c896113a123663c6878b11b122062f787890f0e0df41ba830105fe15743a448779b7a21dc6fb46e38c0e1e343c388170d0636e46b48deb085e1b8a419cdb31bd6137c6ed402f8c1e17842e984ff005e36e43ca8d6904020e1c1ba806f041e1e2c30388331bd610bc371888112e2236c405ca3114862bac30e8ae48dc71e343c58b6516ce0ecc30f9280805f1e5403785e10ba613fc2f78607108220cc2178adb12e200bc14088db0dc6010446f8201031e202c472881f15964ad42f582e50482078c0f2817e91bf356c26f8d628dc703343ca8db31aca2b8445b40cd8f161b8c555402f92e2181c1c383750f2a01bc107881711be2b844ba802f01992b861008d6495b70e0c1ba82b90bde092c137879500de2104565c5eb0f1a1e2433185eb0f1a1e24531c38706fa07ec20f8660916b25340388a9290ef137c6f346e38f1621dc61188b4805f1e2c01786e30dce298a066c78b0f0e2b2c01780cd161d2b2e37186e717cd218641788e510c20eba555c87717ce187c5834a6990ce063a3ffc8e30ffe05ca533d21710ad28c63c6878b1461274e0c7879d80061e7440848b9910222e46dc48819102274a3cac60f0f29298e6118b24917336c42718cf89103137c2738d0090ef1e3445c47958c261e523d1c4e111251e563d18a630f0e17bc3c487490a6a1d2c17285eb0f1a184443b82fd0f2a34546b48d5b14ce010c2ab844f1ac61a0c26f81fd091e2204458882303c607943314a678f0e17bc3c4874b05fa1e546af48778c22181c3c385ef0f121d2429a874b05ca0e0c1be837505660bfc2ad88771772299c4ba801513a327446778d7f0522353a533cd7b1b6637ac065925b1bb5298e3c385ef0f121e8c3a48cc30f2a157466b49d39bc6138468648b99646308c5f2402f8f161e1c01789d3117218845f94a438c3e18845ab4a3196da2ba43118b54937717bc2ac849e91270ecc444c00310c223943c947a38c26184430786071bb21e343c38ce7089e1a0c20181fd112615646b685e10ba613fc43b8bb9080614d44dd87a31b72222414a801519f11e8e2018535111200543c6878b14620a5468084df0f46062c6118be50c3e2f9a518cd0d1bc613843d1848f031621f461189d591ca4bea444c38306ea22244bac78d0f1625d45d98b930c3e2e524ddcdeb1b66376c26f87a3031e0a5469148939376184c30785ef07060df41ba8305112526ee22784030c2626ec2ac8d6d0c2236f430785350f1a1e1c34181fd1bee360c6f3828f09be1e8c0c749bb8c260dd4307838305660df4180878d0f0e1a0c0fe8607059226ec51889d51ad928c630986070f1a1e2c5c58b8d0c3e2ee457749d58c1e184c00a89d19afe0a3c14a8cf29377359406592791af525d63c6878b15ee2be430e8af092e3184430389618bca1784474c00f07ed237e309860711b70e1c1c1925891b32ea457a861f175522e63c5878713a62cba40bc78b0f0e205c45c86e30dc22d2245cc7870f16205c12f86e516d522de942818e916b18745924893849e222600a82b890ef17942f0886b801a0fda424c5eb074521062f285d31066184422c483b94fe256241cc1350f730214001922f0f7120ce3c68787070e0dd4341867d0c26083a074c15d059603a2346c785044218843464819845a028240bcb4b16e62d9a1fac0ef016503ce01480f28467120c11980a287e70fcc2ef83f48ffb11c45a847f388f215f42f4468b8f0a1a2a067c167019e055a3f8c2170d111b4636885850ec51fae3c482dd0d921cd23edc31b0eb51f1e35086328f6317dc9a547af8bfa0e8a3d6c5230b5a11cc2f447a98b962c2c0a4477d8cbe4dd2094c16100a215dc094472782ba0c5c02781288e07000c67181068c971a74261849c83270b3c28f80e58b961fcc07240238326008c3c6878b0f121e1c2f285e1070e0e0c1ba800d0032005c00a83f117ea) (ReplayFast.packedGroup 6 0x1d2a653d2651b2e101420f8397000e329a98dc1d3100a05ca98cc03f0f3d4c5e26780b6a62b17fc2f853118b922132986cddb095637a2981c81110aa0e5a97ec00902e54bee927848ca5e71fc445992efa5ae1da2976c79d03194bae2028666a5d32fdc47e52e78f864b963eb9348a5b737246d483c51b1d4b562ff8660a5a336f46d283c51bdd1d663c687890bca176c1c3837d0eb14b3620f83fea5934994017878d0f161e242f285e1070e0df42f986410cc6198432183f1083e06fc0fd52c7800e30f2932c5fd24c94b0600392bb878a0e5c94cc3cf075d4a56017930ca5070b5c39b528182c2226c42787c50fae02541b29348a4f704c419380b2a4db15ec2b252618d524ad292dc5290a420ef292cc6a70ab61272925c889075d491e38b8626a47f0efc322523b8e2a1bb2682c4df07651b86370823a9a073414681838aa4671724556522f89c6122a916c28f03194866353928e9be30a540c64deb89a2379e250849a9bbb13446bfc55b15f135f6148823e9af70c94112838a9ad3184c5184c9f993e32741c54d2b9a5634a41c54d678872492c3454d6584124aea6b1c7170c55356e25586be9a9f0a3c11d4d3b8336062a69bc4ab206d34ce12881829a5f0a3c61dc18d033630ea691c1bf0305347e371880e987730ec0c14d1b81d602ca60bc4e3182d345626f83b09a1b4b6c3b4481985b2073223ec47d103134265fa90209a03007c00c8f9e99f313441d94cf387d64b4a677d23126cd338e90f817299bb159c1cd4cd785ae1cd2667c6a709352c4658883968577004474d42b785760dbc15b4cc585de48f2661c00f2049135e1e184d707613306353849c996f17dc1ec83a2992712f424e4c8387b231fe26092d298f3134424d4c7585c21cd2638c6a718db181c2f84c61880a0e9a62ec1c30e69315635385f0989b15042a685e8989344ec1008fd8988b12fc24d4af98d4e127a17ac12b11be046405880b505ea0bec0b18af8987b1e441cb4c3b84a208ea61ac2fd11bd30c61df839e985f00240088e8a985b1cd43244c298d36309e2fa85f098470a445d44c17852a0322605c3bf072530261ed83a497ff11c41d14bfd84022fd614a818e97df1f2c0644bd38ff60daa555caab11a52f463548bb2979f08040c7428785260a1c4284bc790f2226a5dfc25702ed2ee629a848e976717dc2f84baf801239aa5d4c25704752e661df84a107492e4e376862303192e3612882e504912d661df8b5907492e2e1e283b0970b1bb43748b838efe0cf4575caeb0ed12e0613e936c96ff09445bec7170d792dee1d18b73874e0efc2508b7187622db6938848a965f2cbc0a14b67818e1f349b34b658f3e20d411d4b598942122a5a8c2f516a12d5e23e80a296a30bec1c54b4b8a6602ca5a4c73b0be12d0e1a781569683094411e4b2f877e0ec2592c4df09c64082587c21712a12c2e4418804960308ec57ed23b02ed2be616d838a95ef00140b943bb8d360eea57ac61114612bc6255848a95df03ac0584aeb914623fa574c3bf0285129642084a50b952b86095806a95b718141d34acb8d520bf41264aab9106122a521c9d50f2528c634d927a93a31d9437448eb84e60932472c00f1cd9238e354824c91bb04ac05a48c58d122fdc44d48c18dde123c3b285350ea122ee007903091630574975419382be064a18ac15d062910d61898bfc871f1e0c1c743598a320d620a3c15d0869008e0a380229157057494a48a9805e4a0a074c51901d11fc63c287f081e70b7c07947db8f021f6a19ac783066922963c5931a91330b4c976486d8f164b32392c7830e49049e0ae81268ed31dfc3b447678efe1d9a391c7830e451d5e3c08756812f058404b409382c2024a071c15f01c5039e0af80e68ebb1e043ae47558f021d523adc7810eb51a263c28688908b229443647fb914a1fea001c845000520de42288368fcf21143f347d1908a1f423f2c8990fc91f3e44c87ce8f6b22643da4879917621e2438c8bb10e120ae45d882a80172374005489191ba2242445c8dd111520fe46e883e912b23ac44a486f91d621ba421c8eb1085229e45888c48fc722c43f148a191ca22aa44fc8e31181227647188a88b97229c2e5489b9142172a427c89f0b95213644e85ca8f4f226c2e5436b909e0daa3d0c84d06d5002e3d3800a80071e8400147938f26000a346c78d005e1e1c33e414582b6051204ac161012905260ad814888d711ac34640cf8b62033a3fec5a70ff91b463c486d093771e2c96a481982d220623cdc1610f3525863c2934691ef0b6496040a582d2029204fc169013d02760b4809c814705a405140a182d20282098c1650261055e0b1815682a7058c0a947398f161ce239bc78b0e6d1cd63c587348e671e2c39947318f161cc20aac16302a91dee3c3877a8ec71e243b1423382d208ca195c32b25cd21461b585cb25de214246fc12b0239236e0078e7e8fff1ffc40448d9976205ca429c0192209211e423836a90830dac4298850907300347304829807e20e20dacbd5005e1e343c58643036a4d3a40bc8f710511ef690d88008f77375426f8dc0806700bc3c587870bc2174c01945178f121e1c28b47958f121e1c2ae86a10e911b8690d882e87070a04164c4d1116d097e42287bc843b22643dd40cb89ce0eca019c6a524321c2a017c387070600cc017860b0c32))) (q (ReplayFast.packedGroup 6 0xe2e01185e88613008c1c54307860e0db41844a7b826a0a445494a778a6a10bc2014a63880a10bc1ff4a61a55202ba3acc75915b128be07d8a2e939300e43cf497d9106231a4b9cb0b091923d6927823c91a300249a083989173066c0c148a98d56127a440c5a3068623d243bc3430ed1216e4f380bb130920ce4ed80bd12f9208e5208abb01f22f023fbc55b02311eee4ec8a7b01fa29da3d2c4910ac11e363e287ee8f17139c14a84948f130a3411d47878d3e17c23accbcd01f2298235bc03f1b691a3600483968bcb12ac1cc45e1a46208ea28bd21f25f911561cc885b25f90dd60a487f72526023a105c559080106d65508a89017e2632045c41907fd00ce261849a805f1b7c3b54023804637640da808b252a00bc0198d750d5217c42fe84548067008c0198dd51bb24a540fe83750d4e1a3421785170eb236a41058d5f0ba70a3c45b45178066008c94a93230d6d0dd601792af004606d40458455252900ce0118dd90a2e0dd40194455a6464b6a1c3c00907350df60d0818a8417008c2f285d3041611620dac08b077e00bc3c6878b0be61902045d295070e06d404587a506fa1e343c485fd0cc6198421481fb17aa1a34217802303fa357c4548da88117008c0458dc8836b022c0da80231b9106d694a81fd005e1e343c587890bca17842f986430c82066c3ac81b507e206fc346932f0cc610bc20281e50f0e115469e88a91a851e1e0da8d871152355a22ac00916210b0e92b848c81170b0c011808b06ea145c6ec4375846a008c017878b0f121e1c1be837505ca0c0417f86a10e921c2438585350ab6134414092511b81022e1619295070e0df41ba845500660c044e4820f01161a32019c0230f76272444080328f77008c6ba44558586145c94a81fd005e1e2c3c38d8313921a946b684550e121c2c3468dbd09a20a043cac42f116d00ce4e4845500651b7697d823c8bb717ec2f842c380460b0c6ec85db1b824c9436e8d5e8e3b0a04128824a8dbb008c0088c688bb7008c6c787890f0e176c2e984850dba1c746a380090f76217440388370f2a35d4354874b0e920bf42b0479580461e243c3879505ca075c3a581770d36095c6e747bb80461e343c483970732101425586610bf6373a3cac0230f161e2411e923704a2373c2fd869b0da90b0e0118dd90f0e1e246ea878d0bfa198c330842919c2373c38b87950e961aa46ba86a7058614d41c3837d03f6208c43e8885114220dc315819b030609443dd48239b82123c24686b70942050c1ed8c688f77008c94a823b05224c7c67e479580461e343c485fd0cc619842148c9b03ca4a540fe802f070e0df417281fb007a17c40f186a9103e208c6ba88a1246218ac11e8767833634ca22ad295005e1e343c3838706ea083c22a867c8eb34c8c94a471d8f1a1e242ff8cda8dbb008c3c687890bca176c21692d50eb11ade3dd8da8819b10141cb40238f2a03342f085e524ca25cc96483ef10ee1abc2ed85d30dba008c6f788d1099e13fc419930d17b5008e932887712e64b2406687950dba298c346842f0bc217941f7929503fa1e343c58787004623446fb8717089e2fac5f98ce700820ebc42f8863113a4a6c3158085010608841a185a308de1da430fd2e90d11008e36e8795252a25cc5f881870bc2179493292c907de21dc357878d0f161e1c2ed85d3099e13fc0118bdb17c62f7c5ee88b90b361c5c38e861f01721d9c58288fb032220fc5c7833d052d008e2e987950bc225cc27f85db24ca21dc35784cf2592033436e8a630d1a10bc94a8bf10bca0fbc3c584ab1bc6008c38b8be711721b9c5ca82a7075e35e443292310d6d298e2f085e507de1abc3c585db1b7a36cc6dc88d10e2e133c5318db08dbb1e5494a897317e2033496488770d5e49943c6878b0f0e17842ed85d30dba4b4446884cf09fe32cc6d98db11b7212ac38b8c19183e304431086e7163a2e8c0d792129967499443b8973259203343ca868d25a22344357842f078a20cc6ed930d177f2db41d94795a52a25cc5f892c924ca27243ca92d10d1a10bc94a897317e227243ca80cd1b0636f41d7885f247248945df8405083e0e5c0038cb2977f21dc066878d0f12199c33081e50bfe35340048bbe97e300bc3c68787070e0dd4107844f0cf9298e2558bde8d6f174c2f084ff0f161e243c38db1078a378c38b8bf117ce2f7c5f986b70dce08ea3cac37d06ea145c3ca82fe819b49944b9878d0f120e1c1be80cd14c617b46ca866703f64b342008535085e361c3c4878706fa0dd46d288d10e9615746c982ff006649dc6ce4d95819a298c2f692650f121e1c6d2874907f61a32066c87724ca25cc9648d951b0e17842f283ef252a00bc3c6878b0f0e174c1c38375262a369433e844f11a21a841078d9309fe367426f8717019a2f9c0d786dc9bd31c5c37448d18d4e23426dac1350109298e3c6878914c6198a6cbd235072d329e0cd92fc92e700bc3c68787088e19f243bd265005e1e343c48787194e17ec4b98661083e33846d28cb3000e365c34e8699007a19f421784471b7a21dc4494d978f121e342fd8661083e25cc017838706fa4c540fd4ce1805e0e1c1be8a3103f5329e6f992651b2e4a540fe802f0f1a1e243c3867d089e10bc2238ce1259236d40208de9078a0ebc42f8863244a208465386670cc207942f681e305ca) (q (ReplayFast.packedGroup 6 0x4fc09c884aa77b0c6c2bc846f0446147c1678851026e064a9ddc5790fb54ee60b18aa302ca0d0c19d80f70df62e229dbc25d276b14749a453af8af21d72539c5e302c60b2c1638a73150e1b3c43653a18bc60e040b1890111e61dac36f87350d5e1b1c9d746f98bc617541c083730df21cdc9d08734a7671bec07b53b182c603e40b48935061e178c1c087eb0e6e335c9748ad90c361abc3ae88ef17ee258237dc5e30baa0e041b986fb0e6e4e8466b53af8eba2b62991c16502ce4c8a9d6c6c90d8e02da9d5c6cf149d13a6427889109d14ea60b481631256088c55253a782c6059455380fb145928be0b18165145d2b5e0b48163125611bc2318aa50ce22a724bfc16302ca059c4bf80fb1319297e52f80f915ad4ba607c857915b1265e0b1816502ce265c07c898697a71f143d04aa981760b045e98148945f28bc554424985521a9412586a505521db412486130e164a5c16e93a925d21d2417c93ab274e1b342f853ab8b4a0b7429286130332007c00d82050a020c242488d3ca753184c3b682a90d4a4a5c38585250d924af439c53a78c260aa4352876d0e164a5c29287390c6e17c2974c2a906531a94127424985e64ba41948248a74b07a40b953a382be056c27080c482131f84084405b82ba058401e805a8fbf05740b0815b03ae074c08387df00fd044608885818b0204c29d0cbe30ef54e7e16e86cf0e71029611680a4a73b00fc001539b882e10029ccc04300054e5e34c85daa72b0cb49c9c22503f54e463508750a71f10042388402a71b1a6c3af874ea717228440046d183ee17fc96d84290cca1b4433453898d3a4c529c3c60524554e162558b7c9b270d140c28d9326bd313623886a7163a1a9c57c8c4d09394e0e25b92d2a70312e42778498a6db0be4152824e9a8f25042d384008fd318245d944498bba17543f48485089215842af8d4726794d2e30583d90bee19126a3c16902ca01940b28163022e07dc17282fd1a8e4d2c6a2444982d205949b683fb00ce4c949b683fb02ca05a40338448a6ff0ebc161c2c310c9497692e887ca6f70ecc938848888930054224936d085e1fa429a927509c24d92224d37b26da0fec224934526494dee9b683fb268a4de29b6d36d001a4b349bd537d8eda4ca29bdc03d18854de601e8c90a6ef0f149b8cc910026310a9b6d2cd26494d9601e8c80a6c3138c928535d81be007427f5325807a4c929adc4df09c2342a9acc0011b9d4d5e0b2816306f60dcc6a1535385ca045a9a8c3bf0336191a99dc0130bc605a42f3816707de34a699b80368fd34cec02193511a5215743f453518086155c2ac8d38a69f05a40b28064a69b0104669534b82d205940b3806503ca4d1c12880aea68f000457e534582d205940334afd95fa08f299dd33b2687010c69253418e521b5299fc60f0d4617c299ec03d192d4cee0b181651b7e1fdc6eb47e98ab23792093c127028a12bc3f44d978012365a99bc381070a4dca30cc5e30baa185c30c8506a66b1a7c125532f99de08fa992c04118f94c8e25080b6a63f128412880b6a61b01c463e52fb878a317a97ac41f0cce1d0420052e98d520bcc3a552db83ee061296ac26f26091e962bd85a50f494b4649980bb12214b262f98c6ca5630b442ff81828e3f0f141d74509859e147c073871f0129141628485cf0a0905562db815681b71aac06d824f02a20d240aa84f52561036e355834f01b60554958c5ab093d212620c884889e31c4c38584f10e714a560fa81ef061107ce0f681f306114a4e245925fa4be0e62224c44907fd1df613e81828daf1df436b52658c2e4b0a91ac44f07fd484e270848a9bef1284058409d813a06ac11681809be704ac08b4def883e07dc0344de386ae16dc0aa4ddb894202ca6ecc1b10bf20b740c145118c0614426eac3c5072d373e2558d749b9314bc295814295b7181456d8401074614a42d3857b08e60e2a6d4c5a51b513706988875c9b7b09d40ddc1bb030536e638587130a4a1ce20e7c2e10c6e073a6dac71719b7336c3154db3878a0e626d8c55715f136a629187f29b4b0b5c94187390dea176a6cec29f0611365620a83d70715364e1698d8e81b70d3c06d85b102ad363e115831f0611361e0d8860d0c8d360e0d88180876b0ed422c4d7b8022312a6bcc16502ce4ac26bacd57073535b6442848a9abf01040014d57a4be12326a6c4e124e9351e0b4816506f60e140fd8d73083e019a6a1c301022d34f60b28167016134ce120811699fb1aac24d46d18652194c3688ada99cf198c33283290b1316243b14ce1878a18a41d78cdb904e22b2659c5fd09820e9c1d2849b093a0fa42d287f2993703241d98c698fa221a2626c521183f16b41c54c198c1e1db43844c118e8a093a372d21724360ec4372818c88ab002422a4bf3851a4bb25f8c2d719ae1ce437a86ff25792fae3808cd697cf149439b4be38c0e30a2556c4fb0d46126a436c2e110d90af619982bd155928162e4875a9283105c1ff46398c72014402c89408c732814029891c881718e42054bdf8a661ce25eac55708012e8e350929e972b10a41d14b8f8d1e181c5a883550cf92d46303868f0d012c762be858309392c460358067045a028a585c68f0cc9008e0118d7a85eb008c17a4b0580463132550c02316a11fce01187f28f5b008c3d6471180461c422f4c02325e9) (ReplayFast.packedGroup 6 0x248c08d85e302b2171c2e0846908de118c4118a5d148e195c329875914161d6c479884105960b0416789fd143a285c31e866d1b49023e08d808f025203e4176812281f305a40b1811b011e03e449a81650f0a1e0452e8ad90ca6195455d806d00a230da094c16902c6046c04780f9126a088c52e816504361eec32b8abb0caa4ba43ac830f0fb623c429d81288247058c08d808f01f20c3c4cb815902ca048c2dd85bf0a26146428f851d159a2b1450b8ab30df229cc07b88412741048e0b1811b011e03e44cb816502460b0416782c7152a285c54386fb01ee04fc3ac92e90e9a1f6c47888e725ae17142cd8acd0e022f2c9d88a5c8b8b05a40b1811b011e03e449a8159114611bc3b58a5d0dbe2f2a09fc5e306f617743f586c927221d8a091c11b011e0c3c4cb815906d609749a4408f82360e040b4816302b205941b98167154626b44aa81230b8a22c450b87830a3e1fbc2fd938d278203dc1a185a3027e2f240478bc30cea19b45a793970be20854038869f0f422aa4415874f0406061c159408f82b2046c0b18aa302d225540b389ad1162285c3c1851f0b8a048c0b287ef0bf64e349e080f7068604fc5e485a3011e118c0398bbd04362cdc32a87590af237025dec7a110a21f1409280928fdf059c4d688b1142e147c3c185c5024605a44aa81631546046c0ac87ef1792088c237813f027604dc28447ef82c62a8c08d81650fde0d0c19f80f70ce62d3a5bcc60915ff1a8495e47ef9162285c3c185c5011e048c0b4895502b2059457f88410fde23cc59b804f194a01b432993af0eb12bfe0b389ad1162285c28f8783011e048c0b4895502c62a8c08d815902ca086c10a8b37169e4f7432b86730eb22f0407b85790eba11a42d1931091631714047812302d225540b3811b0bc60e040ac93b9116230fc39c861b25222f24452863b006e31ca458c11b27721714047812302d225540b389ad02c62a8c0ac81650bf64e349e080f70efe22c45e48223027e21042df851911e62f143ae86c7179922c62fd938d1a691716047812302d225540b389ad02c62a8c08d815902ca0d9c16082cf058e1d3c50b8b790df603dc2d185c50d921b3c3ac8bc50af214643ae831511e2013c02888a3166e208c2378657179117160b389ad059e285c160874f0bc62fc2047c167135a178c357808f05820b3c3a78bf1142d023e0b48955011e2cdc10d812302ce26b408d8159116217142df851f0e4e285c29d93b906d522c60b48955011e2cdc027821b02ce26b445885c1107922c60b4895502ce26b40478b37009e048c4b5408f8d5e048c0b4895502ce26b40b18aa30236178c1c093dd0eb21e042bc87ef06ca087c1118aff1792229432b8a171782147c2348051011e22c43f681390fae039a3f7d3dd0eb215e40b48955177a2f2432b8bc108d20144189816912aa4f743ac8bbd1792195c5e081230fde04a25dec5790f02048c0b4895502ce26b40b18aa30236178c1c0815902ca4ef42378a170e724ee430d8961117a22fc5fb87ab108234c41608aff0e9e21b437d8bbd01ee14742d1889aa7bb048c0b489550caa197c5e48bc100a215dc9ee87ef011d4f760b4895508de0c4e438840c8247046c1af8361062e048c189831b166e2de45e68655179205a44aa846f02ce26b42f18097107a1eac28c851f117a2f1450b868b0c364e7a9edc75d08d24c42948c22308de4a429ecc16502d2248c514811b0436088c504865514b94f062ea837317121dea9d6c46900a221be426886f08192a2608d93d7271a1abc0b1816502ce2a2407b93ad02c605944ee83430b2e28bc2b593c10ea94f5e9c686af0236058c0b280fd02062a2407b859506722b544f783110eae4f0697788e695ab059c0b293ac94bb058c0b28a5d01f22b5269acb89179534c61658097024621025e5c5e307021cdc0b481670c7a18ec01b8c7a97131a6494f4a898baa0dcc3bd86f7272d285e08d8a1717951d6608d816302ca1d6252fc3390ed5285e0b1816514bd1d3e08d816302ca2e2454480fb142d046e0b1816502361d3c64293c91a4934b626780b09983137c5bd474f82c6059408d8d25080234b40b1816502364f049c68d3107020dec1c28373080a105c68e800719820e6c42c92570e9e1a9c3508d2b1a6a100c24584df27ab111c690474f8e9e1d443098b498cb22d22981c6170be134b69ea816302ca046c9e0938d1a624c0c69693d7273634729ebc00719821004202839b10ae486c201842f088e1c7c6905303a7aa058c0b2811b27363474003930299830e041bd838506e612842558cc11a554c0e0b1816502364f049cd8d1d0be64e3420084050d1e100c3038d130bc60e041c28373089e32e4107867f04021db439a86430c82066c1df930303154f4e2f993d2a7ab058c0b2811b1a494f4e34792c927a21cec3304bb38c0e2eca9e8c68f0c0e19fa9e7c60f272d4f3635184f7093d4f2e2278402918b088c3444619844611bc46242a7849e17c424f82a70c314f2620f840091d71a7c47553c7880a10023c6c78d012d4f160df8180a78717d439486408ba7137c2e953c182c6059408d8d38a5cb4b9442753bf82ca058c0b389770a26147c4f386f913d921de3ee93488f37168c43b413f827e11bc111885106d604943d5825d0f3604d4073413f844604fa9dec2230a3e0b3c18d93bd027f))))) (q (q (q (ReplayFast.packedGroup 6 0x48c234846f08c62a6c5528a9d0cae194c33a87bb145e29f418b875b068248ca091c11b005e058c0b280f70b2a27742b6808f12fe147c3c185e30baa0e040ac837b0bba0dcc0b388a311e21f6c517876327221d4435486a7032602e415a8503036903e623692e481c700bc0b1816513ba15b4047811b12fe0b3c28f878301c6056456b92e481c7058c08d802f12fe023c2de8593153a19c4552816302d224ac167851f118a21dc45f408f805e046c2f1838102d2058c0ac816502ce023c07d856d01fa24ac4c68aa701c6048c4368739114a2a6430d80f9154a14743c28961117a4edc45182c10b2a4ecc3a74123805e046c04780fb02c603f4553856d02ca1abc2fd938d27822b5407b8a2f0b2a0c6c3ae88e725ae048c1ae876882471abc047811b005e03f407d8163154e2b54517831b0ada1d744778bf711ce4b5c0b285fb271a4f0407b859501c605a449585e30702048c1ad876b0dbe1cdc30d863d01f21a2c55241238d5e023c08d802f01fa03ec0b18aa715aa28bc18d856d0eba23c407185fb02c6059c4c685e307024edc54c863f0245038e017811b011e03ec0b180fd154e059c4c68169125615b41c0815902ca0dcc53782cb043e04f435785fb271a4f0456a80f7145e1dfc18d875d18f623b447987d7258a2104074833d153e1d3c3678a8504c2038c11a80b900220ac209ec11b005e023c07e816702c603ec55385e307021cd439c8609257a1bd437986a1036a037c68740f988de11b4552863b1531023e017811b0bc60e040b48165027a2a2439c808f01f225fc48d8191027e11bc2368a2b0c76288a09fc16902ca246c4f9821f027e02520c8c16902ca246c4f982cb02c627741c085e30e72186c09a868f1456258445e825d01c504fe0b48165123627cc10f82cb0702178c39c861b0f861eac3eb88bd0d1628ac31d93b5144503e61c085e3005e2a2439c861b01f21b7c08d816302ca040c09f89d703221a3c4f54243a5ce02520c8c16302ce059408d802f020625dc0b4891512c222cc45e92d703224efc52f80f6832309741659348811f046c017813d0702178c54487390c36023c436819102d2058c0ac816512fe246c4ee8a2b144604042cb8785044611bc4b0851d117a1eac42288a3012e0f4c2b48567000e49a20c8c3810bc600bc54487390c36046c0b4816302b205940b38105020624544bb89eb13be1e14111846f12c2147445e8bf70f56211404b83d3000e000c42e813f113615a466e413f805e046c0b181650b2a164407b86f913cd04f60b18165274e040c4f640f9805e178c1c08a890e69023e01785e3070205940478a2d15122292047c02f0236178c1c0816302ca040c4f693d7114900be08d85e3070205a40b2808f1452248c017821b043e088c50489fd14ba194407c8a17114a18f4091cb890e6d03e6047802f0236059451481691246088c52e93d90eb2086c5048657148215d42348651043e27f410a8a1106ca0da40b189e902ce261c1c0815906e6147c07c80e7017202ec05e8139143a29544518191113223c415c8335142a090c38385f081f3023c01793d90eb205940b489230436282408d8a290446297432b8a410aea0d8450287d481cb04d409e80e4805f058c0b2808f13d2059c4c38169124628a408d802f01f204d403880731422291c33d812306be0c2c50a813f142e147c0738165011e03e40b189e902d2248c0388a1100e6291c33d8a29023603dc09e833725de1f4a091c16302ca046c047802f01f227a40b4892300e228440398a470cf603dc3bf813d026a28a419b8167130e178c1c08159054e285c091884712a24b5c3eb876b01ce1b7c28c87350d8e293a153c51f059e212a07cc02f01f205940478a2902c627a419b81691246178c1c08159012a1eac16382a7142e1cd409187eb271a2854620830b06d50a9e0b28169011e248c07c80950f5600bc514816313d20cdc0b389870bc617541c0815906e61e0c167850906d602e405d80bd061a0c2c50e8a551412285415a82b90a06196c12182a6858f05940b4808f124603e404a87bf25ae1eac514816313d20cdc0b3898702361b7c1638a170a1202ec05e8139143a29543b5870501ed0b1e0178165011e28a40b189e9066e056409182c706d60c341858a09142a196c09f86f102510b1e0b2808f1452046c0b187850efe310452e80f70e761934094c6f70be1048e0b38165011e261c16082c7143a285437d813e805f03e40b2808f1452046c0b189e9066e05a449181230b7204a407b830f012a1efc28992d7005d144e0b2808f14521d64188878102c627a419b8167130e178c1c081590f821eac2e4836b0eae0b3c3578735142d0c3e047816502c627a40b4892300e6291c0388a11023604a407b80f9145219d43cd861f14b904a60b28163011e27a40b48923061e291c09480710cf62842094c08f02ca1d6409181630b7228a4188878101f227a419b8167130e05a4491815902510c3e0b2808f0eb2048c0b185b914520c443c080f913d20cdc0b3898702d2248c0ac807302532aa450e86fb142e0b3c3d087c50129048e3ac8165011e28a4188878101f2058c4f4833702ce261c08d85e3070205643ad88e711e223cc96b884105820b3c1638a1d142e285437d80f70b461dac45186df0a324eac39a40f982ca023c514816313d20cdc0b3898702d2) (q (ReplayFast.packedGroup 6 0x1f023ecc5f3259a4f247d5842f0a6a0f149bf47d59f3e3efc7d984ab04ae4f2429a855d0dba0bbc7c547c98f9212ac80447c9883e10041ff8535085e123443e85f324360ebc3e1c3c520091efe20283868f4310741c5474f8ac600ba392c97d0d791b1e27086548ce719cc363874f0bda1e8412592f1053a0a943e187bf05e61b9466c87248f87128446e47bf860a107c3e447a18bda092c9788281054a1efc00487c315961b943d08f948fa7010c7ca47c38f8610043e483050ab23ffa3e4c379063e0c8405147c3801210141c3885710ba485c00187c183be063a051c40107fe028c03647bf9f521eee3728fb08f434e6442e83990be60f147fc475da5524aac3acc527077919ce339874f8bda092c978829d054a1d3c3abc68b1fd91d3e2f5876d05e61d3c223937d0d0a08a4107474f999a1c9618481f10d264bd2339c11b0e0200242f6824b050219cc25084ab1f06138405980b501c204ac5b380431f3119ce38080090caa13843398acb0be64b347b88f81085e1c6e0218707878a492a380cf731f5a1bee27084ab091621f490d83b30df310bc96646f59f4a004c70c46c78d8e1bce7dd8fc30dcb155c9e446c78d8e3f0a364c535278d1b1e7df84ab1f3e002408d8f7515963e2c33d86b39f6e1a2e22392cc8cf713849cc8d6c8ceb10141df8c3c8ce73e1c7d8900909c2002432dc4ab0cab122c43e887b243648941cd8a630765194e0b093ac827b146409e461982c21862328c0430fbd13c630a84f08c3f056c440409d802202722e3d377194117163018d92857b0c2c15e45c187aa36522decadb07fd0c5618d8314871f057c1c742618c0e09822dcc69d1889165e00293a48b2b0b4c9584593882e351a0a3c781028d023e28f808e8a2711bc462437f8c124f0a0e5c6010d6507260e5837f039114261f39382896b17e46c144698bf2361a1e9c6a1252d0dae3508c1886cb184c6b243618d564ad2079c16701e503962ff80e486bf14ac9cf435d8bfe4b6a0aac35702a90d6e297886c86830b8c5ef43398a4a2faa19bc5fd17290cd6355824e862f18141d1430f8d560932186c6e50c550b1e25582a79a2a137c5b642618d1e190a0c9c3c50d1906462b7840c8247139c1d8411b8d4a0aac12540fd8d3e1b6207dc57f0ec503de112820e81cb07dc0c040a388ee028c050806b00261ff2071c5eb081e0e8c23983fe811f0b3c392402f82c6059408d802f01c603f408180fb01ee03942dc85bd0b26278c04789ef06221d6c4778bf702ca05a40b189150ce223144f5408f82c6059408d80fb01ee00bc071810301fa03942c989e30cee16f42dc808f02ce25dc1678169122a1e0c0ac81230e762d242f889e10cb61eec029840d10ea0bb40c8412386f617743b185fb2781039608d80e305da058c0b2811b011e00bc07180fd02ce040c4bb851f02d224543c18123117e064c3dd830d043603942e0856b0ad227bc4f086530d1227aa0dac61507dd0396479816302b205942e5875b01ca27ba0c9c16502d2058c48a81590326172c234846f13c2195c4f5419382c605940c94123811e046c01780e301fa058c0b38165020625dc1678169122a1e0c0ac81910f76048c0c9c56b0ad227bc32f89e08247046c0b28163005e038c0818159011e1e0c07e8169122a059c4bb82cf03221eec28f812313de195430c89ea83230c3410d88408247023c08d802f01c603f40b1816702ca040c4bb82cf0a3e05a448a878302b20c443ad884111e2088c10d88a313d61eec234865713c103ee047811b005e038c07e816302ce05940818977059e147c0b489150f0605642ca833901f627bc2b583110eb623c447988a3108211a4237821b13c227ac32b87ba81f7038c19c802f0b2a023c08d80fd02c6059c0b2810312ee0b3c0b489150f06056407d856913c2194c32f89eb0f76088c1868d0c81f7046c01780e301fa040c07283390b2a023c0b1816702ca25dc28f878302b22baa072c16502d2058c48a846908de278432989ea81c700bc0b181650236038c2fd938d01ca03ec9e080f70b2a05a4495856d011e25fc28f878302b24eb4017811b01ca03ec0b1816501c617ec9c693c101ee16540b4892b0ada023c4bf82cf0a3e1e0c54d812302c605a44958159154a11bc972413da69212d497087d481cb058c0b2811b01c617ec9c693c101ee00bc4ee859702d2246c357808f12fe0b3c28f878302b206440c98a2b01ca0d8410d8a030cae195451293db145d03960b2815912fe05a448d816313ba165c0c98a2b068604f40724193844611bc07241918236038c9c6802f0a6e192c6f2413f87364e6442e40e3823600bc07180fb02ca05a448d813f145611bc111808f12fe0b3c28f8191026a039c3ec8bf70d1106460b48165123611bc111871a827f00bc08d80e301f6165c047897f0a3e1e0c0ac813f0322172c3ee897f059e147c9a44191805e046c07180fb02ca05a448d808f12fe0b3c3c1816308d2118c5128a270cae280c338821b01ee0d0c09e413f82ca15ac2b48a2f0ca62892072c0e50b961f2404a413d82d2059448d81590b8211a451286570ca6282c517884111e61d6a091c6570f760c5c027896a81c7058c0b4892b0236059407193a9043608543dd8a7d0cae2a6c23486730245038e017816302ca27742b681691256023c08d897f059e1e0c0ac80e301ee) (ReplayFast.packedGroup 6 0x3ee2161c5f304a24f2429a82c30e3e3eec7fc87d51fc91c7e00482510d8e3edc7f381a112e605d2363c6c713d60f147c0800f1c4d0b0e9e485351f523e94161871e825b0aac99840d3a49e122a067c0d3019e007c09645e9825e01aa096c5f3264612842f688dd016a02cc097812d068217a44d6849b093a169400d85270aca0e2c50e8506935b1f042f4c5f3094202cc05a88dd0bda4b349e4801b085e14d44d6849b0a4e25842f449ad931a1f0c004871b0956261e6a68f828e373e5438d8ff890c3218411e47c39fd212ac7f247a1868a0c22209c4130f41033e069801f019d12f63a083230ec5033e4d680d30036033c25e8a251f4e282c2f6849b0972127c09589870a9e1f0c1b7837702ae350a512c4bd0bda033c24d84b904960a647d387c314173f8c00485f314163e4a3e1c12b0022298225ec5ed019e126c25c849f13da12f42a5896107151bce966842f0be61f0c45240cf8de6124406793c90be63e9c0048f931fc6282e7f883c514151bce2f989ed097a12142f680b3093a149c2d2838b12c23e9c00486f31fc5288e177810a943b17b42f586910eda0d9433f870b040a3672067c12b023a04640578349019d285e201938f183d28563b68748942317b42f5867d0c9a1d22505d39910ba0e62504ccef047928162f985ed0bd6173c3bb87131b4a1c22501c35302ad12f625e812f016927b60b38165015d17860ba85e11005278e0fc81f1061126b6069801f01a626b44f18fef1fca00242f992cd1ff210bc45849e381a626b44f68fe313da212e42589e313fb006c7be484b8c36212a4f6c9ed13e7004471049ed8036002436385f327923e0429a83c513d7355c1cc49e38012484c4f18ff093d321ec311d239244a227c0ba83990c461af24f1c3c524bd277e3b6870a93bb17b42f5870f0e16149c2d78500935b3e9c4d681871a0126b67d48fa500361c024cbc2a9049526367d684ab1f51261e2ad849e92ff003c70c48758af6160c200486d834219523e0cff309563fba069c0d30f821f247f1484b8be63fc2359c01d1ef9195614a818d0347347c4ba40d38f8219540d1868b01a50f7e2f583de81a712842f68fe909563f9424d80b3093a149c069854b0a0d068e4b087c1034619542f686b309a221b43458ccd1096127c43a849a90973f94271884b1ef525f624689558a6a4f224a8c2571a9d212e0078e208c6b074c0c543df87be18d41c585a90cf91ace359884b0d1621de66688231fd921d629f854b10ed13be27784b9093521b63458fea9097212c4368fe500263892436c86d10ea003c00e8e2090eb1a2c7bd486d8012122c43e8885242e000c0ef8bf490973fac7fe844708060ffc29a840510ea12223e0c1a30caa212c43689510f8212841d485ed1fde126c24e85a512aa02cc0758e2292d70384059495592d6141a423c0d301651f064a884a1075217b442387c11ff631e42f685f3200206841e2849505020a3c1258fce9167155c24e47c18752254442384a10bda1f0426884e7093625523e0c4a10f8225841d48951108e17b42f992cd279210bc22583b310be22744598ff90a7e126c1c5896b8a4e02ca4b0c43d08260ffa4aac8811efd211e25085ed108e3ff24a8c4ab200e3fcc26f92cd279210bc49ac53524e924ae41389239106246e1d988c5885e2ee4201486d89420ea42f68fbf09563eec423c8470935212e004884b10da23142f986e4918b17cc20f92cd085e22941e28ff917aa4012436c5f3001221b47fa8ff1078a0e641e78d14916706841e28d6290db17cc20f92cd10da10bc26f900311630f14452d299073122667c1800f1c5122060078e2490ef12e41c5487590f648941c3486d88020ffc29a842f26f5212e00485ed1f823efc2f98fbd078a1c5c1cc885710b223344538b7d04ae386c7d9824b05021bb42738689801e3dd20d1c6551f5a068c7d2868b1f4d068e2f683a9034612842558fa91bce02cc24e85270b4a141c0758e1883473ebc2f98fab0e2e3e7c0d18fa6858f0f1416341a38be63eac1e2871f10be489444e889f072618ac31286b90346119c344857525161032423c0b3093a149c2d280d30a0d208e2ab8bd5189a100a32ac65510463e9a420c37d03a605ca411c5f310463ee2415c71506d5208e7f885178342002441181d303be145a411c1a106fa2044404879f247207640b947ef82ea1fae91c882d246d1f7e952818a8fb74a9424547c98026388a3c4c7cb018d1d5e12b87888de73fc47f783c5093602d4268812b07623e4c9cc88688dcb3fc40d083c50dca074c22a46e580120f141be867394ce0e6232ac6550ce61d5c372868b1fc919ce32a86730de61f2437293c91ff63ea47e5855d00123e543ecc04305de33bc91b47c9a01217b47d892cd279210f42258fd304ae1f6425087c11ffe14fc3e447d98be640143eac1a1078a234238fc5f3259a3eac217871e8f930e2c276849a8f83059c0b280b68deb1cb432446558ce619543e493c90a6a157437a87c109561a2c7f447c18f82123443d8885244a20dc1c3840507fe111c7f48f9105de48da3e4c6550ead1f060048fcf1f8e111c1ff8403080a14d41c393590f21195633987c90faa4f2429a855d0caa12ac7e78fad1f32002402182ef0f3e4cb441a84d1047e0a041e94655a79214d43ec80090caa1234268887d110a0f4c90b80030502))) (q (ReplayFast.packedGroup 6 0x4dfc8a553038d324c0a9b0c29126c14e963af8660a743138c32a4ce399c61e7a937d26f09154e7e3478644a5df07840ef927883771b540dd92eea47f066c91f539186ba0394921c2510336490a671c4e319c54e0e004937e99c71f3c4418ce2a6ff010c9bdc2ef20a54dde1778cf8a647138c1489367265a1f3491880c9020635f2990c29109c64daa97ac2ef25e94bde3af86daa5eb0a3c67c47dd807a3b6a167c2cf0fb94bbe2958736a543138c245828d25414ba62b0802ea5cf00f476852e5807e3fba970c57f0cc14b6e09a810ca58b00fc82952b58a3e0e3a958c19b01c91d3e128835c86070dcc2ee837b06061d3a84ec29121394a8e146829122bd338e6718c16a52f00fc09a929726cd34d601f81351a6a4d9a3edcbf509c61f6a3eed3490fba2402950c87d110a485c41b818d0ece353a553c007154d4a6660b8bf500ee000a94bc7cd01914a462558aaaa517138c0698d7ca4e31a6492f42398ed6052411c8900a4bf1ca436c525d8e521c2245cc8b90319494616e8be6a13b405c146909ca47748ec36c40cd877e0332927c28d13a549262f991d099bb337430185f923c149160908106a453001c78651c583f21c3a829c28d265d3ece1008828885710942154f8380121f627bac5f31e9537062fd85f320011a36202868c88a717ec8a5444388a6110c1c54db38aba4f226cec4ab0012095c6b64aa3954608fa6cac20106f9364e2ae84009b0f17ec8aa4d8384a2048424380b701c203126bac64f0d01194e2bb86529adb188c3c74d658bf642f26abc8110319026604c80669a8f033c2a885450d8d34d63f1810c9557138c1488aab12e934c644188d2819f100c06784009a3f0d3410748cf919e1232687c6c9073534061c386c98d92123254ac2ef152933e6100927899c704042474cdda21217d48854c7985ae1ce2622c1a119c531062fe90fa8d8b1b1438f4c3f8bfa17fc87c489b8f4e48a421b487190e2226a60fc5fb20a529862fe8a60983349245164bf194ba08fa5f7c0c9020608fa40bc5ff0bf617cc8904203902e080a5f5c5f921852f7e2fd85f320e52f36311882c979717ec2f991629793075c11e41d583aa08f25e2c3c510ed2f0e2ff8bc29113222443b4bc38be6444a5e0c5f321852ef62f985fb23e92ee600480071e152e5686285f521852db601e80431de92d9e2ff85fd1e0d2a1e09a8a8696af1c5c273880b9016048a5a7c5fb0be6466a5a4c005007a07a490e4b378bf617cc7b24afd885e33e2575c5f30bf6433a56dc76d0ea12b660d085968fff06843ff837c95af12ac9094ad58076000a566c87724e2484a562c13501912aee27084ab16da21da4f5c5ff13d52ace2fe8ee091e7095c17781e915f922fe3ee88f2834f069c40e88be955312ac6d94aa780761e7a552c757248a28b2551c10d0fca20d254fc71709ce0a4445a4a9da5460eba54dc3c5075e298c6ea4a99851a2f3a54ac20126412a260bb81d7246d2a1e27380c8950b15742014a7d976205d2539c4e714f529be1e2886910ba0ebc5318192948f00fc4c38135148d299e26f828f12560632530c5fb0be64712495c92b1021297e2178934945b0684516484b905e212c41a4a55851a295252ecbef105d295606487cd0f96219443e891a949f10041e280cc811b02340414a47a5420202520c76d0cfd28be0cd922c945b0a340c64a2981c2031a2e5c5cb018a03243ee8a28945703140648a2985824d22513c003144b21a4442891a943b1384939887694170f1473149eb8bfa17cc87e49e98bfa396a4efc87d24a21f2c07f80c8935b0f1494c8192931b0684738498789c20eca49ac4e1126925ce270925d2425248e20183ff0a6a10146ba48f5a656484a458c399079e21de27083b09097486c49147c98d8a1d2a3dec30925ee178c280442b88560e2a345c5a724d9028e051868b0f911b1e209838b08760ffa333c4cf1a79120e24186488587100c1ff85a50afa158a067c445082501ae0328b5700d5028e06780a305850c9e13f83270161028e05187bc83f30b7439c40a38d8e17b40fc84a1093612742688251083e4b340518557085e03ec008866703ca212c1d98fec9097217c91c92671f61199e333823300d11f0616d8527255107e60fc87bd8022388a0fcc6c7083e2f540fc8fec8f77048408541f98d8e107c966842f17aa17cc7d88009002222941e28e268147107c1bc832703f2028a38dc31d06691b1e363898d0f8600243dd8fef0be64b349e4842f0e3615747ff47bb89563fcc96693c9003610bc29a89868d8f1b1c3dd8fe28c47002431147bb8d8e3e9c4258fee8e030aa40cc46f3833605d2363c2510be64f2429a86c71f4a3fa47f28fe7001227a424646c780364f2429a92cd085e17cc36387011f511b1e00486c711623fe2372d21305de23d2161c0cf05861b943798fe30f761bcc2f684a1093613441288fa70be63fc400481a1078a05d43de83b08f773ee4379c5ed094212742ab8fed0bda128424d84d1093a155c7d8800904a217cc966842f1f860ecc42f923902ea068480246e585861b9443b8fe28dcb1b9416187bb0012107c5ea86f28587033c12882c3131a1f0c2f98973085e4b343e04973801226b42558fbb12e63fe24d6c0091f7e40044b9c1a1078a05d43de83ae8e3f17b42f589de8587033c1618fe305861b967d385f30dca) (q (ReplayFast.packedGroup 6 0x4fc9bf82c300864c8c00c8fc1273a0bbc44286e5281d0b0e9bf93dd027f040c161813f26fe0b1427885ff21c90b3e2fd90e0858b4dfc09f8615258600647e1939d110a2e24162940e827f0b0c173937f21b2180c8a584ab05de04fc2028e6d001a0b3c20042e797464f6a161c10305860b9c22984f18bd600642f684f08dcb00fc9b392310f9a128409a8d8289e3111c3b6937d0d0a08a4107836f069a0d1c27887c90e3d114e161810326fe45240218d9d08a51b163b6803f26ce48c42f68d35047e14d414086c50e910b9e161816b2706006417787d90bf64b12161c60f25860b0a167cfb70a6a34d2161cb890fb25072131c28d2721040e37282e70012040c1618011059e17e40d88262859f0b3c73346e5820600443068aff05ce002400381031c2639a426dc1b101c90b9e26d82c302061b9495b82e70ed23b02372c4db05860b9c021876911ea12ac75e44db8be6040c30682c325860b9c3588af51d7d0b9e00881038c360b0c082810305ce136c2fc861b020a098c0df82cf1ced136e00490e3059f297416783c315990b9e081861b058604143b480430cf60bbc3cf84a1095620d48b4823d22da17d4128869b25ed0416082810084c7060c12882ef04c5040e358810284c708f49d488348207186c1618103020a002430482631cae17e49618e7884c7186c1618103020a182413185f9037e4b0c0c182510dca0b16255916a84c7002427090e115ae0bbc43e887f110a1f2c3f08837047e08f40d48135001a3e7a0d4c0c501c200041288237248a02ba082c00909c20a349d48811106a063c0c6823f0476084c17382c50352206c40a825d25b2098c56b8abb10fa0f0c3c4410385861c0c2fa8699008619ec177879f094220d45a0925e82031384146810309b604140808bf082070a342709367265a040c829470385861c0c57a937f1ce9338e08281010fa220dc11e80c512d709444b5470385861c0c57ac4ab0cf51c0e02184e111ea12849b387cd001a4dfc7df82ef026a1c0c062812101c202c2161c2c3003e2bd400482c32806338c69185f500224eb472e4d238022348a57ac2c3003e2bd26c1cd350e06360c11e52b78c1a30a257ad3e315e9348e74f84ab27bd338e0088ea095eb2bd4a0182c30c1a30a48f54af5a8060b0c8f382ef00861e7c3ec8835221a08f40d894048587500c9d385f519c6002495b860b05862bd497f80131cf12bd63058c2905de006414892790402004c71642c3801217d430d82c31a4609f487142c385862f8c8ff42c38c1600242fa80f501721214a0f941b0942004c13e844715ea02cc0c182c3077a0b7c95552b797c64eaa671d3a7280650949f1942a81ff138c6719323106a35f407f8105256d50ae9bf860b185245b2a12d4032849509e9bf9144a84b4dfc9ee53dba6fe453a9d3d403274e12ac9ed93df095650940098eaaa84b509ca0fc28d05de08fc41a8883281d506e0098e668d9349a444286c8a7b74e9c25594032836001c00493df221a3a840df93daa8374e9c255940327be4dfc8a640ff982e03fc99153a7a8064e9ca15941f284a50b4a0d8291000e004c9c88e0ea85b004c732542b8012507e9f1941ea74f500c8f3914b052250ac88593a7000e4e447a6542b8522138c00492971fd250a60068e9ea84f004c73b542580263af2a11c5f90be150869bf9158a83f4dfc8b4541da6fe45aaa0dc0131ce94eae2fa93ab221d50660098e6ea6f7010c9bd9154a8072de4a014d0f910a2174687541785620b4c324541580223972680c88510ba3402a01c5f32806502c8eb5413837e4c12a08c01f22b1502e0098eaca8071ac4a015383a706453aa01d4030026007ca0584ab1d7d502ea07888505de502aa07c447091a503629a8402a81720dc11f828d1cf14b168b59129201200249625403a3d212aca019401229d500e177828d1b761824a01823f1ea220d44b088551106123429a84010806101420e844b07260e1c1c583bf221e1cb432381bf1d45502600b8fe2a80f00647dc540584a24c12a01c0070076414aa00c0111d454d0634c9340a7ff1d7c33453fd851e2f3a9fdc68f0c814fe61e282a6a7ef0f145b853f5885e2efa9f9c3c51a2a4fc64328869246234be9438d2e9173137c45c523fa436485c1d7923f03154fbe20187430cf94fb62558b70a527002494953eb865610029f4c28d031e4d260ee823e8f134d243c453e7878a2f1450e885f0a6a489452753e5a6fe454a52ec4e105221da41c893a9143a21dc41a88651afa040e3e681030191277e1e2804311111da627082912646136c08281010ddf29746be44db89c2277c24742eb878a136c5e242cf92e6484c43e88cd0f961384945829105d61bbc37680c70b3e0b3c3b453e18ebe4f829f1c04326454f8636d86d304a21c5411d936fa6de1bb29efc2ef25154f768a682ef09c60a449b092970a6a3edc9e59144a7b73d3c072910c9173034c245887d110a485c41b88b91a9d4f661e281a1092930ee1468c3aa7af1b0433148b984a208dc45c40d389be034c91e53c38a421c3a9e0c183030a06b40f953bf9e0a4b3487553bda59a3c829dccf2306ba4382691d0e31cee348c8b252998fa24a1c94c53b7833619129dac4df09154ece2278b50a7631c5438553ad84fa06c40c153ab84fa348c75153a9904e220c43b839124252b560038ad4a74f) (ReplayFast.packedGroup 6 0x171634f8271049617141264a7b8d3a126c300878694bb08ec417921b0245293e0d89304948f1a6c36d86d30a5e0b7439b408780ce11dc0438b1093bf17cc9fd496b8be61a3c3b1c6650cc20cb42c2876291af0dac5d183d305ae17dc39c48cf8bde100424e849f0b06213e2908a16903715ec29085a507151e1e3c383a4902b2d2c36c47d788fe19823e4d38f263a100a3e1cda9082a1eb42014787874e36a424e46e58bea1e1a0a8c1bf25a9033e06782630f86041400381510f92381a0a8c7c3020a001c000828d02a21f2477c800d0dc91f269d48811106a4fa2372cecf04022f3c93c881105ca08747a8855d0dca2a123e1c0cf04c60414223800702a2004c6fe8a851c251b9608f842f02660212067c0cf09c22894943883727d1033e0828009000e05440678f09210636cc88740cf8c22111c0098dff1c82314409586e5019d1e262558d0e8eb309f49af47238112047a082c28d25de0412051c045014518663c286188c3f1dfc30f43158f020c52381c5f526811bce351899684c317cc13046ef8de6191a372d25b0d8e02c2145c2e5023d033e1458553019d1b1e29887588a8f4cb461e851189a20efc1de44358f26485c5e7438f84020104927428b819e151c3634283818e25ac11d413f8aba237a082d05303ba493a081c13f09c205440828103078a2f145668abb143a217c431886510d2129c2518a5d0a72227494d87cd24622b549cc8bef00020a0c1c78011002e388a081c10502a2040c0088ea6820b06a40a8813f09c20a2c0038105078a2f1455d8a1d2752219441a87cd17de0a3478e9155058709f41ae428b82a204fc081810113be454a0d4c151027e13840d483c5178a2b3455d8a1d10be218c4328869094e128c52e8539113a4a6c3e6923115aa2fbc141828b27320004004838f002e3e9a145c13f09c206a41e28a1d178a21943e6923117de0a344348acd0942054486d800919c622220d4c103020a10d40828151027e040c00b8ff1007e1c0c47a4105827e04140a8810322a5054609f84e102a206a41e28bc5159a2aec50e885f10c6219443484a70946297429a8539244a227494d87cd24622b545278bef00020a0c00b828b071e4f24161438fa746138409a86e5018a28ac218838f0fae18943c2884e858737e45c08ed68517054409f81a9178a21a427083c5143a14d442f9225149e005c43287cd24622fbc141800900022b54431929b113a2b3452e84a31576100c21780110dca38620d4c1510022054414580170a2204fc27081031c4e04d417781a924262b5c52e8eb705863ae2288c15102060a2c21ac0090022398a145c13f042f4e64101c4e11449054609f84e102a205ac28883c5178a2b3450e8abb10be218c4328869094e128c52e8535244a22743f088210f9a48c456a8bef05060a341458a4f00020bbc11e8251086a4ee49af81070c06066c09a81850c5218ac0f2872303c6235c10b82028dcb138409a8a47010a031410a838f107a11bc312451182a204fc270810301ea041417785111ce600347de813503522b5c24791630a6a2fec9f59354835321f443f88850f961f8441b80c9035208f2288c103027e0414021815109c203d433d932d094212ac29a916308022fec13e832b0169054609f804302a20f145e28a1d111221944348535000e0024918928727d24f247814151808604fc2708103020a437c0048a26827f054400f8151027e1f0c3c486110dde1b941ae931504fa455494891590d42455a09fc2ef0f861b940a8813f0002004c00c8e1b026a184422384030a6a4d844678e770956144473a47c38dde098c372478982a2040c3c480131ce51e260a88103051a004c00c93771c4d1bbe0a8813f000e004c00c8e01152a37e2372c151027e00243728e57152a006470c46e580260542162c185248606020a8c151058a1a360088e98858b0544162914482a304fc003800902a2505400b800100223884703813505de3a8c3468ea109c60a44377468d8c2e28c43728e9e82a304fc0048007000203d405c8235090a1a341628f1b21b239b4177800d1f6e04d43c48505056e4534271829114f605445c3478985de183c518914b0dcb12ac4aa88ce858b04fc00380090dca2a5416246e58d8a00341318e068d8b003472e468d8d1a453c54a8fec8d1b003475142c59d9e3e941318fb6827f04fc162801f02061a349f2937f22ae138c148929105de4dec94591590d3612846c393e08d1b1a34a10937f05de2e8c01f9367246208fc1408d350a6a4564350939d11921db4362871f0e92455438a875309561ae2346d37f280d0c7e18f82fe858b0b1409f810323a2475c8ea84e305224a448e9869b05de4a2c25085fb27c10b1616286170d1a00fc9b39231027e03d405c8235090a475c35082ef1a6a08fc29a82810eda1d443a487130e160c8c29282ff0a0208242d686848d931d7c3a4468d858a04fca0442c5a84e04fe09f801f05890b9e1df868c858b0b1401f82ef0dca1b22162c13f0c260b9c162813f0206005c7f58fe725223fa2173c2e708a71a6c2ed42e780860b1499191ea858b04fc00f8043027e114c173848505de1b2437282c51f491b2600186c888a7010c081813f05ce114c6ce86170ed20bbc37293971fd11da60018d008e070bbc37244538c2e1f649cb91e085cf005c09f42c58f860b0e3019302827f)))) (q (q (ReplayFast.packedGroup 6 0x494c6ba83fe8ccf1a942f185e70cce0fc43f483f68ccf0e141b9820f1296199c2fe8a818c1e494a4b2c6092579199e3338ca4929705a40b1894b168a01c454546678bc61774358866681bb337c0b4816501ba146c007863918b503761c2817b06f603746bc81fa929314d499640dd81ba25224a2c921128a01644b249498036003c62940dd82ce178c2ea816326ba0e141b9801b041e007400780dd188e05a40b181650402283c5408949166601cc02788b71921337e0078c64967300240ba4a3382ca059c1ce80b092af15642ae8b908cbb4cac244417b82f6003c62b4639a69e4cec9a243038a360ace40f934e84e30dec1b98557005e350c17f417b801e319418193b902c605940b38cdf070a0dcc18180150036083c9dc93c50bce178c9d5801d07de155c65285590baa05a40b28ce50cba09c40338303046a0e0400d837305662ab49e2801d275632949dc85570bce178c1f7837b267e130c4f6827f02f632c40b481650c7228cc4ab804f16714f169dc830302c605940b38cdf00360c0c11a838106e60acc55686090d4608d41c0837b098627b4a11827e99bf337c06f53b9846a0dec1b9802f262e0bfa9d5ca15060527564ea882e942b05940b384c1016113fe20b87ae86070c0c0078c6a86074eac11a830307020dec4f68ca70c0a09fa181c4ff02c60594181811702320b9429a8a14860708d430783029bef37dc2464a159a7a128450a86dca75708d42f185d502c6059c9ed93c5046a2e4227fc23527560ea42f185d502c6059c27f93b901bd4f6e9dc935ca78b17ec5d14303a5860c0a9dcc38106e6006c15953ad8a6a04629d5c01d001e317a9abc3d925a5329e2f185dd0ccd2e469ab83038baa0c0a4a1cc7709f631aa48fc16902ca250c02c891e903f329c40f45658d424c5205dc16302ce02ec4d2898f018226ca05dc0bb172202f454540bb817e02ec558455f8baa058c0b285dd0aca157c08c53a789c2139c6ef53538c264c526aec1b10c1a0662653c01118c9329697d8c5a931702f4449481f903e0034632481f994a329c0f28373269a03dc6d38d5d19a608049a98d251316207c0f182ef1af235ca4c5c20113154d4e6698d5d04024d340f2816302ca4e9c9a981e2a74f334c6ae8201194a369c1b980f7103e262e90d9217179e062c0cd8c6502d2058c0b38037077e003c1d88cfb017e03044c5535586f60dcc9c1531782c6059408c52e98c224ab2652d31726aa159465286a70c224ba22b2c5d506f617741b98564a6ab329c6bc9354a723485c5fe53559a8618440b1816502321d1c9744ca58baa0dec2ee83731949350e0b1816506f60dcc3fb8d428acb0c142b2802ea62f35e465352e9a62a329a963c2010ffd329e653838506f64d140fd4cdf892202c2653c3fb06f60e140fd84291b15329617f92e8985b00240b48167187a1e3c1df9239194e00da50ac25113d921663508a149077314463789ad18bd09162f181650bba059c34f82450d564c5a2e3cc8b190232141778d3487f7101499d85dd0bce0e34216837b070a21640fd816302ca0dcc2e3883b07f600bc08c93829077100c22492c7188519760b481631075171e99d865d10b2101497d8019264a171c003877d82ca059c05884a124d1197699d838d06f60e1432e865710b21df40fd8ca50bc60e042f38cdf0c1618241f88c2c99bf178c1c093150c861cd4351937a8efb0e141bd81fb0efa32960bc89ec90b34cec2028858981708040c54859870a0dec0fd885911ef05949aa4859870a0dec0fd8d7910b205a40b2816713da02c447b84a1181600da42cc85d070a0dec0fd8d79071a178c0b481650bce059c4f680b104a223dc2508037001a004c1f7885919be4e44652485990b2229c9d1c6bd0e2a09829c8c0071abd4cee0fb933aa70735e417f43958f220e529bdc5e302ca17740b389ed016209f426752fba5f631ba41dca7f1076251c03e892c907705a40b1883aa677107c99d53778a6a0b9401747478baa058c0b285dd0ac2157c3a38116a6770e342ea85e706e631940088013001a4cec07b845916a14d8617f802ea6831314264838a81e303c405953238d4a092a97fc2e125b308ac0e6426586960c120d6c1ad04ca4b640c152db8bee191a66bc5f919ad03f6266860101f94b662f6824aa58b0f1438c452d8a5a037a66bccd726094a469838cd79b1e061238dc2a90e361bca380c52f19ad065630b870082fb06540be528b8a56126a92fc5850e914916293852d0935490e35292151696355e29281f8932f1a944cb4ce18bf24f12179c2f311c5225642688950a7910e61d5843895eb17ac33048738c0a06023f8c05f15e906de0db818088cf27246ab440d84822fc4056811c808f068400483c5135a33841d788a510d215bc943818b2496011c233840d10e622f43f845e9a69e0e2c20985e88f430b443d04d9d8d26339a6c1c75f271a1d2c2d4857b0ac12e4e46692172436137c1478b931a29348e662804319dd0a7614e82670495340605780b30b0e04c2102c57b0b520e2a0d9c20503660662671c03f25b52fc6355849c909f21d44274bef84de046a138c57d07f615920bfc2710c0605fa5c3c2ab0e252e0655684fb0556046c05580de96971a9415486170e250a6e14d8267048d2d0608b834f049d2406355824a8b1b163409847218e42240257ac58b0261) (q (ReplayFast.packedGroup 6 0xbbc6b784d51a790ba60b1816505d2045a09bc1370566323a174c2e5090a178c0b285dd02ce27b405882510942133c36e82731add04de64780c3883e01b60618a3f11ae04dc6c9806d06f60e141b9804505d214d4017938303f50ba60bf80c311ae04dc6c98d1d05d2332409a80dd0702058c1b984dd1ade171c62d80111aa60ac414688f71519171e06182e911ae04dc6c98d1d05de311a26ec0c305d2332446b81371b26347401f806d03ca258c62382e51af2238c6188d3e85d348d409b406d8186235c09b8d931a3a05fc0368135246a332202cc059120d09c60b4816502ce0f344bd8053120501b6061816902ca01b40ac8c8e834b05fc9b387e3034904de6c580c38186001c65280c3000e05a40b28c6111ae09c4061800700124d149bd8c86818705fc1bd8385026e030c02282e909ba04d40ac81fb26f6235c6bc827089bb235c09b8bd511ae04dc6c982e9018600e40bf837306f60e041c28d2b07fe100429a84dd09c24f5226ec37306f60e041c2932d1a550ba606188d7026e364c0bf838106f60e141b982e919720064200803d17aa348429a8b451a5513562f1837b0bba059c26782731a010ba646b813717aa0ba466c800d18d50ba609b83ff088e04dc0bf82e909c248d466643598d422d2c1548c1085d304dc20085350186074601d932c8187235c09b9345018648d463e40c39b26037420085350186312c2e340c3990a010c0bf87930f961edc3c79239026a30dc06e838106f60e141b985350aae171c0848d35193e1aa417282e911c6093c128828102ea487494b80c30596074426a84dd06b201fc3299268826f207c09b88d702c605946928cb50fee329a0acc159124d0f360b28167130205a40b389a1009e24320d2c135020e4ddc084415982d2058c0b2815913c2013c497415982d2058c0b2805900a6245209bc8d7103e32d469e881f194a128409b81398be62c2a09bc81f15aa217409b8d451b8a17fc1cc83c5030231946d380110c3904de40f817f154e201456a885d02b20e1c1cc8407081230e46e58dc503d22d242cb83cd124e096c12c81a5027204dc4284cb58bf64ffa652c16902ca207c0368c96990300246254c3184a248725a2c4e126592cee1bd837314f30c145ac4a3fa68a323a46bc8d71b412766271932c924f05a40b1816514f22764028892692c70014618494b82d205944b18b3b009e28fa46bc8d71bad24d60b2816712f601444d048d7990248d446b800719ca0ffc0bf816302ca10bc22388291b7634e466f8119126a379246bd2351902001c01e88d703fa33941008d6b0c260ffc21784471b762d146528dbb03fa05fc06e85e30baa179c1b9877b0a0e37d49e884e71bda0fbc1e2894a968b05fc98a86ab0d4a2d12658cdad19be3482652c6a5032a4b2499b4c818c7232c2630c00900ce312a627c16302ca4eb2625cd79190d30c66bc8d3e821304d40848796985b10bc4494b59805e17540b181650bba045c2b14919a63e08f247bc16902ca0154026891891af0dec1b9830102c6059408b88f71b0236841bd83730602001c0bf802f089214d446b905316b234d467280171ad52d666898011189d2d169d3889291ef05a40b280671961235e1778d3882ff037467d88f701ba235c68384cd01ba235c683860118c205fa504c48d075e128461848f781ba3294640817f080a28242178ce911ee235c6838b5919ee4f3c616869d168a224a616c0dd19ee32946408cf519d223dc1c0837b070a0dcc96487071a052d660bf8405088e282247bc17f080a05a40b2806701ba4d920bfc0dd194a4d9406e8b5919ea05fc6258c2d01ba312c46b8d0711ee33aa0bfc0dd1a8632d46528c8119d233fc675879f1022037446b8d070c062e2468581e51af633b410093fd031633c40cd817e9af7037446b8d070c264d4c51893890d3e2e4267fc0dd194a07a46404b5981ba235c68386011712342c6528c8119d2312c0098cf7000621a44428a1519fe2d145ac8d1499d3037446b8d0702ca059c003800519ea33ac13e84cd016d235e06e88d71902329606e816902ca18e49a78ca519e9235e06e88d719d232d26a1c0dd19d300346254a0981ba0ffc67d48d7a67634f425086af01ba178c1c0837b070a0dcc6bc8cf11412001c67a8c4b1af61304302801319da33fc67b87bd1172342c46b8b909413037499d8d7919e227b401c82511a8633a41778a089a874cec6bc8d4312af058c0b2895702314cee06e8ceb000a27b401c8251243a03740f48cea9aeb001490e439b87364e7442e4d4381ba33ea6a0c42f12e1337e2ac9316994b146c40f4c7b85de078a623c0dd1a3a332469a8cf48c3b0e041c2861c968b03749ad93a719fd05c60d08170966732440028d4095db128467e494b82d2058c4ae80711561250e268932c9027204c0c7483b8f3a062a06ec0dd19bd1fa69aa802e82f7181c95640dd82f635e400e800f02f60374017837306f6058c0b28119060a1aa42008403259210bc202939b1076316a333c8650dc625d227ecaed162e01f453a40dd802a337c06e800f0aae31ea06ec17b01ba003c635816702c61344007801d01be0aac63b84df18bd03760bd801b19be059c2f185d502c60374140935d001e037c27e838506e6083c36f85351286317c93983b3085e1fa206ec17b00360374155801d001e199c62347e98c1e) (ReplayFast.packedGroup 6 0x126005932d19b100b6036802d0baa0dec2ee8373060a0154017402d80da05940b480490a360ac405b85e301ba17540168507001605fc6d881371bbe36dc2708c2d128201b209bc0b70bc603742ea802d0a0e01246d8817f00da05940b4851b0562002c16093a7026d0b0605b85e301ba17540168507009236c4036816502d2146c158817f1b5a138c6d6806d00164cb429a939a826f224c217894080930acc0368a1505620124250802d026e369a158c04305fd04de05b817f274e002c9b39257091636fa024c37b06e60124017926b026e17ac1584137816e178c06e85d5005a141c02481371b4e4d0c0bf80b700164e9c3c9921b00da0ec415ac3bf074904de3538496805b04dc1bd837326c201b42ea85dd04fe00b2158d2af00d909fe036844712810126024806c848331bc62881a118a504de026806d167617f497440c38c164af205bc0b700da02ee2fe8ba2816f0dec1b9804d14f1015650a8562809b285403640498baa1774016ca150ac1002e036816502d20c0c005806d02fe03742f185d50702058c0b2837b005a01240028c51142a004c6798d491666140400684cd017613844f68cbd00aa04d413f80b71a663442024c02d00da05fc06e85e30baa0e040b4816306f60e141b98167188628540098cf300220fac64f8b330a0200342508c89006e138463e819b12e6484c1c487de805b01b41c0837b070a0dcc50a8d79005a322c64f804d039601240368143094217dc0bf85e3070232ac39a92a108d23222026c373070201b450a837b070a00b464f817f07b232441df816502ce030a016c02d1af201b450a804d18d6315c0bf80dd0bc617541c08373056a140c63b84e3052202da026c06d1af22854024c609026d00b6036816902ce0fac0df8036801700b4026800b00da05fc06e85e30baa0e040b4816302ca0dcc0b38a151af2090415a850300aa02dc05e883300922422120cd7900da28543028ba3172102de0b48165143601244a6405582fe05a40b1816502ce030442d804925a1002e9b8806d005a18140b5838d02fe03742f185d5070205941bd838506e60ea46258a151916327c28084e116f6310c008800b19120ac43f6828d14360244162865f17590136016804d00da050c250817f016e01546378a151af213346358c5718e62aac63b80bb18be185409bc137172102ee0bf80dd0bc617541d484e10a0202ea02ac06d142a004c06e85e30baa140405d816702d2004c01b80111af201544f640b780da310c50a801306e60e041bd8385193e05fc06e85e30baa140464884e1016d04de036860525850136036802d0c0a05ac0bf838106f60e141b98137009a312c50a8c9f09c2138c6488cab0c2a4b0c5c8404d80da28cc026405582f201b4302817f00aa13846b084d51aed0156036860502fe356426a8d70809b05a40b1816500aa245402689e080ab05a40b18055009224ba09bc241026e02ea122ca150a01090601680b7026f01b406e838106f60e141b98a1507721ef205bc16b02fe03741c0816306e6310c625801119160ac4644828d152500b6036817f01ba178c2ea838102d2058c1bd838506e6059c09b80051942310c50a8013016e327c2808b33077e138443b885f10ca22743e6802d126603244ca82c1034a06840088c88834b18a4315846f0446147c41e402d80da04dc0028c4300262ccc1b9838106f60e1450a8c9f194205fc05b83bf10ee21a494384e10bc6175406e850102d200b4008800d191231f40d0837d00e224f209bc06d02fe05940b38c51142a004c6a48b33016e0efc061c87710ca495c05884a1242502ee0b4816302ca24cc02489e6816f05a40b38d2880db0914308806d026e030c1fd85e30baa179c2f480b70b8e030c0038c80816f187405b85c707020e146bc9372816f179c2f1861d07de03742ea8137034a337c280806d02c605942e3811908924c9c5ac80c3080a05fc0b48167006e4bec05d8241016e12841ca4639840220ea30ec607048b177409b816302ca06942e38cdf264e2d642f18167048a17c42fd8d2c8b8f04dc4ab81a5834a05fc09b806d083e030c1fd85c70012001c6438c4b188617fc0088c8b09aa32222e3c0c300da10143be44dd878a30f20d2c043034a0bfe01e8c8485d3101493441a58c72030a09bc06d018617742f386390859030e03685e70bba137417481a5026e14d4017837b06e6030c647896312ae0bfa174c04305d234720d2c06d0bce17740d284dd856610b20d2c1a5085e503409b41a5826e14d40b18165034a046409b85350fd106960018869026e14d4017817f06f60dcc17481a500323614449898709a2364445482fe85d3313c09b41a5999234fc174879725361e3c91c8c8f02fe0dec0b38d1d034a04d4040804f02ee094468042e98186362a09bc06d026e323c9a7841f103d04de09b8d9100da05fc06e838102d2058c0b285e70bba0dcc022842d19be347417489631ade316c00680111992354c1588135051a276c024892885d304dc6c885dd0bce01b4022842d19be0ba46c28019188e0b946d08557005d0ba66d081371b2217742f3806d008a10b466f8d1d0076155c6d884d1185a100a09bc137008a0ba4242837b070a4dec0fd42e985d2003462d42e9826e05fc174800512c634fc6b78c5b002217fc6a984d5851a0b12174c137008a12141748d1d188e))) (q (ReplayFast.packedGroup 6 0x10c2ec88350fca042c09089488bb348dc11e874f1cc1158e966847308ee0cdc6f78e8f1f063982097d3c9259a169c20f85fb126a04bc2ec8475274a158a097c935083e4b344a2812f1293113c58849459c9a17ec9e492cd0b4e107c2b180dd196a1a6c3af84c703ca07dc36d9263008639841288e8f0012487249ad2cd083e021a09fc2e505de393409f8eb49267095c00281e91601071611381c506de083a156c29f055a07ca0e6c2df039924be20b923492530e8c1d284710891249e05982d1064d014e02981e2864f0c9c05949258d0e189a48fc1a1051e2ec459c4919802e04ac48c8491023b04640ab811c923304ac46e80110f8124562688de7073124365428d93085e101495d490983422ce21cbc82710aa0ebc5318396920f0f1474d4905801e3ac247bcdd51d35213e2f68559109e127a471c4b901b9235e260925889f3235c83484f923a9235e27b84fb20b1233e261925890b749ec05847c18f8202c2427c5ed0ab2110c24e478d8a4e02c2043c12b010d1c9e155811b0d9a1c7a2eec5a70ffa0e841d384730bda116424d853f02c90d5e454844317e1036e2ee80db1701054e1ab81528dcf166c373404f8e4e013c3c6483d81ae2d0a14bc2bf03120a5a10ac46d0429069e2358621034d08e62d1807d0471208e2308d668ef70cec2d081488a230d543bd44bb897614441d3481f8cc24e5433245118bda324a1b4c4ab091614441cc4367a5020d9c1b4824280671a74019481b86364eba3f9c15d0af24c449dd47ed8c7626ea3f4c3e725a5085603882150129118e0ad846300e61f7e2d087a88b6f0b8c29992a882af0d240ab41538b6e054a3e4c02b25551b9e373876a8873166421c463f8f0a2c3a093c59d0182049a1adc63f06b61cdc34c85fb0db51f0e39c81c9039a08ac5fd47bd863a0d1c05b47ad816a02c400d87c08f431a3c33e4787928217f49cd816309fd0ede1db847307ed1df60b184008e8f12dc29892450bda0e921fdc4bf07f51c460038dfe8dbb181c2f9939e8d1714bc23980dc8cbb124436d46539cba282c72d4649a06240e426f90348c8b0024449461d88920e92220c44101b917a62a284008bcf1304234440d8ab64cc42068aca8bc72fd409a929c8703169c2bd84b7070203740b18bfe8bbb2e0427d8049022a22a2190c11906420c022eac03d1e39171e0c78d2701911716931808b09424fd22e0c6a115b516f623883e30745157e24d868b093d147e34e84bf08d1146e35392bc8a070ddc16c8d0089ab02bc058825109424daa1c9c3c5072511a6234849a892f4a140c5447f88e611fc9be449392c2151406e400b80161712234c00b0f0d112600593408887002c427442b80161f22209c00b142d0fee0058a7a87bf002c4674205801608121e6c00b10350ee600587a0875b002c948439580161f0a1c5c00b19ad0e2600593c0870b002c21543818016110a1bdc00b1a8d0dce00588228653002c209430980160f7a181c00b13c507ce00581f28583002c94a42b3801636a2158c00b189909fe0058cb284e3002c6c7424580161702120c00b0b79008e005802282ff002c582416980162a820b3c00b0fe5059600587ac82c7002c388415980164c7206ec00b071502de0058308814b002c03683ff08060e7440d83bc80b3002c0368059056101b620783fe80b3206c2014055882e4dd2028c007258901261558328805f0184052402d90e64c1c2fc8317074a195c32286490c1214ac36782dd0e69002e036816502d20c0c1c08055009200b40b18165005e0b9402893271ae605fc120800b0f3e20d40b28167123223d2017c38102fe01542708241005e14d41604055809200b40b1816500a21fdc6df40519bae012603684170091013630b9252809300b41b98389009a012466f8cd280933334120817f19b2138405b853500910136028804d193a0e24648817f09c209040058949016d01461c48373005a01b406e85e30baa05a40b1816506f60e141228cdf1b2602dc280853500aa01640fd8941085e056413f8ab913ce0144499415980da0c5c1df816902ce056413f8271122109fe0bf84e11bc909c60b28167130a01444dc41598482002c0bf80bd000621a41d6405980aa0904005817f02b20164039898b0565091603680dd0bc617542f3881f08b2056413f8073048a01660bf815900b202f40b48165128901660b48167079a0164138438987520e0602a8535016d0dce016816302ca046491a824102fe14d402a804d1b7e138416042b3879a014c49a427f82ca252c48f805300a2281a02ac0550483112405b40558016000c02a8241110a01b40b28167142a37dc6d6424182fe0acc05e827f003e01b40b480130702058c0b28385103e0e240e6887300ca090449289d714da013c64b42b3803209fc1c4801f103e0e141b9820f05650e26016806d02c605949ab81192592124c3a342b382ce01b40b48013070205941c281cd00ca21cc1208979120a26744cf8989009e4c32158c60b251104de30a870880ab00b407a8055026e32c4036816502d2146c9bc82c0826f00b402a8cdf00da05940b4851b00260064992800b0561015609b802d02c6059402a82b3267a1fdc00c800b265a36b202ac04d269a05940b380b1094201546df42ff89ee35fa160c00b26590ac69968c6a826f01342af40b7a62e00b202ac00b0cb9) (q (ReplayFast.packedGroup 6 0x293e08980b0948317ec3af866b0cc528fe4cb827b0bf61d7c331869b0da60b74364938d069628ce34980b69457173c2fd875f0cc61a6c369899705ba17c431693cf0e6d28a672d8e91034239aa50bc61509ee0ef226ec00709b903561f58cf3282606fc06a4a1592021aac67e89190e2618241af47c18eda0992136c7c1093509a6134826d016d282e2ab83fc940f105c2fe92f909fd164e2fe84171282164c4f6c3a7074611cc2244025804a03924f1c0092036001c76f8e3101ca40cc012c0251bdd278613e80b4805b06fc1f5802c80cb04ac03243d98c160f642fb86410a564d5a4eecbe3148d0916222843b089224a412283a68feb1d7c3fa49ab97aa155c2028403085e4aea4cdc9ab0182266a4c9c15b02be264a4ebc2090d0908c619f8238838f08c40e340a1801a02824ddc77f1a190b8e29982e30e6d26e686b90df078a436235dc89f0d750d0e1a1876a9343148c29289de933f17442ef8500879f37541e78b8a933b103c06e49978d3617ec97b498ba4c209bc138930092f7068453e49798a560d7c941824a929b0dac9e7929f06720f4a48cc60f0e1d1b2634d86c88f43181c3d0406d887601b2470c27d17f61d6497f86d8916b0f1452143398be617b42f5833925163692370c5f70bcd0bce13582f28cbb181413782710495013e10d804e8b63155c32544db8d3a1d0432e44d58d4e12d630085e688a317ac2f786d888831a843e385f10c2a0fda1c8c5ed069f0f1448a8b8a860310fc1ff42c38d56179a156c6a70bcd055e2d88156853f0e94114c5ed093507ce228844083db138c9378c168357161c26741a982be056c27087930f9603120bec273266905e626f88b507662efc35a86e0829f4df434282291a3d023e13792f0810f25d406487d111a901ae004806b029e002403581791cb2021c128838d0e22007c72e8e61003638bc0be81a909c20a447208e6702564ea441a88c7047a0b9446f81170a6a04cc50e848f0ca60f141e1839110fa1f2c0628a2b04ba238404786bd0d6239920bec0090e2206a42708e41047604ac41784d50f9628a20bcc01b00d60024717808704e639940bc806b00121c4400f8e5d095625cc21792cd1cbd021e004806b010e05f49808e6882fb01ac004817d1cc2021c4cb8e671cbe1c4400f8e5d003638bc2738a250fa2005c70c828105322a1c959812b1c8105f603581aa810f01ac0048e59010e390400d817d1c5d06ae004814e82fb06a40bcce61029f397c1b98e68810f00240358e590e22007c72e812b11ba02bc0708087003638bc95985b705aa053c73384e70522031c3e68865019610bc4b88e5e829f006c30b86a3123212443874087801201ac38888dd025602bc07084a11cb2007c72e8e61003638bc95985b709c2484c1b7837705aa21f43e580c7018a0a440998e67022e2774932830080d7253400f814f00d60d8473e406b810e007c0a7894d131605f474e801b058612ac24286af02062aac7248ea1025601ac959829f257101ae0a78087003e25344c5817d1d3a0b0c2558aab1d42040c724812b04ea05e42ff81810356005c03541798c2e07b40bc81f3055a25ec0cc417d803e17e452784b5257209bc0f681f31cfa0d3c4bc414f929a136c043898b058612ac909887d24362f144428837129a17fc0fb80e506ba06ac128826f02fa3a0c081823d1c9e0b940958117029e01aa14fd2b3015e0a7c1a089dc9317006c4a682331c6d0e2630b856482fb4ae41c4408782fa021c00d8e3706e638fa4c4c01b1c71065e1b98e2c82fb2534043819702fa261673f898186e63a22471c49b0a96238a0bec26f02f92466351849f09e624620cbc94d13021a9c0728197262926061618981003e17fc99f8ebb1d463b041e2880a9303136c4a6434f84ea04ac4bd8d5d068a0d3c08b497b8f7a0d4c08b4087929a0d84740894d010e3a921b0c26f06b90b0e1b082c3129925e60818e4886c30d84758894d003e006c74f8e3d12f2136c75b4979878a287429a93c91d510e261c4895784f202da418ce251c2a38740818e1686c3006c00b836112ae38a21b0c94d10620d720bec1ad06c224041a281f302f920c64a6801b04a209d413e826f1d0a007c74f84db1d6e20c4056801703ee01ac0d580e4906338f41e2883101624aa492286a31d7a258e1488a5c90630004090812b1ca204d417781070fc220c411e49578c0609f4261869d0db216dc059494d800e007c00d894d1c260dcc704494d800e37ec7038e0b129a383452781b104a209f47078ad7095621ec44f93a2929b0f1455d8e0f1ad2384a405c71709ce0a44405494b878a3452119c5ff259a107c0fb8def089e08cc3324843837206020d6c29903590c2e2fb87c685e3177c96f42bd861608dc15e884305e10ee618e83b88b4f169c23880dc929314bc39a438187b2182c2fb84f70d460ef49ab8381093d0a0e3e69231050525162fc92be84e30d140c2818305a609c23e4c52b27851d3e304925c86f310a43d8436d86da0de4107462f8c1e29022ecc4a115d116d6351849d093614fc27680dc872b130494785ed08020e541d2439d8b6a25c21cac39d072a126209fc2d70dfe04fa2b1c69f0c021b640e580b304960b8c06887c8827f18bc4dd412f8d5209cc2fd875f098e1b6a043c41f259a04bc0438e4c825f04bc7588563279214d420f92cd027e) (ReplayFast.packedGroup 6 0x1c63af85fb0cc2265c01883250d361b4c39580bf00e202441c2805c8123265c34d85fb0ebe1b4c16e80312606198439580bf00e21b0c19280b70ee21d2c17d832b0d9215f42d383490f7a0ee419886df0d5e163c2d28115024e05140498129012202e42db827d03f6018401581410ed623f43e28bf701822adc2358adc818303045a68b97042a253a0a0cbbb01822b8a048c50d012205742b98141028e2b8c5ba8c3300fa1e1423087de828f1dfc3b588fb11fe22443fd88a309d610c4230814915b905065ce8c0d16b61dac3908296825314341b188e725ae12bc0a0888f0ed6051c094815b0182052418c84eb052e10c45ae41298f0227c456f81291581051e3c08b9f144204a45db4093864a0b7405b83310d5e024c05c814706c6239c96b84af0ed630145698b6b00fa05220a3cb6915a230ac1188c0281270c9435785b704fa07ec02280610056024c4b68b6917d230945d68223034d024e1b1831511de2914507892113ce28e43e2807d042611b40494145864a0b7405b83310d5e051c0a28ac31826303c5d08a4d02b61e0440d8221057e0c6c9194147828e0afc0b3876b14a62d8c6108c1d06360a5c41f815d0c7d059e47c88fb0b9220fc14b8a0d27762d820a3cba715222d1c1188b9a828b0c9416e80b706621abc13e81fb008a01840a28a19062a2e920a2c0c1057e24c44f28ac9158e088c4554127828a2c6c5798a710182049a0a2c1450ed623e447f85c90ff60d8c5938afb14ea13f458b80c10ef505165948b3116322cb4500850d0f0204a623087f2824f2c845388ae704622c4a08ac9970d3617ec3af86d300620c9416e86610e5602fc03880b70ee2265c34d85fb0ebe1b4c16e874b00620c9405b82fb065602c205fc411083603742a8876f0d9101c601883710d3617ec3af86d30e5619844cb8071084e108406e876f0e961b242aa83ee80e31a6c2fd875f0da601c4094874a80e7143418c40718d3617ec2f8807300e200c411281f10d3617ec3af86d30e561b7c33086af0dee185437f86fd0d9202fc18f85490226169c07a842d08b604546098be91856168c28a861e822b051c5228a1b14ae283c52d85a106764bca039c071006207c434d85fb0ebe1b4c395866108a61bdc30a86fd0d9202fc18f8549022a044c2d3842d159e2af44f38ad315622b44561845b0f0a167c28a87f280e31a6c2fd875f0da61984268831f025200c434d85fb0ebe1b4c92c80f5045a08ac11282110e561b7c33086af0d92071c2a48555022603742d3816708b601c437f85f080e30d0c286812700e20514039833d0dce23e447e85c910f20d8c55b8a83157e24dc03a843880e314340ad859d01820c645cb8afb173a2d345da894f075601c43108822824f1434093807302b6167418c8b9d169a08c45dd407380e6276a093c127028a0cf4373859b0a1a23e447d85c9112213ac1b18ab707562afa1b1c5710ea90516571814713e1049e286815b0b3a0cec18c8145012212bc2b9812706c61e9a1a1c3430b3a11ec060833b028a1fe43fd883f11fe1b9c590829716c511ee50c814717490d0e4f2814715910c663c0857106310c7e01881f106e21a6c2fd875f0da60c7c67e925306861bdc36444418bae177c21640bf817e11e43eb43ef84e60c7a1a1c57d0ac217442164319909a17243aa427b86aa008a0d3c2bf0312069a11cc75f0d3608bc0b480b704371dd43a541c78ebe1a6c3a586c90afa16ac08a8560836b15f42d280dc817f14bc1f740a784e6265a018c5fb0ebe198c34d86d3006218b495e4031806217ec3af869b0da6265c16e8ba30e6d02465258a6b13de284c50f833d047100c634d85fb0ebe1b4c65a80910d921d2c01884850cc611ec29985cf0afa029c2b0841f10b502462fd875f0cc61a6c369899705ba0242018c5fb0d3600c42f840a78aaa044c06e8533016102463ba869304f602da018c75f0d3600c4520874a80631a6c2fd875f0da6198c3168031279e0b8a018c03109a21a6c24d899704fa09cc18e85fb0ebe1b4c331862d196a0b7412880a706960bec1a493cf0cda1b244ee86130e6e15f40e585cf0ac2107c2c0834509a2037c0489043204a41b48379035123e413a053c997063a1a6c2fd875f0da6198c16e8a328123142c2978091018202fc4c8898f12ee013c4cc4091906601cc2ce80bd133626944d389a90efe117c3f94073951e2a2c54b804f8b32117c3c087f2806317ec3af86630d361b4c4cb82dd04f6071c28580310d924e341a580b70d2e04a439b4031838e16fc2dd850b132e09ec65a85fb0ebe198c23d869b0da60b74357857d01ba16a42d585a50062304c5618c150eaa17c4473862d25ae1cdc36f8342806311ec285857d01ba15442d285ab0aaa169c2e185bf05ba1a6c35785150a3200c43aa88ed11de23c444587c50a7612cc1c6842d008a024402780a70fe2268c4ca89bf122201cc10d8092809f28e42f887ed0c7606d2018c2dd17d22cfc4e687ed0882029c0188a59009e25b20e3ca2b132e09f413d8cb50bf61d7c331847b0d361b4c16e86af147e15f406e872f0a66149424d85f114821d2c5278561083e184c349866f0b02071c05b833106920c6425885a38ae615c452c44b18f3612c218ccb5f1326304c5618c151636270c59e82130632168c16589ba8f37221c44692d711e21d54568879b1855)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17b400d8011002e37ec705826d1bf212740908535021237f44278e088a930a0c12b885d100e20dc54442838be6118c2f585ed262a17ec5b38f111bfe15241e280111e06158c141885724362e2c1d784d1085e3c2c1ff8403080a104420d853526b2238c7864283878a17b42f283991e1a12841c8849b001e21942688edd051a0a0a2b1c5ed0006290c42e85e5073237ac7864561802637fa2a4c5eb0bda4c5429dcdff0a4f004c784451984ae2d920ebc1d72439144e008806a8a174c64408412382460a546348a8689fb486c5c544f18bf617f47a0421f84e6087a275d3311ed112f64278a8089673ba4258c00f1c1912be1b98f688927137c512447d901a1ada23dcaf1077111b609a846b89c20322231c4631eaa17f479f83ef077220dc41a80090f123d744278efd00861e7a231c4630bfa3cfc1f78009100e0ee43ec8efd1eaa213c3c483dc88c70ee41f78257047a17f479f81d724cd07560048807106e000c0ea926688c3095c0209367243a48c45e444419dd2006476a80410882007c790444180323b54100818707de00243cf881117ea3d9c2788f688873157408f442d80363ba2211c94d0eda4df42768a110d2205fa1f7c5ed0bd617cc98a8f0e87bb17cc7ae43d18be63cc21e6c7810f061ae21dccbbd00fb01f40208dc1001a0ee203ec3b907ba2f2c03e8b37079a205c0f48a61001217b410089c9169220444128251179e078c14083d080fb0f745e583b9102e298400485ed001a3704007820117be1e7c927880510222d3c0c782810496094493381e50bda093c172881714c2002403e8aeb083e2b8203ec20100f90f7600883b887a3092c11b8b4e879b00346e043b98bf617cc75b43b58bda17ac08d82ab06950eb621183a0836b149c0da438585b21ef2030c06108f90d9e2fd86db0cd212843df4363883e48d203ec82914ee34d203dc0410c7101e62ff85f3221101de03b85c70192326c3e6807b26cd01de03b8869076601f403c89d280ef4a1c0018077031d0d5681290871a6a3ea21a5c76d07a62e8c15e870a86934e3c200841b01b90d0e43a8529067f113406e433d8d6a1bb219dc0131cbd0ce6021803d1df10cce22580dc86631c5c271829126de308a192d21703a60df218fc1e103b24d1a18dc2ef19c50c66466925711810c5614781a124822ea2094c28d025109b613680b4861314fc06e42e38c22114a165c5ad07690afe1268271264509de13b83f4857b1b346ab4109807e042214bcd83005d08be2638814806308bc018427b8d46246212ec2e10f85090e01f85e284730aa492142318bde4fba117c0b9213908b63528b86844317ec19c421f899a158a10dc551092503c613a80f0842b0bdc5a042118c0a0eb20fdc607134107c62ac8394838f1a643a741b38d4e22ca0d3c0090e2105a62fb85bc82cf17f492a416180120e620aec60713bd03f613980fc82a718340d941498bea49c20a3c57d0b4d05162bf84bc82830f74184412985224502093c99f079904569cc8efc81d316b42d7868481cf16b42d7867c81831db46dc40bfa46e095c35d882c817b14843c640a79dda0a3479a40a1889e2a1204ac3330579024e004810481231924048914d09c2457a048c4e309ce451a039d06f051e410a018d00f051e405a017c69b0bf600bc01880638cda17c2018c031005e17ec4cb83250d361d7c36982dd045e02dc039834b0d9201c411c80630d3617ec3af86d3005e18b461440738ebe1a6c10d407186aa0d1c3a540638d0a183c39b92510bae173c192827d093607ec9668560805f1a6c964802e80bb17ec34d86310be1013e23885a702b21b22011c347004500be3af85fb0cc2265c018869b0da60b7435780710e6e0b8c9288a470bbe142c02e827b0122029c0e58063083e36c4542832b005e01cc965804e80e70cac0cd8037014201cc0af8093012a02fc05e859908be0c64060896e817b292405e8c068183057c2cc831914ca2dbc2b9807506cd02fe52b8c25017b03a445f93ba812b25a45288c1b181e300423687810129024e165862108d63abc7278e831d2222f4081825d01cd01ce0cd8037012611b40398983138a271c4e189bd0f0a02562cc87f280e711b40b08095139e272c03989c0812b11b410f81610f0a18842358eb91d5e393c74888bd094e1eac42288a3012a0f4429c843324ed028619580bd012626c44db89b3136a26bc0b080be805f08b4050802e817b057c19580c1017a054c00a8de2817b04545ee895b17b62f5c5f08b53155e1e142bc80bc822b15cc08a895f17ca2fb45ec8b55156a1e0405ec33f017a118a08ac785022a251c4ac892d08c20cfc03e895d02be166405e87a8822b08841658a7f08de090a060c91d147628d451c8a3d146e02fe23780738b3201ca027c115009e24e45868b0716122c0c2bc80be809f013c060846d0f02206c3f988ef17ee144c59185991629013e49e893b009e24fa08ac9f713ea245c4fc89fb13fe166422f81610631030658f8b27162e2cac2b980bf8b321862049c9111206243c485804f1225018e01881cb0882018c058409180ba1a6c33b85da80bb1d7c34d874b0d9217ec369899705ba01c439b85df0bae291c9288661006201741b881f107de15740e5842c80bb1d7c34d874b0d92173c2eb89970bf61b4c16e816900ba107c24d856080bb265c018832500b9) (q (ReplayFast.packedGroup 6 0x4221e5c0131c05064e08480130bf6383c084801d032638440848dfb09c60f2c1ac41938326158c0844311803e0c421d5c18d04a20a0448041938212004c0c984d1021200742fd83ab1c22383c1e5c12110da37ea1d5c10906b3007c70041938212004c70485ed093e33f42bd854b0326037421d83aa832712e467e41918956138c9b441218be60424090801d1dd104862f98191021202e42208f5482130454084812107ba06440048f750772064425585f3085a25cc21789231ea906462f985fd1e7d048608a8121022a17ec0c983cb021204542bc83c515760f42084c359022e04540848f4f0be63d9c6568ca90012064400b8ed9273a3c044278f588213045408483d1803600446fd41098be6045408480111c1904261ac8009090a04541e584e7078a1c64250810887970f2c08a43af8d2619fa1acc1210229058605385fd1e51045e08a8011014e380c08a86f30e36045c12485ed022a0aa412785fb04ca17cc11c41558e3612445a5835904c9045e08a86f3022e02b415485ed0bd61f2400b85fb003617cc11c81f902aa1c3438741178bda126c24e85fb022a17cc08b816105521bcc38d824f047200443e081130f5905860538f36822f029c0d982491e59045608b811507a217f42fd8f23075e3c7c78d8f19078a0584792846316ae3b7a231c00f1c0105860538f170bf617b414e861b08c6128425c873902c1118e2b98f2682c3029c78b85fd1e320f1400485ed0bd60584452885724362e2c2688cfd093e1c2425c8205085e0eac78e43af9e363c642558e0100120f14458800f1dbd045e1e88115014e045c795924d102217f479c8009034217b44049239167209441268f5105fa15ba0a2c5fb0bda17ac67e849f0e12128425c8145040a0e1c34892ea822f0f4408a924d1022209c42a8463022e00241c8411788c60f4408a924d10221f3c05384f10bfa3ca425781171e86139c559800f1c09045e92685fd10221f9410e88271c0a13442f685eb19fa12e4357861b053a1ce424f8709040a045c1d7842f0bfa3cec1d5c41107fd045e2fe84d10bda17ac67e84b90d5e186c14e87390e1e0aac770849f0e1216a41d5800d107a3b34275830f015a045c77b93130d6d13ae29a82e50e8a338c77b884f237512be70284af001e2aca257c00d1d9a3cec4278ac51ded118e08a83d1095e13ac92688111106209c2fe84630766123c217853508063cea231c11507a212bc27584e108c513ae2fe8f3c896320440ec879e895f4934404889d2472204442a9287034217ec1e28b3902c218a431587850d6a328c0c843d18be63d542f985fd1e7e3d2c1e884af07720f7425580090ed10f462f985fd1e7e00241dc83d107ba12ac491842f177e152470643d18be6213c0218efc822b143408a85f31ed20dcc7aa41158be617f479f80091e960a0405383d107720f742588ee915ae221427581148a9313840078ee88a1b0a04053850d1e2e3c6c2fd85fd1e463c6479385ed049609449988ef30086152478f8571094215ce0d98f1c8ae30f14311885f07623c742688db08a9300242558d6c8a1b029c28685fb050200240d085ed0ae2092c7998f2b078a1524400885702ea2aa40b08f2f0d6a336c1c84571801206841288b39100220142a48f2b1ea24cc42b7c3390f3d152690b818b03fa228490d85eb078a0ebc314842f0d0e1a02286c28108c60a542fe84f10d5e029c2f68f291e86092c28682670bda092c127831d0c3617ac3e08db88a1b4cc47a244639566003c0edc5fd1c09029e2f985fd08c6029c0ed850d001238142788f19154a003c770450d83b6029c2f984630bd617b498a85fb16ce3c4478181a7002600340078f091d8e3b741e2828d1576202c7868f130bd617b498a820110263c54268894c88bb20dc662428395e234c44ba41db814e144c09040a78506029c27882570be6118c2fe845d1e3206840ba8801100a200c90b9231246e062c0ed879e88bb029c090c5fd00223812053c0a70bf617cc23182830242152479181938022383a0c8c85d10d20f141d783b1032605842cc845d032215bc28688708a930a34775801d1e9a0f142a481a1100a2044189c63502e5048605382830be6118c2fd81211e460c4c7a683c5249a20442a4c3971ead0c4e05385fb0026383a090c0a70be6118c2fd801f1e9a3db47ab890d1dfe010c177932e814f04842f984630506029c0d085491e360c460098e00814f029c2508310814f0a0c09082570bc217b418984850936029c2a4c01f079700447034313824215c4188c5f308c60a0c09085490796095c0ba8803246248dc453880510aa0e1c35f83110aea1d6c18988ee8ae312ac2b8454984ae17840ba88011142201442a85e511a212842a48571003e005c767879f007e3d1c4278ef88ae33d242b1c0131c15152614085ed014e126c78f828f0c561c542b840a7814e0a341488f1b1e3e13dc79240a7814e3d2400e8ee6814f029c00e8aad1e360a3c7a740a7846a3b7c771828f09ee029a090c28304ae17cc23183c50a9217940b084a10ae6158c1408121078a095c2f681a11e3e126c268831f1485158e12b85ed1752178441781a12436158c78f45798022382a2b9c2830be6118c1e2854902c212842f28108824305d4400921b114218ac38a8717024215c62f685eb0e1e126c7b04563893604862688b8a8213) (ReplayFast.packedGroup 6 0x203c3718975096a43122e1d09521820a0434090a3120209bc31490b709a2425433490c30502430434090a312021aec85685c321821b3486386690502425434090a3120213448618629216e1aec85685fd24a51b36268866921860a0486090950d02428c842817d218a21b4363d0150d87003c72546bb84a22e2c42f9239121209bc84246698cd242b486086b59c961304679469783b22d92334c669218217e463890c88d030a3c14690c709f64052339d21b242e0ec49a8818c8cdf1a8c9644669a12a18b484290a3061f392c007830e8c5b18b48604667852a192600790148c7f002c8424639801a3e4a31bc28102f918d62a490c68c6309bc138462d8d564b22187c009020a4052138c90104e20c3a314c0131c95189e3b687a08c4705743d0871513a116861f485a08c431b8c91d461f8c1e1db41b5852b08ed18660c683c50ce517460f48005258d16d6147828d20d10c86190811e8b1b043c05845338a660c9a221c6a3093a110c94645298c26158a15ec637057912fe9d8862688ef1c2463c8712865f0cbc2c644458d4616d42a5849c887f0ff4199c43d06650e7e23a894082cb180425f85b902ca0e7a114c229098205941d040fb8bfa059c9cd80fb0cc90cfe21f833e865b14a41fb40fb865a03ea114c4c104520e9a1ebc3d708890fe62e883f8813f027c23b89408a7f0c2420044bb8a7e12ea2d3c3ff080210f418445758bde1a021ebc4b707ae0e82222c06d0b4e0c2422285748bc721b47f945e189824dd22efc01f239d0a7e260829e8baf4bd48dc45c9803245f22e3c00d1d31170e2f582c28b7f00648d345bd896e0c222ddc4c109310f9e1f389288b5f1a7461345a780da0c241fe45a580263a322d1c7bb016916861f280dc8b3f003c74d459b852a08822c7c60b1851162e20a899c8aff106c1ff457d8d4e15046494579882e17f44f692cc80c7018c3304575897603722b9c42107ca1eba2b8c3bf066d15be2b388948ac71a742ed45618d4e03740bf84f5093d152635185e68a8f15641ef453b87b6072a296c01d0149149e0038dfa8a1b002471743bd981639aa066c19b1be1029622392cd088e0ffc20b8013019a029474b40cd888e0ffc20284030a6a007c2588019077a03342869359007a3b247618ed7019e002c765450d80320334009850d000e37e2066c013014a033428ec0071c251436258844707fe101420185350c22151a1dec013014a00647168013034e033622384030a6a0ffc25886110082357c42e80cd12860ef2278c26f264507e6352824f04961f040fc870a863b093c18e824a89d7002491443f98b9e16941fc83bc8963004c25880a51d6912be757898d1cc10c262a583088837106c25744b18962111c4b892cd0c22100c1ff854b0a7e104406e86c710b512c6223861124b6100c1ff88750a9612be20880dc88c7193c9be4441825244b221dce05000a396a052c447259a0292216d2f51d010fbe02080431f1d0f7602087d287970024730437b9f8a080489640a58c22111c1bd8013003a0f2c54280a50806151442d43cb85b61d721d7c4ab26d10dee223861106f60ddc05280b30d8e007400992a8814b184422380a486f7111c308837b014b496c1b980a510ea0b8c267437b888e2a1405980b50d8e0dec09885810b160ff21acc3c5072d0c4683d84ab20e1057e82e84ab20b503e628e815f01f10c06290852c84d721dc5cc9212844304d410085c6834b2334400414589561c945784081824217b42f5931501023c340a282211e1213840d24221824217ac2f693150ac1051609085eb0bda4c5429d812116ce05142f585ed262a020478684ab27ee0fba102cd570e15076e128824b05020a0a040c5eb0bda4c5409080811e0604840088dfe810304842f585ed262a02040d2cedd0242003c6ff4081824217ac2f69315028a2d9c1f780811e2637fc2938193852a139c053c6671715020605381210bd617b498a8f0516ce0fbc0c98f09078a020424d849d09a214d45c588630fc206947638f0b0bda126c27985b508220c020d2c5eb0bda4c540ed82e519c606920edc5ed053a13442f5824d049e09ac14082a50e0a204c05b81fd075d02062f585ed262a04840c98f09014e3c145b383ef0be612840ed820504960d7c38784d109224b145c5800110be48941c98405001a3b1c040842f07fa3c2a040c12116ce0fbc5c588650f9a218c94d885f113a0f1404081a59de2213c7854081826a1adc64d80c50102062414281a4840b17ac2f693150242064c78481db16ce0fbc1e280a71e0a0a040068ec709720c442f585ed262a10bc110864f1e164ca41ab841104090c461008a68844310bc1ff8f0a83b704846ff4193824215820a2c1210bf617b42f593151e2104860538109024217ec0a284f11e6617ec00f8f23034200240ed8281032606320edc5fb003e3c8c0d080090bda092c1288b392442200490b81df06f9051608481450026076a0c9c4b111b1051608481210326029c1e5801306b20c4421681a10bf6186c2f685eb1c1613dc67e81451002485c926828104961f248e241458bda4bf459c81e504a22404126822102890f46403928707a10d6600984ab003e0f74246853506b210b41c3840508023822216c85710ba485c40383d087bb21f443d9217247238041e8c5ed0342493438e8b388327029c0c98e030026))) (q (ReplayFast.packedGroup 6 0x57436e84c518e90f669a5879907b231d2278c6dd18ba0572241c5f7055911a634f85da85cf079409cc6dd05ce04e219ec18f031a07f40cd93d104c21d9438a86ea864709444bd42cd899a00ba15ac4a1005d0a961df86dc805311a4014414984fa2fec26686d6819b10a45bd40a78dba1c04130403584fa072c01a930a8053432401480a70c0a2e8c06640d18eee4f42047c6a50cba023a053d085212a034486180a7218a05248518aa50d8d052601485fd15020332053d095210a034486181a11c9600a405381492146072c29d800f077e42dc80a84e1051a12520a4c2a5202a425484280d1218606847258029014e072c29d817d077e42dc1408148854b00a41668e4a81a3392c8428029212a029c6798013094242dc06890a3054a431412b86c3202a1384146936a854b392c01483eb039505262708494819b00a484a80a7218e392c0a48605054a428c10990b7181212843619015245e4c8443e8251242e033498342a5a18e029c361901509c605240148e4b212a09bc0a893070016430c0cd86552189052672590c70052425405390850292428c3619015054a430c1988a2d218a204429d81cb104e42dc1df8d14854b029c1f58cf309424c8412b81cb218905268428029014e431c84a82a521860684361901509c637c44368811218a220c3008149245e42dc25082b50f150b3607582cc85d736d468a42cd899a09cc05942a59c96029c863909500520fac6798013094242dc26f93b510fa485c466800f202a0a546f886ed03361c5430392da842718149f886051172176468a41498d3e18442f840ef89c60a546f88a7d1022203c44186e3067a48ba068c0290bee05ec86440ab81fa05f413984cd016603442db4029a12a392c01480ab014e42b407790c30292004c85b83c50426431455d864884271d640cd818d092a2024268889d21920556415862a82930a04278832281df05ac053861b02a2504c00990a304a209f485b90c509560a9411d936b105e20d441684d9242e220c44f818d031e12346ad86bd042615ac29e82cd103a225a055d0ad210a004c85b80ab218a00240aa80ef202a0bac08d814904a225ec86142eba146095c2dc414980120554077901505560522077c0a709c203ba0aac0a701564314255800902aa430c175864882ab0a0419181498c12186c05380ab218a002499182511782003c80a8ad709c22aec43d8145077e48e438a86ee8157029c05590a30012120c2dc82510292430c0d093d90c3213842508d1b2029052605380ab2146002424185b904a2182439485f502921284007901509c20552241c0ab0647428c152c28d0c910556339887d242502ae34c86af0012029c139829d02fa23ac08d8281054a405427093d921862e54304872909061c0c4588323077e02dc0e086468053392c8569095014e431c05590a3051e055400990b709be00a486284ab05062fac45c4029a18e029c84a8e4b0156055400990b72146180c45c84a104fa1d6401480b28c530a3c5b2879f04a22044517935e8b731a5c58040aba18e392c85680a7015643140aa81512186004c16390b682ab42148568009212a392c31490b7218e029c26f800f202a0a54077c0770c7102ae31f80ef218e42b484a85b90156430a077ce4b094209cc077817c8157068400481550c3242dc34f80aa82ab0a0414a9335202a09443ea81548b73431c725909502fa16e4250827301df23ac05980ef068a0ae607582b88b7317d40be8281002642dc05384df091621f446686ed0c0e1c543394483894209cc0a44155803a42da055c6110bb5029e0aa90c101561a8c0538033093612e494684830bd611dc2d4861f24d9120e860933f01550556860815501561a8c2fc86328157392c00881550156392c31690c70c5242dc05390c1212a0a3c361901509ce00b486186810b724312055ce4b0c6a18b43619015218e42b47258629216e055405390c1006643140c990c3282606fc12882752192258c57c8ccf0a9a0efc2bd84b90156037439a8483006d18b60aa90c121460c3e2ff863082ab18b486180a721820c3c351849b0942392c0aa90850c5242dc01984c1218a42b412b87d50c6b004484a4155861e42140538629216e43048518cfd115212840aa90950b860a0431690c30342130431a90ac8c5b4304337830e8b8722a467e8a150b521db493641558552055419a430f88d2421486090951c9618b42e190c5061e42b435a90c3154a1922187d0850c5a0c3c84a462da10a431c84a8e4b014e18a485b90c1214633f4250862d2186068426090ad0cce18d600486188c5b18b485145c3a18200cc053c469014d147e30992ae896b358c9c58b3888d3004472540a789a2430484a86692186170c05390a308d242b425a90850c0a147c86286350d0318a485b90c112ea234c41384c1165d147e23490ad09a2425433490c30b86029c85184b5210a181428f90c0896b18a485b81a1249a125440783bf2462072c5d490c488d3029c85185c30cd2430c31490b7212a1344138c3c51716204c43292312691029e2e18669218642542688271210a430405390c70d5609bc2ff82be84e3430426890950cd2430c2e186ab0c5242dc9ec90ad04fe392a053d0c10d5618a485b84b5210a002c86280a712ea42b44658605113e11a413884a116fd12d686086ab0c5242dc9ec924d215a) (q (ReplayFast.packedGroup 6 0xd9c23e86d30d421bbc0d08ad9155205cc76b46ef9f9a3b54177859703d21b9e11f818903c51b4e0218009000621a43cf88050cea2b644a58ed88ceb3f34691900288fb010c0048003110a1e7c408847d179e0a041e984d115e219b603e8ba288fb0d9c11880830086002400188850f3e20944088c0b0402068423e84df276a4bd457884a1005e466a23ed19d1ece0bbc0f481e286cf08c41b3860715fe181c614804300121c4420292690956401c6918fce86cf010c004879f1022302c0cd87110cea1b72118c083008600240018885046206841a1836708fa3b545a4825102362a047c08ad71b8111f61a180430462068400480030f3e20445e7828102fa1e2423e43678686010c11881a10012000c0048367010511f67b286ef1691118e1288b4886cf1e2468784a1005e124c90543438d524b22041c52d010501662fb9357048a016203ec20106fa01f20b9c00900861e7c0019221100a2174128817303ca1d7c1b342d5902248b215cc1a104630024369411585e609cc475817d1a020be416a82b88107020c0048115001a08c208ac08300120454118c5931d150456231808300120454118800f0f0e4b347ea91ab209610bc100847d06f908c60b18fd51d16003c8258669152a45ba08ac083000a002423181871d9e3ce470386db1e961bfc08a92c31e9d020e1a1836308c6114c1a1823101061b9c37b870d034219b412b82ef0fdd19b61c3866c8e1b3d2c47991808e0b1fac0bb46f7a3060414382905c8dcf1b9c95686f702110d0e118846301061c341a184530fb247843668fe88e1b010c956879f1022114c3c387190e1a46ac6ca8fd48e330ee46ca8fe88e13095c6ba456b83d22724100921d104a15ac0f142318462118c38441638832022c20085f702c60e8a386c0030f111c2695e93c9083e17cc39f868f0cc11c160078e9e8463118c57f8230870f12ac22789228463118c95e83870d1e113c118438788c619a461480830e22101420b83871faa46bc97a916e870f1c1438484ab0e1a0e1a388c68f0be6207c9e9470d906e4e744a88fea8e13479c97a8fe88e0b460c7e387019abe1e22336c59322dd118e231866d0012001479c8e070c0e3d2c3078f4f001a3b3c37fc1a104024bd41be8f2b1012087c44e84ff1e9a0efc6b146ef84a219e45e7466d8106118c303866d0dce1bdc377844f12461284255802f1e991bde37b892f23561bf60f48c448def113c49184a1095600bca14466d8106118c30385930cda3b3c3668f4a8cdb19b47ea85d1235519b6373879f000620143c48d0f15b219b2377c5931e711bae995848c8dcf03d419c46db882e1ec2336c2b523c1118e04184630012038c745800f001a412c7ea860f235e138c2cd446388c6010c2f785eb2792107c96680630cda1d04332824d03ca30c236bc1a10da71e7c910881104a2063433cc2812601118e231800901c645bc74582ef001e412c303828d183246aa071c0e30391118e1b186070686183c231841f0b0a4b32231c04308c63f9c7f583151fd1118e3cf88350d9a33148f14343a3021b347e341c98bd6212420c877d0115038e2f5884924c6022c07183428107020c30881c8865b464c79785d11f9507261b981c91e920cb48ec85d108c63f92196c607010507261b980830bd6061c30391d9083e10041ff85510da61b5c0e486792352212493180e3065919e68ec81a1071a241c1f9844f0cf23f941008ae48daf00343668fe48da700244f691a88d9b068403d45858ebe19b457a446f8aae17bc505843f0cee497a111c55717e217bc58e8585141619dc3a4408381060dcc29682231fca4f2c22785f30be21d0c3d04463801a3a6a111c5f325864ab48ee92f522fd020e296808282770a5494b40838d9a0dcc04185f1255a1a6c8bf91db154a025e2cf905a8107020c8ee80971e9204ec1b18fe4827708041be8811101217f49cb92cd043a48e48d491db085e242400487d90d6e09448bf811b20b5025e2e88fe5246a113c231408381063f9491a844f080a025c9668f48812f06840028ad91002201490b88550bfa37c48d4905b001e23da041c0431b5636bc0d0806f040217441be8f4910222024966878708a6087491c889d085e46a48ed808501064bf448492470276088c237809703ce09645e946cd8a5a47642ab86a718aa36c40d98521192610fc20d864f01cd1b2e30890ba8d8f183c30890be8d87184c84c46bd8ebe00bc4bc9222870f21741c346bb8c26184484946b5898600ba34bc0091c8d150635084c109364a3c27984ed0a8205fc2d083ac8d03137c99646738d1e198a337c717170919a635492bc812b08dc68c8d170129199e21783bf0c4519361488b648c930efc2f2464789361b2c1b5463f8c022e220c5d21724361db40c6818b050207f41e98afd0d0918e6214937488ef0fec27b86a3279a126c25b847724d9170e35285c3063a13b40fc44778b5211da2afc96b261d011e217804687f313dc35193cd0abe0fe424d456b85ca15aa1fcd26d00260fe231ac25110c118ce01786c90f4a071a316c4a1095600bc8454205840a0f4a30cc11b0556081411645d98d421db44a6842309a213b4217849708ea16e60fe862e88eb193423a817f0e91108e35084228b6f201497e456b84a24bc229ec4fb07a509de34f8601099a02ac07e8273045e09dc39b453ba5a6) (ReplayFast.packedGroup 6 0x3de40d092f519f2302c82a848785024a1c1e984d114490dee17780430fb24e64691879f0f2e289441a87e1047a09441ba8367183e2e8a1bac37b1a1d097e1ba84870012387c97a825e890f0bbc02193990f3e1e5c4428a25106a1f8411e825112fa0dee25084870b450dd6007837500123de497a871886eb186c3ec8d2317be1f1c336416180de0d8c0b0425f96f23a520b0c59302c1085e7c2800f1c5505860378083030e159c1ba84e1042e00240b0917506f6068437c849682c305843548203250e1c9c12f8fdb0e42493212fc25f04021ade37c86b682c313840b0859b03423f6a390c281077b0d2c12543758ace020c0c3837500121c84392871109264a1c1de800f20a236547bc43bd94520ef470f472585e61aa403780830752061c14e86f700421c3405b809b083e0c0c034470d8d524db237bc6a90ded0dd6021856701061c341ba8fc50dae3f6a386c0430f26485c9cc84930f1229bc3869045001e3a0a386c6a90e4a4004801870d1f011c9603e8bcf0be20a040be860f2415159e03780830ace085c39282170012080c5bc872784be010c7ef813504021be40424725801213842cd83431f89159e2b3800906861c8681e800f1cf5159e2b3939909261c665bc8711a0aa1b9e0078e948acf4e64249878900861e4c90b85670f8e1ac403e88988acf2f8c83c84d9801e3af21bac18726322044100807b06fa28a4007905086cf471c3668fde8463464c1189174851317f420b939b128214d42178a0884ab0ad46874173a736250429a842f24ed04261478b6480df164c084817300de0dcc0068e0a80df05cc041856700de3ca417782550876003c770828d09c2212c11f42559e52348c1b3406f821201bc041800900864e643cf8797106a1f840068e0305de040411e823f1a1e289412a8289094e1364243810b06ea04322cbcf350d623cca2b3c1730212020c2b38597001a10ea2cbc5670086165c36b8f3e8b2f4e642498f430c1219a22b3c00900864e6436b84930f1200347068e110d62383a0b9c1090106159c0b9800d0b2e07a401d80050f3e201441288350dcd165e0f4803b000a1e7c1188805104a20d42cb8e808dcf1b9c2cbc6750b2d1b9e8b98557279519d617786e682e7159c01d80050212020c0c3879f100a003433a81731452165a0b9c0050076000c24980051cf61f640b94675801a001401d800309261e7c402878902e62b6475c93cf1d6d05ce30d817307721f1a2b3c10901060dcc2b38343001a3a3c0028eaf15b20d6440245678076001408480830006159c0068203000a00ec00184930f3e201433a80050076000c24987890dae3adc75c8e3b0e1b1c9c54046758cea2b6435490510def046c155834b8c1e0d2a33acad9238d159e00680050076000c24986a90ace259474a4567800a1aa43c4896502e72f8c75e416189264a1c6f84117904e220c369411589c204d452a410982e6020c08b8109022a159c33a8ed5034205842378ed282c33b2c0b08a6717463b6233ac043000a1e7c002880515b23f3433a87d90c7e40022b3c0431fb63b3456c8005243d11be2ab9218822b042408b81730f0e010c08a8f2925ea0d9e7a181611745045610080050ba207a44e49175104a31ea084c117008605cc354811506ce3b3408486f71da5042608b811502e6010c04183671daa068476683a9043e3b5c0848a811db20bac1df84fe86cf020c002836708de1bf435486f71ff111be00286fd1fb50d9e002879f0006201456c8fdb0bfa124c5409002822b1e1c08a4223899211240d9c551087d045608b804302e6020c1d4836702124ab408a8f3d1b6206cc26885210c1e088c2378f430822166c2b08ee0822b0ea402182011e7e0df408488110f3e10ec5d18f3f06fa204440786e31106209c646818701ea3d0c08a84df1a0a34549da8f41091e10c421983c90ace19ba33cc2510cf24932191c28106451bde2ab928e8da74ed45cc8d14822f05cc1a181170da63b347e280051a461f647ef86b11fb9045e3698343008605cc04183a90dee1c3479e8f2925ea3d0c08b87c68e1b020c0b9804306861bdc0f480050402272441281e305de45cc37fc5f318e11bde1d486f71e524bd47a181090f8d1bde100800503d2272441281e305de17cc23e87c722f11b4e20b871086cf1aa400282010f3e20444128bcf05020d9a23ec003092510b6270929686cf07a45a48b8d03c505ce23e808306ce05cc004842d1c4a26ac713442d885a0024386442d9d5e1744705439b84a24c021b3c04308fa0024041834306ce0e6c1188e2487372de40218009073610b4759413b89ce04ea336cbe320f111f60048083008605cc23e86d30462010c00486f7065a1f643cf8805102219b437f46f78d42010c37b46d388fa05cc00480830da61c3602182308da7010c004870d0da60cb410092f510760684900470d80861aa437bc0090f3e201440886f70dff3fe456c8ed28def08045e7837d05023d74231824a8ddf183c0c5430d80061e4c457830c88fb2de40b980430012020c1a1847d0da608c66d881b309a2128411846d39f96348c7fe447d80860024041839b068605cc100804300121e7c4088bcf08fa003c039447da49e2fd48cb4231912608c4934439b9b6206cc26884a111260e6c118c42f080a282a0b9c0430012020c3cf8003100a209441a885d0462)))) (q (q (ReplayFast.packedGroup 6 0x3b1a070c00f2041012e037804b008a003472c4057878a058c26e404b80de012c0228057125e43ea025c04506c6015c022804b001a164c21d40c79106209c26f891a8097011402580572732124c037892f00f3031c8804057808a01bc41c838d00960ea4022806f00f2015c0b0800d01c20054329850d157604bc73240e180de4e64434849301922f140f68e2e80af01e4025804500de015c9cc886910ba124c54d80c9a246031e3078ba30eda48d4227864f0cf901e6022836300960114037804300ae000c249800d1cce1ac43c48e6480af00340d3404b808a01bc00c86c4808b01bc0258079008a015c7d08fa9018e3e8c20c808b0392100421792ad0a6a49dc6a68faf076a3dca063c06f1f560f1470c800f1ee613845e28abb10be21947d692250f9a05f41398281018e038405984a1098e0e4c10d93c680af011403c806f00ae43b4064878721cd032603790ef007e0f1472c800f203a138409a8bc51576048c42f886521e622743e680c9018a4ad4312862b0d0e062454e842f26f9015e0228079009601bc0e080570f0e43ea02bc06f03d608642c980568433137c2cd8787203d07ae037800f03d607b637b8e6683d7061c26f8493250e302c51489e90b89070602280790096080403781c122360f14354803f01ea07ac1e5800f204a04d40f641eb878a0e5c4088bcf05023984127800f27920b9429a835483830e341d4806f0382003c32986f71cce137c5b893ed094200bc73241c180de1aa4100803f0382138409a859b04420a0498081eb078a07b637c8a9c83d70d2c89141c180de080481383c50d5201bc9e492cd0a6a10bc93b8a690e4240aa051cbe3014605ea022c07900960114037834321da4efc2f993c9085e1f1c29a927721e501e60378079018714b47d2407980de01e404fc52d21d101e602580790a5a08040378e5d001e4084336835880f3012c037826900de030c30d86a900de05ec2968cdd1cba12ac179800f204204d40f6910d053a1c349e480b70436070434a83ed0de9012e03781eb0096398487d8c41082e281c2b98222809707ac03c806f0096439c0b980bb21e5012e0f5807900de012c7d1817301763eba025c1eb00f201bc0258f07013e3c4c5b38ba2813f137c0408436809701e40f5848700de012c3c38057a202086414082ab203e1384110404b850e010c20383a900de137c2cd84090096209c44188c51a09012e10f86df04021aa44088825179e0a04127930105ca099c0f1873300ae012c269800f1cca027c38b841712cd134e36f85052052105c38b8bf8886f105c5b984fe8813396c007901e880f01bc7318407224627ac5d1440789be166c0079026850f010c3cf8811179e0a04001888510d201bc23e828904331aa41de910083d7121c03c81eb09d601bc7d4911b078a00fc9258a63187907ae243807900de07ac8778fa11e0a0f1401f800715aa290c42e84df155243cc9e790f083d701bc02181eb1f5632ec65f8ec709ba0f140038409080e492c5218599086e134c5e341eb83d63c3c10c882712962f1478986f71db9086678786a91022231c5e782812602094493e834b270a3c4a0f5c04304021aa40038ad5154e01ec434885d102220945e78281049e4c0417281e303ca194410c81eb0696159c6a591230d02345426b85390a6e0f041434567800e13744a58aa9080a32d4893448780de159c243807900de16147d090e70bee1f1c87984df0b3640740078e588b0b01bc30d89eb02f5121e03c806f090e159e1a190ec890f0d0c7828ad5110a17cc3e390f309be4ed457884a1005e43c21eec00f1db901e6296807900de164c87b437b8ae617f420b8a070447088c1d3435984021aa45e7828126020d2c886800f1a1101e6037807904d314b4883407980f201bc2968043221243a47d28f090d522b545538201119220444128bcf0502093c98082e505f209441a581e3221a07949c2910b04bf09a434987f480f301bc30d852d21d201e40bd40c38a5a181c8748bd121ed020e35480c280df01bc1b1808284634e64537416394c6492a0b0c16107fe100c2a8832882c3113419f83290bd1020e1b9808300de0584118816300120bbc2c28cf9051a0f720b1c16306f61e7c402881104be3fe40d0884084bf0dec001816304be121c1ee425f94de2a542b3416382c6097c0048fd9152a0d6212fcb790fb2348c5f19204846301bc12f8161030e0dcc11885a30b2646f47ec8c490342302c336c811043a1ada2d1c37307b916162c98fd887bb164c1acd04f001e3a3a118c16106e60dec12f8083071a00241ac879f000620445378ff904622f3c5fe86a905020ef4900435980120dcc1ee856706b220144088b39249a302c128828126023f2a2b3d06d095f003c757448786f61e7c4088fb3040210bc1be808b23790f760c381a1095e003c836437b81ea0f7212fc16100de058c12f8373068645ca12fc00902c201bc1b9825f06863f2c37c8fb284bf181c1b98669208608ee0078e8082c301bc041816104760d8c12f437588ba124a1b3c41f259a1614229423b82020a342708a25250e20dc0c6816f0475097e2c9806f02c2020c0c382ef04be0dec0078367001228a470f8a6719f2302c2438e9486cf0584177804301064e64691879f0f2e289441a87e109a208f411f825105020dd41e9836686f70bbc1bd800920a2) (q (ReplayFast.packedGroup 6 0xc41b98efb1f2a42942e886a900af4b24865403b803a00c401d855d150a364c158859e809700240e08efa807701bc0188373096242e2018c04b1b6600ec0188057001a390202bc031009600ec296908300fa10640458401085e14d46a68057201901f601d80310a5a420c7c4804b210201f480680cf09c241fc10086fb21162f8c84483c50c6e204a03ec0310076015e0078e408063012c0188419080215442bc403180960d8c025803b0062002434b8f8f001e404402b84e112562f3c5fe828104ce42ca02bc013215500c601d804b00ae00c41f78f8f0f26080403d81a12162181c966868f0be610bc91f40318076012c02b80311c2e003c7b880cf1f1a028c7cb83c5034229bc3c583d117463e6a018c1870082357c3cf8a6f0f1220445e7807d0186003c0188367219d00c63e3803102f62f8c85340c383d6393a04fc0d71c9d015e02b8095018601041008d5f0f26343c3c4921709424ff41be802f0392433a02bc057012a027c061c52d1f21027e35480410402357c3c98789242e0df403e85f102f61b2a04ac52d2155015e29690a08097015c050804b007602542c99080812b00ec0258ef1007a001c001862d1a1d015e2c9804b013e029404a8ec71e0a3c1c02080cf0186015a04ac04b012a027c542842f014a00f402b800703da10ec8738201001e088c80f40578096025404f8d93080a2a14217889309a2137c02b8fa31f5e4aec5bc8faa80af02543cf88110006012c5e7828100ad027e025803b1f124204025803b1de2001c04a8d5f00f6221442e819b0c5a4ed48468219279e4224554908a812b027c0508094813f027c08a8094813f012c04f818881873b7400781a6813f02546c98a85014a1574025803d013e111c06190f7000e1e7c40893fd025e443432c8858812b012c01d852d2105012e2c9804b0142025210bc55d150a0bf43914095809600ec04a800d1bf90256025803b000a025401e821700061e7c512880509be2b6485990b1089e189a10bc03d000a0034001821714de393a10bc03d00061e240f5cbe31ca1035e3588e50812b012c01d8019001a3922025c0d71b26105c06b8d93080a2a1421780a5012a012c0f58255042e010476680cf1bf2003c7614217842e09a476689ad1da909a644984e10f3e2044100837d096509560c3800908763b34989800f1dc2088e14684e1116d085e44984df09c204843e38eed001e38420f5cecb1e52010400489ad0006224c798878909be165a06bc095009600ec76280d7040237f436d8efd06fa2044090882711062e8c3698f0081af00ec04a8ef700123b14020807b0f3e06844088efd179e04843e38f01051e05ec77a409581ae045406b8a85012a012c01e842f000a000c3cf8893100a137c27081c115b207ac8018fdb0f120ee45d141eb800a07045bc821681af025401d80d683932de4859825521a1035e00281e9007a07043cf880515b23e5c5f187091f3102962ae80a51509025604a804b150a10bc2ae800503d200f444984e101ae07240f58f7681af07a40028a85085e157406b81eb001e3872052c0d70391025601d8005007a1e7c4028ad900f23e341a18f9680f3001401e879f104a20440f4820100f62f3c0f1819d05020b945a492cf0129012e01d804b014a04542968078838300f40f489c904022044412818f03c608dc90e407980f23be2052c04b014a045620b8d92814b04540528115009600ec77c8f912142404c00280390f26485c2e88bfd21761b1c5e84115809600ec00e8ef91f22428435485d1176642ea025c115009607040528f391faa412c002838e838307040258115001204140528009150a10bc2ae8f7b04463b8a0e0c1150076070402581150076002408280a52025012e08a804b150a157413481c9014a45ba134ca85085e157400481c9014a3f1c795822383d207aa0e4c6a905fa07242d9875083d700f44e4820101c22094099828b03c5072699882fd1686047a025c1150076012c0e0c0a52155012e01d8009014a3e44850833920261e4c9c8804a822b045400e8161801e3a2a03ccf9100f2174412b90bb17c642f208ac00f022a00747034115803a00247108d5f0ba21e2474e8be31d3d038602082010f71035e2ae933105fa035c08f407996923be2025cef91f220ce42b590be80771214037803b009601e4070800d1c5e040c72d4079890a00ec03c81610b9e15e2070c485002a00ea03cc59300f2121401d804b00de00540708edd02063c1a070c06f000e03260068e5a80f3038403c9399022901e60708485009600ec037804305de348c9cc879f10ba289441a84d1047e0a040f580790192058e1e281631ba903862c9806f090a038201dc787007504564428869051100ee0e4804b00de00ec111811505de0dd467c81c10502099e5d183d30e3e149410d8401083a104a111cfa3020625fc7b941c1a056003c733403b809601bc177803b03da33e414681c1203e003c21d41ed9f46001c763403b80960bbc037803b0392000c3cf8d23106a08fc14081ec84332de45f186dd0c92449a0f6c03b144a134402bc1eb07a644047898057224507ae1e9910117c61e2489341c98096072403780c300de4bd42fe812e839301bc070c0e10a5a43da070c06f0096040c29680e11cb907060d3800707b904be296812e831314b4784412f9746443201dc03b007e) (ReplayFast.packedGroup 6 0x61c10082770d522ecc007807f0c1e1db431f829d1b720a043ca814e80ff08040008dd320d247dc09a8221050a06841be8281092e20441278433104e08743e787e505ca0ec403f80c5020e04342b680f884ef138405d8286815700c402b807d04aa001426f859b04ee39fc70486a901562ecc75482971d4d09de018828b0dbe001401886a917660a4c13b800f20ce419414bc1a10ae20baa149c00f1dc90a2e0079040850f003c834425584aa0024746826985de33e41468267801e413212ac00922e21aa400280091e763a34179820104aa46d41be8811101e209c44186e304ce46e4307876d053a1c3405b83030d264df43fa842f0c32261c8264267a36a362436f84df1a2a3414051848f07920f1c21991b70a6e19ba12ac2f30d520ea4303800f209a13842cd822123720a043b6829d0e1a0f4c38580b70e5a1a54073850082df221441b887d242e48b40b78d4e84333cb47aa8f57154a3b9203ec21900ae002401882550b4a021403e42558012469c05d826880fb086402b8267001200c4100825504d20014004807d06fa203c9188013059a01ba134d1d525ea45f2133c031000a002412a825f84be32dc00984291c11097e7a383791d3109562eb91708433086430786a900ae00249578204847700242d2421980ae00c400482190d520014004803100fa08040d0837d1012227410292af0c223d1c8ea833701460efc6b191d2840b00c410242198d522ecc102c5a5234d01f67aa91d1236a3a9c1ed833680af01f401880571fdd028e35485fb0d79015e02b803100fa028a0e0c1a1100a204433c81748147028c97282052312348c0e091f0840b4b9410281c18c121e4c2f981c10d1e4edc0c54205a3e24b9435480030f261e5c42e88d5242e20845d9833d23660a04127820100f60b940f1819f83360b9a03ec05700fa00c40cf8ff1008606840f6c79f263620ea0f5c0430dad067e0cf8b791fe9067e26f8cd519a2010c340889314864da407ac5390a6e117c28a889a81af137c001936910d22214250802f1fe612ac3698fd680fb015c01880d700fa00c407a819e83cf462c0d086ee81eb4c6441a8825102200fc3c981c90c1e03d40c541c99b2a462a0cfd319106a20440cf820101fe0df48c5419f833e00ba03ec03100ae035c03e41c1877e492c521842f09a24df431d836a833f4e7444284a1276a463c0808189a0d204be0078eaa81eb19d4177816d047901f69ce8869263220d44128811007e03d4100807b179e066c140812f00fa1a3c36e83d326fa11fc165407d81fe01f48c7412f8d360a5c17281e303ca1a3c3fa40d7807e1b5c354931910220d0c03d8bcf033e06741409301049e094417c921d03ca079c12f8dc71b860a048fa80d723ee183c3b6820481af4e744428869007e1a0468293b5052614e429b8431094901f626f82a50761015e03e805700623fba03ec03100ae01f4051c6cd23d901f68e780830b1e46243ec91ee80af00c402b80d71fc601f4018804301463f5c15c8ff081af3f8c041807d9f924dfc35940578062015c03e80d70bfa00fc3cf881125d204ba06bc03100ae035c03e412f84020df48c587d905c647d206bc03f26ce495c3c792250f3e2044100837d236a184417191f506d210bc00e882920c901f636691d080af015c03e85f30f8e163c041803f0f3e20d406b80ff998a1f648fd40d7a2e246348c78191003a410202bc5f3007e1e7c02b40c3801e4162051c0850bfa3fd49748fc901fe1aca042c6a10c2a4aba03ec5fd0c16163c3e3868f07b101be73f8ea912a23aaa02bc83501ea1f1c8ea817b22fa254491e91d305ca1a6c14b4045801e3a6201dc28d252d00c61b98031007620e402b803b006201146d99086808b00ec01880571f52011410082ef24f24bd414082672239015e01d80311cc20034018803b1cc200c401d8057210e364c20b8031007601147d482011e1a00f487d8007249e330a02bc045007600c47d482ef19f20a34661404b800e22d2022c03b006243b402280a5210d00ee02580a10075012e1b9806f006200ec0068e4c80770dcc01d806f0062012c6d98f94809700c4037803b1b66015c020807d001212c485c804b0f3e1a8440893fd2199015e02b8f95014a3f2a02bc05700fa364c052841922e501f63c390ae80af36cc85286a9096242e4025c0091abe29bc02b403b806200ec0258a851b261574158807d010a3b4c0028e25001e04147bf4085806200ec025855d150a364c1588085082e3cf2042c0310076012c03c807d8aba2a146c982b1014a105c8b9404b806201bc0254079800a0702025c37300f100ee01880090076012c5428d930aba10bc20282b100fa021495d80a31da63dfc7fc828d17c624cc7fd40a3950a364c2ae82b10402010492781c11dcd0216018803b009601f46c9855d150a0ac404284b11fc902165428d930aba0ac400481c109623d2203ecd930aba029454282b1085e410c1968fcb040212c48bf8b79232e139c14a88b680f33bec03c8f9480770024018803b00962a146c9855d014a10bc20282b1257608ec257888100820804542842f1b2610142ae82b1017200245bc8be300fa07a448282571b2e05dc99c83c30782200440284ad24361edc90b87b5076602149fe805b0b3a3784274407d9ec23d7c1478518809701bc018807d06e6012c7ca407d80de))) (q (ReplayFast.packedGroup 6 0x15c7118171027d015e01380d7000a00c4768402781ae00c401b80290136015c03280830256009c7524065800a235c7a940578136035c0328031006e00a4100805700de05c46338c6304ee0872037c005052e04845d1405780ca026c02b80d7046a00c401b802902ae080409580271d4e3a641be880f246218441dd808500dd055e0028f470026382204dc0d7001200c401b8029038e015c06b800900ca00dc018818702ae08046c48d8d1d1a46d413b81a106fa46e4404889d013610bc111826681371db430786a126fa053c34384be80af035c0028065006200dc0c4809b00ae05bc24183791d4905be2418f5280af17dc10087c7052e015c1bc8eaa80af05bc02b93fc852f001464c8c9504ee3d6204dc0d7001200c401b80290136071e0e380832365071e00280091e75026e032818901ae00140048031006e00a41008d891b1a3cec30385f30d1e09dc8dc876d0c5e4df40e3842f236e48fc417923705ca026a13bc16f051e137c2e993b5091e204c12fc431086614542b7420583fa174a0c4c0d7000a00c412f815781ae002410240d780ca00c401b802902ae062413b80d7052e235c7f742979fe20a4c05d8ff485270a3c5c992ef0f25035e13b818902ae019401880d70bee31c47f740d7806217dc06b8ba31fe9035e2fb828f25de035a13bc0310312019413b8fe2842b1e7c16a418982ae019401881890429068e14781a327f908560208201042906260208201249e1e7c40893fd06160622142c04103171e749fe4157806201940ab8fd70126062c7be4277803a08de0828f7c82af01940188157040201043cf881127fa0df48dc8b7923690856927883b03420722041c12b0105055e020879f106a209440888050402302c0c780d902da08dc0f140d99792499a04dc8df1be61554501800f1d19020e2ad8d7f0fee237c06c815680cb00c401b80290106019404d8005042908665d18e86842b3cb473f81718256009e19b8429004e019a04dc00922e10196018803700522b2c998828104a2020c0028009043206840c688111012209c441923902e20794032840d0d5200c404d842915c1026e2fe8f531c12004c7a386d3253e3d62032cacb26620b443548e8d1e760bcc0958065042a026c05b4219806200dc0148083000a0d0c17e93311eaa30d46f98555107903be3ce8bf48107020c01880ef1f921b348c540ef806200dc0148acb26620944140897b01de3fc20e4d065001e3a9a0e3c5f30ebe071c364837f05661982038c69b0ebe01c2041c6ff006200dc014808303923fbc7e48acb26620bf4128828114fa066c3548bb31fae1b7413083bf04323fcc0538abb00923df210cc6cf005d07260418031039208648c441078c12041a10cc0410d1e0864134c8db2081086610c87a3052a10bc9be918e84ab252436e41c9806200dc01481c926610866270807683930a04077c0410869020e01880ef1f92020c7f140ef8be603ba0cfc0131cfd03be01880ef2312020c8e740ef806200dc014819f22fa182c5d18be3231e46340e4904125320a5427180ef110a2354376819b15e21c5473f917107c24b6a0e4c01d22f9067e3548acb04a22ecc97491a70082357c02fd21d244221740cf4057a4fe1b4a01bc03700ae00c40e4805f0012001410c86a71c463df47f88fd71da213042f38541093618047fa84d10bc5086602f8009006e015c35380310dc23f5a02fc1c9006e015c01886ff1efa3fc402f8fc9154a1ad47f941eb89ce21b20e4c031006e062e0078e228283192c01985fb11d609cc26d405f83d63fc201bc057006200dc02f80090d4e01f4746413b8282285a03ec5fd0bcd017e01b803f00ae00c402f86ff0f26485c75381a1145a49349168e37050214f4755405f806e015c01886ff007e3a9c36b8e7e806f01f411a80570d4e00c42be813b001200140c583a904d2130494785e70dc2180424d854d001e08642d0854107420eb428381b5017a0c9c059805f05b200da0c5c13b0012015c35380310026095209dc07d007e015c018879302760a1400782770c1e07240c542858062003c13b827f8c12146a13bc03f04024bd49279068827700fc9b387e30d4e003c09d84d100764bd427c41c983424194100924e8277127c00985350636416203ec0570d4e00c403e813b001209fc8b8413b80ae00c403e86ff0a16072203ec07d0276002402b86a700621bfc007827f236a41340d081350d6a46dc04391b90bb22e8a043c4e7052a021a09dc0570d4e00c437f800f007e1e4c36b921720ca2f3c09d8281077a47da03ec01300fa002402b86a70062095613f91a680fb004c018807d007e45f436b91d080fb00c4009861b22fa49240bd4057806201f47f7807d0062388c03e80570062095409f80051da217f40668ba309be3fd209fc0091fad03f607e817d039604fc1dd425580fa00c40098fe2820f1ca40e383830e1501f603e80311d4a041c03e803105de33e41468220820f01f40188057020e00147a991890d5208045d991ed03420df4404889d0bfa0cdc10f929f077e47bc6b191f08443003c8314107801246ca055c3bf03963aa203fd065062a419a03ec03100ae01f412a807f25ea0bbc67c828d0156003c10e40ab817641a203fc03100ae01f412a80ab020e01fc10ec0bb1d55041e05d918e81f3183c957407f8062015c03e82550156) (q (ReplayFast.packedGroup 6 0x105c2b981c126e90da619f857e86b7250450383b709fd0d663c78a43244a1344576839886af357c42e43558c2a15921a8c00f205906ae05981ab015d0b3e2ff82ce8697003c819434388ce1d9c5b2433d804e47ca196c00f20850c8e41b8d2e80e74a8c0399034862b03ac193403b803200ea186c009000e3c0a17fc52d23750be65a885110f410ba6003879285cf010c01442cb903e16243314293800e3bba01dc52d28161a9c01d8611262908ee0038e0880ff23544ba406f8d4e4c5201dc03b052601bc88c806f00760e343088c3f18a901be01d82930476009c01d806f00fe087601391fe80ff01fc355821d007501fe01d8c83047600ec00e83fb059601fc82042cb87f6009c8fc9191154a47f2149c41707ad08ee296941100761a9c10ec611255d07b61b990e4826f440c0038f1481af15641ab403b8a5a0cec01d8ff70076087400f8292807700ec35592c9003e035c09b91f900121b348ac4137a376035e00f8027283100ee01d852d21d6007c8988027232100ee296803b003e0afc7fb403b8076007c06b852d003a0ae206bc52d05a900ee01d852d01ae446429682ff222e010409b879f10224ff400f90da826f020c16540d781ae08ec1c740d7807614b406b801f026e456206bc23b0a5a504429680d7003e455a06bc52d003e01043268257119e455201dc52d00764464296803b0052007c86d813725ea445a01dc52d0052035c013803f0a5a08ec3cf803b106a13443ab803323f9035e2968029007e14b411d801f22b204dc06b915709a207b211dc52d04750b8685a92f523990b662ac864a85ab007483542d199de35f206bc79f106a035c8ab91310066308c8aa42cb97723cec00290f8857f3ee40138fa68573408c013903285273ee406b8fa6843b3f5c0048fa683cf0a4c73d4137803e185400e813703cd07ce86b80051e3101be30a8381043a13dc351801d279a126c2a1854f096e01bc1ea81f3142d0ace13b8e6a856339ec0048e58854b2ebc72b429d9c32002470f4297800e3bb2149c0071c050a1e28e8e9684ff3a540038e1084ef001c0358e0084cf18a47c2423383064b640c2422784ea4c120f3c61118aa1a9c27b864703cd04ee4088bfc826f1a8c2f884f700261a8c9e6849b0af604ec96e81f30e5a1f2409b83510ce2505a09dd3cd0d4613dc24d857b0275087623b83f8842f255c0c241ed85224a5a0f3c6a3034e126a0efc6a708e9070625b853e81a71db406941a78d42187a0bdc1cb0a7503ee20b80fa82e31a9415f416f85be140a04cc001013105b630583d8806b00d43ac416b882a12ea0adc1a70875049e248812682af0094119414f842e029207fc227070903e6352829c804f05ac01340d985c20d6a069c60f029d03360ad87a88157180c47040858d462532037c0dd0a8612642c3811c80af0e9c1df84a1054d009e018802700de0424018802700ae0214066800902da03fc552800d1d1a1354754408582f61aa404280d9001201f406940a788464cfa042c02700ae00c40b64057810a029c02b806f004e00c408481a102e2005471b828d09c22a940558494819b03340d0809903d9029e0b78057004e00c406681a10132029c2df82930f261bbc8dc40a78132068441d879f03a616da04cc1d903be1ffa02bc0270062015c04c80a7004e00c406680850d5203f40068ea903d603e47554109801a3a9a04cc1c1014e01bc013803122e2462c00481571e5a172427083c5079e39fc08484050131070605381e702de033401380310382209c5e2809a83cf009c01880d9001216fa06cc0cd00621b5c02180d8819b05c40664189800a055e01e86fc81ff003407f40a7804e00c4053800d1c6d0426018806f2316068401480430f260c340f3918e81b300a456583232661033603780311d4d029e00a802680df029c013803100de103400688d7119e39fc7468ea90012095c049827f1d55024e18f810880df009c018809301b201bc00a800d0bee3a9471b84e1020a00140668e0882972e8c82f412191064ed207fc0151c6d03660498031004e003401b8e7e812705bc04940d380620622049c027014e00c40b880ff1d1a3a9410e80931c6e052c06c803d063e38241288257025637cc46e8ea902320b94250874101a61c0c75540d98f3e201441a85f30242036412b8ea881ff05c407f80311d1903fe0b880311d4a029c0188e7f15964cc4128827305023aa453e819b01fe215415285e481ff2014408926703a6063a04cc12b0131029e07f8031004e05b435386e10062055c053418982e23a320b6c00d1d49029e05385f7055a03fc018802902da46243ec8be323dd05b601b80a78dfe00c401480ff2366010c05391890fb247bc2fa81218d1e0402053c0430f3e20442f9868f0202017c12893010502063c0c681fd033618bc053405f8006017a080c02f0ebe1284174866081ff03fc0028031004e01bc09085f7001a38245d180cd09be3aaa07fc189006200a4042810100860bbc691879f0f26209441a823d04a2099c07f86ef02da19d2133c2671d561db431942678ebe1c0c143421d80323a620e3c2570e0906261a1817b8062015c0134171801a009a0b7c03102af0484013413f89be138482a41218012026e0068e8c810b00c4013806f8032171a032c4e31c6d015e0068e7e806f17dc0bd4027806200dc01480d7004e) (ReplayFast.packedGroup 6 0xe5420c8961011610042de85dc872b108c0f8842308fe0ea4260816b10b613041ca85dd0e8e152c1ec442b88461a9c28f442380ce398421180671cd1108e0338e5f08fe019c2fe81731746399a1f0c00f20ad0ca69e492cd0a6a10bc8e192772399086e10d84010806112c19440678022019a1b3c4a1005e3fca16ccddb0731065e27084df20d1027e48a8a4280cf065c004809f00ce3a3449a815a80cf065c04f878700ce108a11ec4290abd065e0cb8e1d032e261411e81971cf639fc1b38e810e023a12155c869055508f60cb809f047a1e1c8c8423d822a39fa0cbc23d032e117c716423d832e08f404f82d9119e3ab21d6c84f018908f623f8197047a117c75a423d847a3ab411e8d5f0bf64c0c2498ec0847b01043cf88351abe221434d85fb0ebe00bc250848d276a14d49c686c905ca08f412886d50a560eb442c8eaa875b21d421542b189be34143338d1483af4b2480241d5870a3fc20cbc1971c4601043cf883503ae075214ec0811eb22e8c7ad41d59d52065e04f81d5032e010414e82570ab2151c3cf922116ca20d40cd8281246e066400d82e5023e0e74501429d86e63afa0eac787013e0a747168e2904ae0ac4712825703a90ac65a48db31d990a762308ebf08c2027c6c984050f0e11fc6d980411abe3ac47078e93092613741f08ebc813f027c14e82b10f0e39fa1bcc37908850a7604f8e45053a027c1b3c45f1d110a7614e809f1cfd0a7614e809f13010a7604f8e1d013e1e1c23f8e81273a21744428e851cf62bc455484df1d063a245bc8e8684a71e442f2409f813e0d9c1298e230f0e0a721b3c09f0d2e1e1c0144253813e11fc129840706ce108c260863886cf108c20385fd08520d9c9328eac86cf3a946608eaa84a7094c004836703f23a5a1b3c2cd06ce056a18dc5fd082e48aa129c2ef00121e1c0ad8e93279248dc29a88350fca0c6c09ec01b1c65027e04f8e17013e388c04f813d04a616c47164253827a027c22f8253003620c2129c1f91fc104f604f87d91c51027e09e8529013e04f41298ea50052040c00d8e3684a73ab423a8e8c827b027c01487d91d51027e04f8529027a01049b392311ca2075e12b81d7246d04f604f847f0fb204f4129869d0c2617c411883b884a71f6401f93670f9a006c1188e3d07720eb499f8ebc827b14a43c38e92818b184c2f8409f818a3934062878708fe357c723849314de1c0404f8e52818b1e1c23f803f26ce1f3400d80c50fb23ac471c93cf075a3aca062c01b0fb20bbc98c8835047a094c9ce813d018a040c30993cf0926114c83e40c5818a38ca09ece93020638f2062c03f26ce1f3409a8b4511ea138429b813d018912068e384932379111600f84451fd911fe222801f2801102629883f682571284255840880cf0cdc214812b00ce12045884477803e3a62222c01f088a1a3223ac6130775111600f844513e507560ea8788888b007c222845f22160dcc00891070f0e43dc035870088cf001c3804445888a007c00883731d351116222845f8c26114a222c011003e1112223d3c9083e1cfc33044458f0e111474f87011d1511160048e8a887700240028f44886f0f1483b44358c263152211c0051c1110760048e8e881300bc8c1415f82be412a1b4d1b7236a0da48dc440780123a321b4c4df12e9089601784c709960da42a8822482ef05dc0f48e0a87f3137c46043e1877249921eec42916ed0f6e217840525810f662c583fe87af17f440f43d5878a3a9a1e8c5ff058219921e7c30d21ad0ef62ac8442876f1284255802f22290ed61df84a126110eb61488a868737004414e438f801e0a921c2c60d0a350e066ee80288683156424e849f0a42141c2d6897085e718242f99252855b1834334428389be4da2112c33f080507e620b8b7682cb31fc28483e302d6037418484f50b750506020924a825b006c81240fd882e05ac0b24049809203e688290d90062443a024c04921d6436c07e814121f2444488983c522320bcc141860f0e1a03e405b86930c5e4df40fe8225040e10bc178812d0fea29a414081f88507444c1e291170146137c9f691148283436c88c840d02820ab42f582830eda029c04285c3085e13442768281116e077c2dc42838282445488990f90506436a156c141222a444c87c90db17460a0e88b81932046003c72f40fd809243ac1c690db222630fc88c8ba3222e09cc88884df01fa445472f811711a6003c4ba8295204509ce88c81ed871a0ab2024c04921aa09cc4dc827321ae07b486e90e5050643849e780a28507437c55d901b0dee438c26f82830e2e0a041cd814484e707b486e85fd1502035e0b990e2809300c487a803101ae449488f80490d3e087c881817d04e60a041e293cf0bf644ac26f894b16e2219425086208557221436940498062447c89291290702440c1e293ed1576134426f902d2256012408d82ab0d4a183c387871306be0d0406f80150b1a378a1c0c031223e00c42fe84171502330489540d780620e04892803122060f1406b908f0d56010c1c292cd06c6107c2178fb10b4e08042778a9d026a40b21c2c03101ae423c88183c5008604dc1ac43838836169a1c0c031038239a21bfc1fd10250436172853502190de618484b9088905960b2894086eb0f141ac4087826a021a096d331025a0a0481184e110250ab661f82ac8383))))) (q (q (q (ReplayFast.packedGroup 6 0x40b204ac787223100060338001012a1bcc38d82a9066a02e417b8153012a000403386f301b602e427982a9066a004435580ad0922047204ac09500ce000405c840d1fee1aac01d801b068102e604a80b91fee019c00080b90052049c0d4809507361aac9cc8fd7069e0752093c001012a00ec7f140b98352025403380010d560e6c05c815b2592049a0adc001012a02e401d8fec824f3f847ce900527320d3a05cc3730001025603380010d5600ec00d80950de60aa40088335017214a4964823903321ddc0568127023b044c13640b980ce000404a82a9066a0044124871b0c261aac3e083050e160dc41048195039e4cfa04ac0670002025420686ab075a004475640958002025405c801b02ed02e600d837302bd02560338001017206a408e86ab25920254273815b008247dc1ba91b8812b02540208a4300220f54746411d8d560dcc08e84e702b64b248699399239a0d3c907415b8012117a08ec373023a004472a411d80820474004815a8353019c00086ab0a3d054e67e827b05ba054c1af40ad815a2fc20ccccfd06be09ea0afc0111c7d047635592970502240419a831d04a20b9418292211a6a0d1c0cd853507be066207ac2a9066a092438d86f30d560eb406283050f8208245a59215057a065205cc001017200eca0040b986e600ec34640ad815a0472000c0b902be3fbc05c815f23e6000405c815f00ce09248f840018352000405c815f23e5000605c815f008203d42738613000200240338a43078a19a48f640f582be177c05cc0f502be3fdc07a815f13fa03d40af8067017209247fa40b985ea138405c806700020a8c1d480f502be002436f850506320b9c99882fd05324b9c0f081d906062cd218cc4e103220d9c9b442f581ea057c00f8fe285774b2483b40f5857600040af806701ea006c124906b0652013207ac15f01ea0aec033800107de47fa15dc0f502be019c15d8249003e475207ac0f50002002409a81a98036057c0bbc0111c6d04d602084df0352357c09a88d50efe1e0c374413589be2d143d18793111205dc29c853708621f2c1e181350b9503d60af80f50577007c8eb40f582be006c07a801f20b103d603386a90002002407a933105fa0a04156c041055903d603386130002057c00f82e701ea4ab2156c4e30f260c649b3415f82be0bd400880670002057c15d83c11d6a00240a78249219a4e741568a6f24010f06008800102be0aec0338eb500360f040088e388783053c020800909ce0f0496782e50022393469a8a7711250f06273814f00120a0494b80111c990aee0af852d05750bd60088e2484630024118415f82be0bd40088e2c85eb0f040af800100ce002438082f50c26006c234907a85eb002417a43c182be14b47f6815f0002019c296861300121c04215415f8c260004033814f04924ab400d815f07de10747c28f7100124e64434888507811076004840789c24f9c32d83b887df184c95683290012357c434888510ba0f04309801b04920ab42349075155241e21e0c4df129611ea194c0091abe05f64348885178a2b5c1dc417789c24da44ec8a431126129c25183c1086622520afc613003609240a7852d02be3fac7c88f7b008600240c8844282bf184c00d852d02ee00241c68d5f08d2057c68741778a5a053c3098041255a05dc07ac009032203d46b24177801214b4124861308d21c048f340f58012138c0c89297050205f40088e9e800300040b180111d19025600884068003058c04a806700023f640bb80f50492470a0bbc011083903d68e091c30d52053c857803f0036413c273929705024c64449824b100a10bc1288011259a05da000c163012a019c000839b01ea3f7c1248fe081eb019c7f08cc71996053c7c783ef00363de44ec87a3111203d433d400182c6019c000824902b7004474b415382a602da000c09502c6019c223845f00020044086c32902b5000626f8001029e006c0088e3302b6391c51281350fa21f9c2358281259e04349e4445f80223a52223c163012a010400d813f144d10061e4866f25c5058e00880670f0e058c75642898f26486c9b392570511025604a801f185e1e1c3464095812a007c7ea840100cd110e2348fe88803058c7f64095803e025420091b0885711a48f444018f0e475a04ac067012a007c0b191a6812b019c29682490036058c0a780952352412c8d7803f09c6276494b853505024f2498084631e71058e354851e80cf00440338e5900ce058c1cac0111c31058e0338163002239a21c2c4e713aa35f217ac4e11abe28920b1c163070a0e5417a84010a260e540b1847f00ce0bd420086a70847444c6af834f90ba21a41a7440180ce43e217ac37302c711fc033839502c60bd41abc0111cbd0ac643488d505610bd617a835707b300447304357a56e184c57f851306ae1c0489343579abe124a17ad2b70c2643ec87f835721022a142ae842f00822bfc88084df02f22efc4498281094200440a982f502b50d5e1ab85f300224b24347844702b50d5e3099319273a234c43485f325860ac488041638022058c23f8067072a0d5c03590f886af43e4888911306ae0f141db839882c7004423f8067072a058c0358e5a82c7398c0208d5f1cb621740b143b5a2224454889911720462aac1da880a836706cc2d0439580220e54215806722310e56211847f0752) (q (ReplayFast.packedGroup 6 0x164c0e681cf87d63ab20e6c5fd150205ea0a4c1491c59071600690048293005471f40d78c0a0b04307820d0ef21a1433f84570cae27b2047c0d704de4c1c0cd8149011e06f48eb91f323fa47fc83591f9032e19520dec1490352035c3028417140e13fc9ba8763073e23a20d4c00f1d59069e0078818833310841f187ae8293164c0168eac81af13345fd81cb0eb22ddc13e81490cbe035a0cac52d281505f6137817c82d308043ed906a82b302542fe8b5127a2115c0b483e702b1062e2c9911882fb19741264177a3be41c43c5920882e700547ff412797f61d64093822b0399035606a8317074e13242d040d5882a103c2d0861c80c31ec4670806101a901ce11a8072826f10ec09b4163861a07ca000c0010389057e080838a813b0274000412784fa4c2a083c0f521b904060de822681eb005c00040d98bf6040202fc00900bd035e29780d881a72b541a74067971e03dc5a8401f80ce007c0008f9f00620afa033cfb1003f019c000801f21b214b486d40958bfa034a033c01f01ae019c04a40d7812a00c419d40d3884e13241d34095803e4464296910e803f007c000809521ba049c88f4095812a03d4069800117c6437c06b90d7020e438c0a9c2b527f1041e35782cf1711035e00090db0c7e035a07ac0d300024392069c0950752000407a80310402041c01b804901a6445c01890f90402397c0079023076e1f6a069c6070d361db4069410781ea00c404a869b020e445c14793fd19f2204440782e511061b8c1fc410781ea00c4000809504021a6c307876d02a6444c069c729020e1c2c21780d282a703d404a80310c7e43e400083c51cbe0edc096cacd023b003c15c40f5812a0ea400080f5025a054c02486070239056e9eb826082a744640a993c9259a14d421792772255054e0208137031644aa096d3cf0129047637290f481eb44640fc8095803e000404a812d023a025400080f521b6010486b90e10956054c87184df177e4da421792cd079d054e870860f0d42435c1d492bd1372437c55d901b071e000c42e8aa881eb0254018811d0752000488a90f902a6012430d8bc31746445c26f82b127da4a1c07a4153812a00c408e911521f212ac0a99117276a4a949fe4153846a00c488a800117462f0c2f983c515764fb472f82b909a20dac1e981a705ae0c5208ec095003e000408e812da1ba049e0189110823b000408e812721c605cc86d41278176025208ec001012a00c408e80378752012401b90ea823b02540189115023a445c26f93fd03464a1c1589112823b00c41c68c3f174502e627088270f9e220c4c3887708da122c12f848e812b007c88f800121ca446405c80952206033c1a88e68821b220c13540f98f3e204407c842f0f422d4437881fd01f734ec13040f98f261a3c307924b077e48fc0ae81fd0de24f4205cc3a9000202e402482f321e902e600083a9009202e400f912b223e0ac494391032252439426f93ed01eb0efc36e819b1815036e225868f0be6098436e852f0d16106c9708348819716a43d040b980020ea488c80ad009100fe22487e901b9007e01f831b003d02b634780fa807f09cc00fc001007603e400f86a3253e4b24307803b015a02143b680a709a213ec276842f03be19fc0fe8049007e00c445b828d057102b600f86a325924a7c307803b21ca08040249119109e423c1778a9524f240b414084fb155a28143e48382803f00ec00f80f8814b443c033c0312209007e01d801f0d4e4b2403382010062012487c9113222e0f1414792f50702204a033d0d721be436c2ab93c9061a26aa00fc01f2232439489590f525ea4ff484788110ab225c4413842f0896032c1c19381205900fe1b990da803f1aac11a803b25920122000c1630002007c01f8fa91f620dcc7d3403f8002007c033803f254d019e01f8001007644141b9910e807f007c000803f21f643e41b99102807f000400f803f025a006c8118373205900fe000803f00ce029405685130d56184c05c8373257a108a05cc0410d56423c9ce879310d21f2c895861301962a1c2178281049e0c7413289d7060902b6355840d075a4462052c001003e0f6201fc067049200fc00f8001254e00ec887403f80ce007c00083a9007e02b407a80da807f09241ab84bd223d007e0008067007e0e541249103014a007c008806b1abe21a44428bc515ae02e206dc2a90d4a0c7412782490036185c13283050e162d2c1b78371041214940ca850126e616b431e868281730ee454040ad84924462052c2490159007e124801f221d00fe0008067007e3e8c00d8f73014a1aa42228fa70736101c06240a580023ec401fc6130002019c01f910101720294846801b205644ac9568513273a05f2052c067000200fc88b80a5225502e600f910c807f121400080db21f2121406d861300ce000401f80b922321aa495685db222a2aec1e28bc28173006c811403f890a036c000911901b6058c0008067007e004400d902321f201ac998828105fa1aa4156403f80ce036c0b180010022006c01f801f204100fe014801f09c600fc05c90f681b7004408e84df01b6058c5128d5f00d6043208ec0010a5a443c06dc0010036036c0088e2e81b7019c00081630022036c30992ad1cb601ac20340db8a5a006c592814f21ee420c8108041002202e60358191252e18dc88540ad8036) (ReplayFast.packedGroup 6 0x2f3c1a1881104fe02e40079054817704042fc80010176022c0fe91b9051e137c19185d31026235433340bb82021db4347808b0f42008c21782f10b8214d40a380a9a4ea0f44268834d07a5022e34793d100f22d443ba845908e20f42044c06527a101b60038342804704042fc834702be03fc011818080cb04042fc820d040e0b0410b40618002005409f8a25250e20dc1918c3b20a901661918492806f003c13f402b895622e2000c001004e00ac23781ec80570004013802b003e00c401b88528057164c015402d97464612015c02b0002022c0cf802c80ab463c8c490411f9208043ed402d80560004045803722f900ae0168019005a0004302802b048a01b402a8417089215441fe402b80c200b4000801300b2061c0158ea71c463aa475281a3003a0192030c02d0026034202cc02d00b200b40c38001005602a40b68cb70cae007430285b5058900b6016800d006e164c74c402d80c200040658061015200b40c38001005600dc8ea91cf23a63f8c8e881a309c6030a030c0370f0e3a62016c593005a00dc74c403f802a3f8a01bc001004e00fc0448187006200da01fc5930002022c044918900c2164c05480890176061c000802b011618148c7918d032e410414a8117007e234c4ba918a81770054030408980020b3403080150002009c04480310bfa00fc5d183b48113000403080bb01120034752800100c202ec044800d042603460548eaa811318142ae8d93150a4e3c20a842f089a022419f89290892047c1df80f105ca0bec31a82108177000401380d1006200a405d85fd2222445c22e82aa807f02540cc803f0ee6115c3d040bb81760002068c59301521814030802901ae47bc8f8828f198a0b1441780d1119a04c44ba801509ce418a06bc02905de02a43028061042600542da9069047e20bc41a921b021903460808159041a0b02054c0e90001021e05480de80c3164c03081870002009c00f802b010e044404586050752462c8c7918d23121c5c26f8e7f1b7a1ccc0078505056e410405ac295175501860008027003e061c01580870002009c00f8061011639fa015c69b005602d2043c001004e007c088808701ae00040888087004e007c0658e25042638aa043c111010e0004013801f0f0e04c407380d123e247bc0d184e7044103460008027003e1e1c07382131ba6374400790690b6a0342073cea504263aaa06ac28d01a32f3c058c0b91021021e00080870162045406a8fef004e034400f40d581620004013801f0202181404a819902f61a3c01f83bf12921dcc99987a1033610bc4338c0a816b133401a80aa810f00040438027003e02d4065c0cb0aa2173c2e68417087d02d605a835b010d032e30280d4810f032c05a8001004e007c04586050052462c7e48e7f006a46345d1918f010e0a2a065c001004e007c30280e7022200a4065800f25ea2a548344131a3da084c8fb41118002009c00f80e98c0a2e8a065c0010052009c00f86050196039e7f78ba301a1032e97a8ba31d5502d605a87870002009c00f8061011600a473f80cb01af3fbc068c2131fe9032e97a8eaa816b0c2c00040b18002009c00f86050f8d022e354817c8057072c20587588003022c3688001011613040a1938708f200ac75684c102d607c442d80b502b60594955402b8002022c30285e70bde13040a183bf0c62152401d80b1012a1684015854f093246448ff91d7051e0342058c001011613040a183e9270e11e40b58309082603a2045c001011617f4161408b81960004058808b1d59032e00680b0811713040b5801503e2003407380b5083208a404540b586ee216c09882db016902c600083fb098200ec2f0863908424c2406b81690196056c1fb8327124e02c49c0852306ee044406f40cb819600020b4c0010076061c01040d7800213049848639012a1684015854f093213d4000807d0d46061c15b84c1261202542d085e1082e00ec8c880d723ad00ae260802b10b5056e260803b08120a7c1d283a10bda06d494740e9898203a414f85bb07d20c22074c3e5081e0e82073c3fb09820c9c3a392a881af16d400084c126120efc03e85ef01a216ec2a785ab00523fdc8ff8a7320d50346268837f01d1032e63f83e3012a00fc37085ef09824c3c01d868f01ce16ec3fe80ca811f41843ed91ea80f32d442d993d08003164c8f98001032a475c03c81bd0bfa464410991ff20d613841468b7b058a3ab432b81ef03ea36f405b80d70ef23fdc9948201085e088a03cc001032a164c04740018b2647cc000807903be17f419b863908520f7426287630d22075203cc169031603441ee807881a305a40c58079000217f419b863908520efc25084c50ec61a4406883a9159a0fdc07bc00f20d503460c58169000247f48c891d723f22a9416a40018002066404a803f0c0e1a3c22b867d0eee073c0bd400182d2061c0004079a3223fdc03c8f5a8003066404a803f0bfa4b2434780d1099a0f7467980f70b664f441b6800104c21b049c9866281ef1a3c5c78b5101ee00040ad40d18d1e4b242fe823d0d5a03440e6c36d27260b2a0b4c59302d207340efc18b23f206247ad4169866e0efc0e6821f031617f4540816923fa47cc8ff91f903420baa0b4c1cd066e18e4262821f085217f43b1869103aa2a0425091f31fee475c8ff801d02d1075600c886a839b))) (q (ReplayFast.packedGroup 6 0x13946678af9094212e429a817f07262df40858aa308b637342bb80cc80ab04247f8402b804631c43538ba30afa47dc015829d04c607dc83484ef00aa158201bc001013600da02ac691084a1992022c4c3006609f436c80ab07ea2f9a01bc0290bae3f5a015c00701a5008e01685ff004600ac01b8045096245fa022c02300562e8c8cb800122e6061c7408dbd008a464c06e919503260cb2022cba30c0e30a434781bf04aa190a01bc02300564622011c02d004600ac296819e8047008c016c5ff1315008e04b802b0002008c0168225001a005473e81572796028491a81e70a6a2db42028b451b9e38f2016c02b012e008c044818722fa00b407380dc805b462c1e2918d27da2aec26884df2082463c1e982a101d1008e2ff80970056008c01b8157008a3f1c79582010082001c73e802d01de003c81f40458bfe055c0c380450d364a7c06e4045808a3f347e783c517464fb426f8fd0808b01045d18045078a015402e8f332342137c025405d95764fb426f800f208d015674283c527da137c7434045a3363cc48ce84ab000e0a0a01bc02b012e008c0c3917d231600dc3ac80dd0336011201bd18b078a00048c68abb27da410426f8e7f006e463a011c5ff012e00ac02a81570f8e008c0958fc7230a08043ed903f001e39f2011c05d0bfe1f1c0808023011706fc038c6dd12920982011c5ff020200040c381e70c0e1a3c96480c327a21e840fe802301760d4c2178439247e2db43c940558056025c0808187011602ec038918d019612ac46d8054815309f4117821a812f025c01580010bfe262c2969170812f00ac00080e7012e17fc4c5916f22f245c426f8225002a45dc81e8295144a031c94388d3031e25d40fe93b322e9025e01580e70002061c2ff898b22de45e426f8e7b1b7a025c06e91750e6645dc38b800f207a0adc28280b4812f00047e282b1001e4a1c5fe903c80db09bc0b8402b805614b4015801300da000404b80131d1a08ec1aa80191d560a1411b409784c638da03fc041007a3b0a039c041007a3b32036c01d0055011635080d0805700040158045235201cc04b4045830e02a407380dd005617fc000804500fe01842ff80cf20be0a3c71a8025001a3b8c7bd803d00d901fe8d591ad235e412c14784e300fd0116073802b016e01142ff801502ae003c750828f25de38840368e06816f00040b04073820a098c0038f4880c341641318105000e3d1a01bc5ff1b7a037c0608279055e0b040db80b6805717fc054818701ce0374015803700c20f1406a8073058a4bbc0fb80e1021a0444273838503ba204a088cee709ba01b420292351efd04367b080f120dd038683191f1101647ba06ac5ff006e01841e280d5002a055c070800f1c16389400393fd072e2042070c00f1d6503560078ea480c347b40ab84af021900de11a8001030e47048de91bf051e1c5c7478dbd0e66003c28282b7244e413a015c0a901ce061c06e85ff00c200dc01583c527e60354067907902ae0a5c08b40d5832e4fb48fd402b81aa033c83a802b20e500de0c380a901ba17fc07093f30222055c26c8001006e045e25583c501db03b445241118bfe4fcc09740e18bfe035402c800f1d7103568fa802b23ed018605480e7030e03742ff80010222045c030815701c201646cd8d991fbe035482a40e181c209440988b93105e353a098c0010dcd03862ff8061030e03740008183001e08cc2ca816f05be06ac54280b300b20c042178fdf04fe04cc0704117a3720a3c19188d506d104462ff8001238e46d4191848080ff0c8c03f410da0da03c47ae40e98d4217fc07480d081ff41947aa80f1800e0412076c42f124503a60cd818105820abc060c6a10181039e2ff8ba281bf17fc0c281f506ba36f407582c1015e02cc680814d055e161c18084ce81bb17fc34d875904fa1d7c0179363098e06ec12e40c18c1e030206bc00700f503461e2860f0eda034414083d30e16134438a8cdb171503460c684951012134444e8154817300f40038002815302a402ec69b0eb209f43af805d26c502a604480a90c0e04042fc818701a24b0c2f8868f02ae030c9e8802301760d4c21c80b921723f9497a91dc817317e400080b9019e035c06e8ecf1f22001c69140dd851e0ce497a806d1df1035e2fc814b001e3a8205ccfd5235e4bd485540a9811202a405c8607020217e40c380d1258617c4347815701861e849e8842f03fa008c05d923f06a620bc06b828f198a29a41df84390dba06fc72640d79ec2001c0828eb3001e41ba068c1010002061c065808b01762e3c178873504c205740df847307e1032e2fc8ba28153022405c8607020217e40c380a9258617c4347815701861e849e8842f087a112c0fe836d004602ec91f85d306a621f446184390196401c7b5804105d1032e08084ab091a14d43a687530ec20cbc35f80dd04a2504c95980ed1a0102a608081870d1e022c0fe8023015202ec5c7842f05e21cd413081bf0ba63aaa05dc5f90582210c10740a9a6fa170421785350ffa02a205cc0010172022430385f91fb246cc96191c125ea42bc54280db037e3a3a05cc0b9011304042fc80890eea0b040c081850372255a05cc607020217e405d92c30be21a3c0ab80c30cfe1e842178205000202e4146871081871dd439d82c10cc502e60008fdf00823d0c6cc8d9b0bf2) (q (ReplayFast.packedGroup 6 0x2c6817800f1cd502be362801e815b4bb438e9220815700240d0834f100e4a1c1d5817481374b2475d408f89be4ed41538087977e21f41df842f119a188a041c00d003d01fe5d9869f015901b69e791cc80cb2e8c75c40598e7a1a0a02bc4ff082e015a022c0410fb900fe0068eda806f2e249074025882e281c05684ff074e0fdc1cf876280474b2422793cb27661e840fe85a90a221bc407d4021882e090200cc44f05f1002e005830f0031007630180208033007400c80230002002c01d91b0803317fc000801d0032008c8bd4019803a00fc00c801d001a008c0008fe10002008c005933f05c200044b8820b0ab2003c217844b0836415c25c828d04020b2424c401d8bfe0074011919102ae0074005803b0046461c012800d0031009600e8045001600dc00c8dbd00464cfc045919f078a00948248fd32152048c8d2402180420192022c01d00464644005801d0076008c8c3800b008a00646de801d00463cdc4b883bd0416022c003842f080a4aec8cf401d80b2008c012801c80b3006402c80231eb6001c08280f680cb130c13e87590d3a08bc07980b280b317fc02c406192c20de202cc15700b20064005803b0046003c83080f11ea101660ab800b008a009400c800d00b2018400580450046019408280071db63dbc7b48f6d09ce068a032c00b004641dc1e28f8720fa080414792f514d2350480c4061803236f40454059a67e002a022c64b0ab200da012c00f003301642ff8019004a008c00ec26302ae41aa00cc025003a008c756800b004638fc14682c5089e48d49e5897108220cac32b8309003202f425c82c1093608342ba403797f6192c01b81f50b01009600a801d8bfe0164005801d0046395471692f5267e3b0200ec00b0046061c00e80608043130c13e88470065007601d855900424e041a4855909ea0e7424c8321023e04641a28086803309d40b781828017009401180012386009400c826f00460004022801d02a2003c00585ff2396415c8e491cd0306066c9d0401d804a007202ec0011d2d009602e852d004a0064011806d02a2003c03f907123be01949048193240501fe022801880db008c0128eb480cb002c903402580ba14b4012404584de17fc0b8402580320174012800d04de061c03285ff02ae060c119816f05be0b4c057824702264f2a012c01900160174011802502a2003c02291e91fda12ac10085ff00da023a022c00b04de008c02284ab0bfe01b40c1819b00fe2044605818d1f0e0a54805407f904e220c90980891a2a41f2022d07b20124834270804102ae012c7b64025830e00840118ea300322fbc0118001030e01142ff8024808b008c96a819b1c5a3b04605928705610096005826f030608cc1b7837705be0b4c14d8305035602bc059810f0601006600c80450032020c03f801900ba008c0079071020a001c0128f628107008c8cc407f8032008c75a40198046000400c917b003a003c0118001001a0bfc04191b0803b00040118e9680330074301805d0046006402c800f001a14b45c480251e6e41247e991a5230e001c09a405980463a2200cc01d0eb2066c02e8023019e0064007800d004a3bbc06b8f868033017400e827d01360d7406787590336008c0c3852700f602ac03f801920fa180c02c8629007a3b8a03fc07f04cd02ae5fd875904fa180c34c93970d6208bc30a80ab04ba132c36a8021067e197c1ff409b803a09f41ae80150eb2066c301802300020a1c03d8edb171200f4314900a803b01740118001003a0bfc0ab917b2362026c82b8105050e0034041d057051a368c6cf8fe10162020a04dc0230002025e0078e968107415c54c8fe0803b0174011801d001a020c8d18fd3004a14b40208f37230e001c007904926562b5a041c05d001a008c067800f06223e1c83d85ff004a14b40208eef01064184003885d1172179408b907d011203e415d4089886e4182041c2931abd007602e80231d12008c00080cf1c7e3afc0ab8287003a3aec08b852d1d45007606785f9003a384c0a48ea3007a0a1496480f91d81019603293b280bb0174005805d17f607dc02e8759033600fc0118f5b2322001c01e8bf300f641ac00a8ff680bb17fc02e836100ba008c072835d03ee46440c3826320d6339c6ce868f034d01762ff802323e6008c7ad803f00ba01b4003803d0106008c8fe906b032247fa041c00f00c3008c756405d8046464401f80231eb6008c0038105035241aa028c001237501160118001238500fe0008023237500ae01e84dc8047008c1b98023061e17fc015403789862782015c023007600ac8be8023007631c40c386a71746011401591d123a6475474c80371afe003426881a31fc500de0158023007600045d191a723aa00a497a803f00c100ae0c380230d4e31c45d18045005600dc6388ba3231a463c8c5819304d100de015800122e100ae015802318e22e8c0c386a7008a35fc01b84d100a20a3c138802318e204240118c710d4e2e8c0c380451afe00dc028828f09a2020c7f880ff0402204c00783d480a335fc2689259094247dc028829d01060034755403789a200048da91b723723a340d1800d1fad00ae5d1803705ce061c01186a718e22e8c022802905de00ac1478cc525ea49e44178835105a07fc90d92170fca215444f84d7245a066c0c1825100aa0f145c5838509a2) (ReplayFast.packedGroup 6 0x1de00a82cd007100160028f1c809318443098049228900e63088613229e011c309860f002a01dc20b9235006a007c01c84df0c2217ac04a8b7707460e9c5038025077e128421f85350912003c43e921b012100e60718f251f82001401c828880ef184c8ac403580ee00d204bc44b0aa6100a048c091076100d602380970c1e184c8ab84df0c0e454c05180150bde17ac0be803522624554054887d119a25d4148834a815305f489893b509420e941df880b0695028e3098e6f002a011c04b86130c1e17ac02b8e7680c7105c27f8a07036615143b0806307f9025e3088613228a01de0108014806b00d409340478c26011c8a880498b260052023c001002b025c0058015017a011c00a80970c22183c05180770092009c0d080992376299c8bd80a90bde02b2054c61100ee002c09b8e9706c6003c0638fe10276415a051c00b2202009c8e640778016030a024c015012e002c05490f8808f005404b800b0c0e030200ac0970c0e005405180272406183c3088097002a012405180470342009c03b83c50ba205cc0bb4047804e477c0138f63078a068419e8397100a4b3402392fc8147025c005801f001a005404b800b1cc10126005800901060f2a00ac0970016183c02480150012020c73340158092025c30780150016445c0058031225500560518049012e00543078607004e087490783c501da12841cb8805115a033a051c049012e002c308860f221a009c8f54049812e18443038049014502be00480ae8147029400480270bde028c0d08099042a02b48c340a580160292024c0970016005430886070c26137c06483c512962dc442f8865094248e444e92310dc6033c06a82511a9e012206ac00b08a21c54376828f0091033e48481a104a218ac38a84508193025c30385ef0192002c01380312225032600591f9224a00242498d5f1d7600340eb40b3851e124c97780028153025c00580312205028e0059109004e479204bc0970146183c30980a90c0e00548a084df2272450c01784a1276a2efc442842f259a2a14848939901ba058a054c097014602cc06480150c1e181c30985ef0bd6033c8b280d5000e002479280a921c503561e282b501d9033e26f815301aa035c44280ce81af181c30993991abe1b0c0508fbc81ab181c30985ef0bd6001c0048f210152437a067c2b50915032630786070c2645b48b380cf000e03244aa8f26819f181c3099167078a183c8b684df14860324020853527963f0a059c61322b2028c04b80150c1e181c309915722a6137c05980dd21b502ce1e282b52525028e00a86110c26028c35d914f016615748a240b38c22184c8a79145150a19dc36440a38086025c3088613226e00548a79145014614d49e486c91e3619ac00380d88147184c30886af0c0e183c8a2914f0166128473682251f6e033c17780a3225d033e246887f0fc2338c45d40c989be49cc4a540978c2644ec04b80cf000e002406440cf8c26005489d80970c22451c303915b078a033c7dd822522c1033e6af885d07320ad48b040978c26454200ac613002a025c8a88613002a025c89d915d0c2618448a3860722b6183c8af85eb1ce203368b083c5001e40d440591331316053c006801f0462425a064c10702ae3c7a04bc613002a025c064913f0c26183c8a08607227a44e426f80cd212202c406388d3228625d40a78440819b184c735860f2282181c89e91391aa217ac02180cd1f6a033c29a85390a6e450c068882f0f26034c89693c91316058a069c2ef1afa003c81740d189be486c4668d051a2a37a44ba843107922e0a067c0430e2e137c6a8848f24ee4cb443e887f085e10cc2189143243623343f092cd1a2a3c640b183c913162e14896812514450336309800d1cd5032e79082c71e49032630386130192458c1e280cb0c1e184c8b484df148600f402091551e460d8c7df40cb800e002479190e102ae4552064c60f0c0e184c25580c922ca4ed443e88852436454c739800d1f7a34146af842f000e4ef2064c60f0c260f1455d82c72072003c73b40978c26181c00a86110c1e17ac89b9149229a452c255914f012e43644c5912f155623948184097a29645340048e6d001a3edc020819111750056308800b002a025c061d0f7004e46c204bc0150016025c87f80272395025e00a86070016025c060d0fd004e472204bc0150016025c064801e812f00543078027239a009c00a81eb012e415a05ed0fb004e470a00ac0150016184405e910b004e47a205ec00b0c1e181c05e91290062445205ec055078a009c0d092110f1641ec0078ebe80ab002c89080272419005602a80bd0956005400481a101820f145548455064a215a060c6110c1e068401391eb27423a8c0079060802b002c308801f0d8a002c00f860f078a4fb455d84df002a40aa05ec00b00aa183c05e80c11cc2002c1e5802703423a9490483c51ac60e5c45640c1878a002c06091f122221c5c0f58009034218ac83184b5115a03ac128885505b1030600580312412002c006801f034200241e28d63115e201c9438312817b002c308910700ef009c8ef40558016181c02a911b004e480a02ac6070c1e18440058055003e00347314055804e4794013920f0012137c02a80090cb6072202ac4df052a01dc32d80548177003c81a40b7801e40da05ac02f22a902ce8a5802f229d)))) (q (q (ReplayFast.packedGroup 6 0x19f2017cea707aa0b1c15382b51d5100a607a801107123ab200ec01d22b239bc014802f1cde00148a891590066013c8ac86a1255e44e402480330916004c43e84fd2289013e8a880050d424abc89c80490eda39bc8a980130f424fd48a24049894212ac05a4033a2b21a84957913909a20f4c140876d002645142709033045a44c45d18d870bfe17cc25590db22a62ea412b8bcc805f45448ab802f09be0122017d15722a2001401985fb07760b8c017875f2272451425082a7077e0f148a9868f0ce61b740ae93a503ca066c0df872f0b06013c86d8623034a4bf2024c013228900ce007915522ae45448198033002601648a2913915ae2aec255808680674544819915522ae00148a987170066004c89882b7228a14141488331058e2eac86d91391b921cc2019c7170d524abc89c81db028900a68ac86a7005201f489c4029a2b201241738057005202148ab4029a2b2012401d91450d4e4b24014803309ce0d2a019c03b228a454c1e283b1001e21a481993990012436c35a85ff0c6200cc8aa40578076451435392c922a60f14268805722ae018c2a684f50ee616b43a88a1120660b941c28a43226200244c590da80c7015c01d86a72592454c007915709a245141e2850717161484521804b10be00bc0048f1d113a455486d92b11ac5015e268803b228a183c0538565085e191486d40498d4e4b248a9803b228a49646bf84a10a42235c89c83c50092003c283860f014e159421790db00122292024cd7f0ab61a9c96491530076451427a84f30ee640cc8ab86c90ea2455417e8033901644c200ec01d0092015c01983731ce100ce01980632122070484b406386e6045489d40338a5a00cc84990970d4e155c96493c921323bcc00389aa806714b41b980970aba2a146c9814f1b6600148a38349085e101478f84532582456c5bc83ed0065015e2968e7922c2453c84f81c112e215642a3820b012e213c8a18383085e113c20280912576459c34781fb07da190429584988093007402480570b26450a02bc01d0092015c73581151c85015e296801d009201cc02b8db300c501ce89b81152125015e00e804900ae00740248063014204545428073085e1e8c0584057890a001402b80638b26424202bc453022a2a140a7800f02c644fc217912d205e1594094817922810126024838d090a0014296806300ae001c0b18f1b1e4e020451885651b7a3c8c04580ca80c74b349e4800f085e14d40318db3212635348074063a29e353481d405780c63c9c01e852d229e015c23e85fb171245b202bc52d229e45ac02b83871f85018e24280050a5a114c0319093229602843808fb680c71214002845300c60e1c050909a80c7015c7648f8b007a2a1421787a30d11015e6af8701040602da024c38d090a001473c8e4308a602846d98e751c360acc380401d803a015c1c68063009209dc0ab82a48093007402b8063090a001473c84531cea12ac2968e6d00860e1c70d939d04a622141e293b51ce617cc02440638a5a018c8a7800d01223f0c9ce800f040640ea031c485000a114c0318077000e003c56a82030f1240da03bc063090a0014229804300ee027c0068094813f4b349e4800f085e14d43d18d370dd5025679187011d9101de004800d003e003c2ff815713c64ab40818f1680c7121400284530a5a452c0068fb700c63c6c0ab80af0e01018e296800d1f6e1214002845308ce452a02bc01d090a001429680630bf6114c5c49143229e015c8b64063803a164c735800d0a5a44dc89f8e6b00863ed403b85ed0bfe17cc89e80632282025486b8f1902c62d243ec8251225a046c125902f050210b2031cd511aaa018c0b18095a59a4f2452f80b080c7137c9ce8a4311264cb49b488d500c501de296913722862e8c8a084df090a0014956912d1f6a35446aa80d3105e20d441b921b119a220c15883b10766123c9da913d00c70f1c21985370801007600e806306360dcc8a14063a27645841bd8e70803b018c00e800522c239c4006807722b602543549315020e08c48ad4095a2c2114c8ae91331f06007c2ff8565019a457a03bc00508a619a45bc913322be0bbc01983bf070a02ea019c6dd02ba13c40df81c30a5614ca00ec3731cf2003403b933f22da00748b392c90d5644d401980918012001c00f81571e4d00ce177804305a2025200ec077267e0f148b68043012245ac00e803321ca13440048a4281230f14048801f0c6244d44058095801e40ea048c3c5008600243ec8359226901de02185ed0bfe17cc872916700120f1404f85ff21ca003442e8009273a3f0a031c52d229e0dcc8a3405999e60fac0ae852b09e101265d18e76808f068475d403980023f8201ac0270012017200ac00120ad001600a8001006a0054002801f125e00d4002861321b500160248039006a011c00a86070c2617bc2f58077012a024426f805922a6455473787170ae6018c21480051e3a028c29a80a9261211242aa81d1005102a629a83bf143a0472051c0a3074a0efc2d087730e921d443a982e5015202fc89840a985fa1754197888915de0ae2051c4a108921dcc3a487530d7204844634063802a17ac3098047009200e401a80591cde0e9c1d184a1077e04b202cc0950c22181c2f785eb01c6105c03184ff140e0fdc21f8333073e059c1eb80588123183c309859322ad) (q (ReplayFast.packedGroup 5 0x86004802109560e1c022800324d21bac442885d119215a457885e5079a143c2c88465004a32bc43740258f1e1ecc3cf8825100a07a45a48af700b6096c12c819d112a214417681ff03c5008629691e91eda02e40c483b9241a2a0415892108037002c041801b000a00940109198804b4b242f980090a5a003401091871fa6357c02082b101f24692010c00d0012041400b8257001e3e1c83d8285272e41f200dc52d0012006c8cc9187233e4f9c00790488037002408280050036008401f81890389008603d828503423da49078b49272e095c02a401b8a5a0d8c966800f1f0e4184217808902810046003800b1cd23ad4002803500223a2402e801b003b3aec023818900f6384c1b18e2c8037002c73480350a5a3a8c00b82571d7e4e5c0598ec0802f0c7c02f40118a5a3a8c0028eb508d23afc008809b1d761a9403f8ec11d2e12ac0474011801639a401a8eb5022e164c74b4007803a03d40148021005214b400e8011000e3a8c00e85ff0052055c0088007002e01147098e971c5a0a1c00d8ebf0a524c0c75a8ec109be357c02582b11d75006e0148157000e00742ff8011050e005c7168e970d5e006c99f87011d69006e0148157000e00742ff8011050e005c7168e13008a027429680c5004a1ab400d8ebb036200ca00dce971d12186c1e283f30036395418382ef2632254c26e924b104a01d4029401b92e20f6c1054007805214b400e85ff0022184c0128435005e28c40038e7b1d0208647428e7d058e3a0a003c01d00520e242ff81570022184c518852d086a00b47508e071d3e3a6c745803d000e064400d8e34805b00740148389005e17fc0088613146210d400b802d1d1e3a447498e9518b2387c0248e4705de013441788352436220c6828433276a12a4068404d9afa04f2024ca85085e006c54f8e32805b184c518802f0bfe10d40ab801100d600b47578e0d00ca3adc26f803d075d00b62ff8157002201ac3098a31071210d41e28049005a3ac4405898880933acc7088ebd155200f43c8402d878a0b1c26f8e0f007a290a012c049005a17fc014801d009a06b430980c508d2004429680710d56009475d8ec11d7e3a8c75a82c71d2d009629685ff0049012601685ff005200740268157036206bc06286ab005200743098469002e006c1ad80451d823afc71f8eb51d2e0a1c0c8402f928a1a840244029803a004400e80291d5a03d47558049005e11da024c94503621a6c019c2611bb201c2017c61300de3a9426f85ff1d4e00bc74683bb1d522dec21092b90066066c439865706ca0b02019c71709be0bac1df9309094211242458bbf0ee621f421788a1124a) (ReplayFast.packedGroup 4 0x4003805d00160704881800508760d8c966841f001e00e4030842f0416005410091cd048642d2002c1c10016440c00291cd267e0ef435185f3216a472402187d9034202b48bd40058382002c8818005239217cc63686ab22f6095c0494005807646c4005910303d60f82001c001000e3ab4028803b23ae002c88c8009000647f49e785630d3a47fc30391f90342026405592ed051e4642001c00b2232002401d91d70036000c00291f9115e2174434800903420f141c88d63267e47fa002c05f04ae4b2435591908003001c0088ead000a000400991d68003002c88c80012376002400d80030f3e1e4c42e8805102200848fc81a106fa074c97e40218012061c2f9868f001a3fdc100807b247e066c21780670271006e020800d1fed0046003800b0022006c01085932205008600d8001004214b47f091c32362008c96693c9085e14d46a683e08047010421d8f451abe06248e485f325920ac407c91cc80430d8c2c9843b1e8a062401e91c90f3e2044011401b8016020c00d80090a5a0014234802106c64b349e4800f085e14d4012802900823e1c6a68fec8053000c37587890622080c8f44025885e14b48ef8fff00f60104383819b01b6480a010c01b000a11a400480211ec6062401e92030f3e00341798811001e3ffc9048bfd20e1))) (q (ReplayFast.packedGroup 3 0x31b42d786ab234640241429210801b004400a8517001a3aea008c03b0016005a002c003000200ec003800b000a00440098017803e02941b19235002a3c54202802b2249004e00486af0076002c0c380130be631b499f86ab002a005c17c842f003201040f081d9038e3f4a00cc6070d1e17cc004879300be095c7e99187040248fa00bc0150d1e17cc2a580792792073200ac5f3267e4f2c2a580188027002428b800d200a0804020879f0f2620443db8bcf0502004c5a4921d1ed20794966841f00d210bc046401384a2095c480919e802300140018001000e002c7348035003a17cc63686ab1d12095c00b40058006) (q (ReplayFast.packedGroup 2 0x2c0188e5f004e002c0414001800e002c0008003000a002400781c1001a440a007ce9701fa3afa006c1c12396158c03686070a8e472485a81891e8a0d8c966800f1fc210bc82b8201048500260038001000600440048005001a145c1dc8013200a3aec906803700821e7c4088bfd001e41da009d33f0c0e) (ReplayFast.packedGroup 0 0x38001004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40408 : (runProg 6 (evenMask 217) (s40408,get4 s40408 0) p40408).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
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
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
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
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 36] [15] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [63] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 58] [15] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 58] [63] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 60] [15] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [63] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [63] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [63] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 51] [63] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 57] [63] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 58] [15] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 58] [63] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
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
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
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
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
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
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h21 h50 h51 h53 h57 h67 h74 h85 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u10 := (R u74 Z459 74)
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
  have good : Claims4 f s40408 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3489,Z7160,(R u1 Z4 1)⟩,⟨(R u21 Z1160 21),Z5087,Z7821,(R u21 Z1160 21)⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z5819,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,⟨(R u113 Z2556 113),(R Z6718 u4 4),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z322 u3 3),Z3703,Z7401,(R Z322 u3 3)⟩,⟨Z1360,Z5229,Z1360,Z1360⟩,⟨(R u112 Z2074 112),Z6038,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u119 (R Z2836 u117 117) 119),(R Z6832 u4 4),(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨Z633,Z3886,Z7529,Z633⟩,⟨(R Z1514 u85 85),Z5372,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2237,Z6268,Z2237,Z2237⟩,⟨Z3035,Z6944,Z3035,Z3035⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4912,Z7699,(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1653 96),Z5642,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2378 112),(R Z6530 u61 61),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7062,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z3521,Z7311,(R u67 Z139 67)⟩,⟨(R u32 Z1219 32),Z5137,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u118 Z1962 118),Z5852,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2647,(R Z6739 u4 4),Z2647,Z2647⟩⟩,⟨⟨Z403,Z3761,Z7435,Z403⟩,⟨Z1396,Z5262,Z1396,Z1396⟩,⟨Z2136,Z6078,Z2136,Z2136⟩,⟨(R u113 Z2930 113),(R Z6854 u4 4),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z671,Z4762,Z7554,Z671⟩,⟨(R u96 Z1548 96),Z5402,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2269 112),Z6314,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3074,Z6965,Z3074,Z3074⟩⟩,⟨⟨Z993,Z4957,Z7730,Z993⟩,⟨(R (R Z1760 u66 66) u97 97),Z5687,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u48 Z2410 48),(R Z6566 u61 61),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3327,Z7084,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3579,(R Z7345 u37 37),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1281,Z5160,Z1281,Z1281⟩,⟨(R u119 Z2009 119),(R Z5951 u61 61),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2675,(R Z6779 u4 4),Z2675,Z2675⟩⟩,⟨⟨Z531,Z3842,(R Z7461 u37 37),Z531⟩,⟨(R u32 Z1419 32),Z5291,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u74 Z2171 74),Z6116,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2973,(R (R Z6883 u4 4) u61 61),Z2973,Z2973⟩⟩,⟨⟨Z741,Z4803,Z7595,Z741⟩,⟨(R u32 Z1581 32),Z5505,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2327,Z6366,Z2327,Z2327⟩,⟨Z3141,Z6998,Z3141,Z3141⟩⟩,⟨⟨Z1034,Z5032,Z7752,Z1034⟩,⟨Z1819,Z5720,Z1819,Z1819⟩,⟨(R u48 Z2462 48),(R Z6604 u37 37),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3393,Z7105,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z289,Z3644,(R Z7369 u61 61),Z289⟩,⟨(R Z1330 u10 10),Z5185,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 Z2038 48),(R Z5996 u4 4),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u118 (R Z2781 u117 117) 118),(R Z6799 u4 4),(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨Z565,Z3863,Z7498,Z565⟩,⟨(R u96 Z1457 96),Z5311,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2204,Z6160,Z2204,Z2204⟩,⟨Z3005,Z6922,Z3005,Z3005⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4867,(R Z7617 u61 61),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1633 32),Z5570,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2343,Z6422,Z2343,Z2343⟩,⟨(R u118 Z3192 118),Z7020,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R u53 (R u21 Z1062 21) 53),Z5064,Z7784,(R u53 (R u21 Z1062 21) 53)⟩,⟨Z1854,Z5772,Z1854,Z1854⟩,⟨(R u112 Z2482 112),Z6647,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3445,(R Z7136 u61 61),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3498,(R Z7171 u61 61),(R u1 Z45 1)⟩,⟨(R u119 Z1192 119),Z5097,(R Z7832 u61 61),(R u119 Z1192 119)⟩,⟨Z1942,Z5834,Z1942,Z1942⟩,⟨(R u113 Z2603 113),(R (R Z6723 u4 4) u37 37),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u67 Z344 67),Z3708,Z7405,(R u67 Z344 67)⟩,⟨Z1371,Z5247,Z1371,Z1371⟩,⟨(R (R Z2105 u9 9) u33 33),Z6050,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R (R Z2864 u54 54) u55 55),(R (R Z6838 u4 4) u61 61),(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨(R Z640 u9 9),Z4739,Z7533,(R Z640 u9 9)⟩,⟨(R Z1518 u85 85),Z5378,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2241,Z6284,Z2241,Z2241⟩,⟨Z3046,Z6950,Z3046,Z3046⟩⟩,⟨⟨Z941,Z4921,(R Z7705 u37 37),Z941⟩,⟨(R u96 Z1657 96),Z5658,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2388 112),(R Z6537 u37 37),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7068,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨(R u67 Z175 67),Z3536,Z7317,(R u67 Z175 67)⟩,⟨(R u96 Z1236 96),Z5143,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u118 Z1969 118),Z5861,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6745 u4 4),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R u74 Z498 74),Z3793,(R Z7443 u61 61),(R u74 Z498 74)⟩,⟨Z1401,Z5266,Z1401,Z1401⟩,⟨Z2142,Z6093,Z2142,Z2142⟩,⟨(R u113 Z2937 113),(R (R Z6860 u4 4) u37 37),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z697 u10 10),Z4772,(R Z7565 u61 61),(R Z697 u10 10)⟩,⟨(R u96 Z1558 96),Z5407,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2279 112),Z6322,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3080,Z6982,Z3080,Z3080⟩⟩,⟨⟨(R Z1015 u4 4),Z5000,Z7734,(R Z1015 u4 4)⟩,⟨Z1765,Z5694,Z1765,Z1765⟩,⟨(R u112 Z2430 112),(R Z6572 u37 37),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3333,Z7088,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z258,Z3615,(R Z7352 u61 61),Z258⟩,⟨(R Z1302 u81 81),Z5168,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2016,(R Z5960 u4 4),Z2016,Z2016⟩,⟨Z2679,(R Z6784 u4 4),Z2679,Z2679⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3849,(R (R Z7467 u37 37) u61 61),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1426 32),Z5296,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u74 Z2180 74),Z6130,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z2985,Z6888,Z2985,Z2985⟩⟩,⟨⟨Z749,Z4820,Z7599,Z749⟩,⟨(R u96 Z1601 96),Z5526,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2331,Z6374,Z2331,Z2331⟩,⟨(R Z3152 u117 117),Z7002,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z1038,Z5041,(R Z7758 u61 61),Z1038⟩,⟨Z1826,Z5743,Z1826,Z1826⟩,⟨(R u48 Z2469 48),(R Z6608 u37 37),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3399,(R Z7120 u37 37),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3651,(R Z7375 u37 37),(R (R Z296 u66 66) u69 69)⟩,⟨Z1337,Z5191,Z1337,Z1337⟩,⟨(R u48 Z2045 48),(R (R Z6000 u4 4) u37 37),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u118 (R Z2785 u117 117) 118),(R (R Z6805 u4 4) u61 61),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨(R (R Z591 u4 4) u10 10),Z3874,Z7513,(R (R Z591 u4 4) u10 10)⟩,⟨(R u21 Z1474 21),Z5336,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2212,Z6234,Z2212,Z2212⟩,⟨(R (R Z3020 u51 51) u57 57),Z6926,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4885,Z7630,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1640 32),Z5575,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2350 48),Z6444,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R (R Z3235 u55 55) u61 61),(R Z7026 u61 61),(R (R Z3235 u55 55) u61 61),(R (R Z3235 u55 55) u61 61)⟩⟩,⟨⟨(R u21 Z1101 21),Z5068,(R Z7795 u61 61),(R u21 Z1101 21)⟩,⟨Z1859,Z5777,Z1859,Z1859⟩,⟨(R u112 Z2487 112),Z6664,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3451,Z7142,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z117 65) 67),Z3505,Z7297,(R u67 (R u65 Z117 65) 67)⟩,⟨Z1201,Z5110,(R Z7852 u61 61),Z1201⟩,⟨(R u118 Z1953 118),Z5840,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u119 (R u113 Z2613 113) 119),(R Z6729 u4 4),(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨Z357,Z3719,Z7413,Z357⟩,⟨Z1376,Z5251,Z1376,Z1376⟩,⟨Z2110,Z6066,Z2110,Z2110⟩,⟨(R u119 (R u118 Z2869 118) 119),(R Z6842 u4 4),(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩⟩,⟨⟨Z648,Z4745,(R Z7539 u37 37),Z648⟩,⟨(R u32 Z1523 32),Z5389,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2248 48),Z6294,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3050,Z6956,Z3050,Z3050⟩⟩,⟨⟨Z967,Z4929,(R (R Z7711 u37 37) u61 61),Z967⟩,⟨Z1727,Z5666,Z1727,Z1727⟩,⟨(R u48 Z2402 48),Z6542,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3318,Z7073,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z185,Z3557,Z7323,Z185⟩,⟨(R u96 Z1245 96),Z5147,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z1984,Z5870,Z1984,Z1984⟩,⟨Z2663,(R Z6766 u4 4),Z2663,Z2663⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3823,Z7447,(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨Z1407,Z5271,Z1407,Z1407⟩,⟨(R Z2159 u10 10),(R Z6098 u61 61),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2958,(R Z6866 u4 4),Z2958,Z2958⟩⟩,⟨⟨Z721,Z4777,(R Z7580 u37 37),Z721⟩,⟨Z1572,Z5417,Z1572,Z1572⟩,⟨(R u112 Z2286 112),Z6338,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3099,Z6986,Z3099,Z3099⟩⟩,⟨⟨Z1019,Z5014,(R Z7740 u61 61),Z1019⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5701,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2434 112),Z6576,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3341,(R Z7094 u61 61),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z262,Z3619,Z7356,Z262⟩,⟨Z1307,Z5174,Z1307,Z1307⟩,⟨(R u119 Z2020 119),(R Z5974 u4 4),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u118 Z2773 118),(R Z6790 u4 4),(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨(R u67 Z546 67),Z3855,Z7486,(R u67 Z546 67)⟩,⟨(R u96 Z1440 96),Z5301,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2189,(R Z6137 u37 37),Z2189,Z2189⟩,⟨Z2991,(R Z6893 u37 37),Z2991,Z2991⟩⟩,⟨⟨Z771,Z4848,(R Z7605 u37 37),Z771⟩,⟨(R u96 Z1605 96),Z5543,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2335,Z6409,Z2335,Z2335⟩,⟨(R Z3157 u117 117),(R Z7008 u61 61),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R u21 Z1044 21),Z5053,(R Z7770 u37 37),(R u21 Z1044 21)⟩,⟨(R Z1843 u4 4),Z5749,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u112 Z2474 112),(R Z6621 u37 37),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3430,Z7126,Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z308,Z3675,(R Z7382 u61 61),Z308⟩,⟨Z1342,Z5201,Z1342,Z1342⟩,⟨(R u112 Z2058 112),(R Z6008 u4 4),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u119 Z2821 119),(R Z6811 u4 4),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R u74 Z607 74),Z3878,Z7519,(R u74 Z607 74)⟩,⟨(R Z1489 u61 61),Z5353,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨Z2223,Z6250,Z2223,Z2223⟩,⟨Z3026,Z6932,Z3026,Z3026⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4900,(R Z7689 u37 37),(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1645 96),Z5583,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2360 48),Z6498,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3250,Z7053,Z3250,Z3250⟩⟩,⟨⟨(R u118 Z1137 118),Z5072,(R Z7801 u37 37),(R u118 Z1137 118)⟩,⟨Z1866,Z5786,Z1866,Z1866⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),Z6704,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,⟨Z3456,(R Z7146 u37 37),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z3512,(R Z7306 u61 61),(R u67 (R u65 Z127 65) 67)⟩,⟨(R u32 Z1212 32),Z5131,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1957,Z5847,Z1957,Z1957⟩,⟨(R u113 Z2617 113),(R Z6734 u4 4),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z380,Z3756,Z7417,Z380⟩,⟨Z1388,Z5258,Z1388,Z1388⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6071 u37 37),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u113 Z2921 113),(R (R Z6848 u4 4) u37 37),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4756,(R (R Z7545 u37 37) u61 61),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1534 32),Z5396,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2255 48),Z6307,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3055,Z6961,Z3055,Z3055⟩⟩,⟨⟨(R Z984 u81 81),Z4935,(R Z7717 u61 61),(R Z984 u81 81)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5671,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2406 48),Z6561,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3323,Z7079,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3564,Z7330,(R u1 Z195 1)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5151,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R Z2002 u55 55),(R Z5923 u37 37),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2670,(R Z6772 u4 4),Z2670,Z2670⟩⟩,⟨⟨Z512,Z3829,Z7454,Z512⟩,⟨Z1411,Z5279,Z1411,Z1411⟩,⟨(R u74 Z2166 74),Z6110,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6872 u4 4),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z737,Z4789,(R Z7589 u37 37),Z737⟩,⟨(R u32 Z1576 32),Z5464,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2308,(R Z6346 u61 61),Z2308,Z2308⟩,⟨Z3104,Z6992,Z3104,Z3104⟩⟩,⟨⟨Z1028,Z5023,(R Z7746 u37 37),Z1028⟩,⟨(R u67 Z1800 67),Z5706,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨(R u48 Z2456 48),Z6596,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3385,(R Z7099 u37 37),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z267,Z3637,(R Z7362 u37 37),Z267⟩,⟨Z1322,Z5181,Z1322,Z1322⟩,⟨Z2025,(R Z5989 u4 4),Z2025,Z2025⟩,⟨(R u118 Z2777 118),(R Z6795 u4 4),(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R u67 Z556 67),Z3859,Z7492,(R u67 Z556 67)⟩,⟨(R u96 Z1450 96),Z5305,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2200,Z6142,Z2200,Z2200⟩,⟨Z2996,Z6899,Z2996,Z2996⟩⟩,⟨⟨Z777,Z4860,(R (R Z7611 u37 37) u61 61),Z777⟩,⟨(R u32 Z1627 32),Z5550,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2339,Z6414,Z2339,Z2339⟩,⟨(R Z3181 u61 61),(R Z7014 u37 37),(R Z3181 u61 61),(R Z3181 u61 61)⟩⟩,⟨⟨(R u53 (R u21 Z1052 21) 53),Z5058,Z7776,(R u53 (R u21 Z1052 21) 53)⟩,⟨Z1847,Z5764,Z1847,Z1847⟩,⟨(R u112 Z2478 112),(R (R Z6628 u37 37) u61 61),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3436,Z7130,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z315,Z3684,Z7395,Z315⟩,⟨(R u74 Z1350 74),Z5213,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2067 112),(R Z6024 u4 4),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u119 Z2832 119),(R (R Z6817 u4 4) u61 61),(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨Z621,Z3882,(R Z7523 u37 37),Z621⟩,⟨Z1505,Z5360,Z1505,Z1505⟩,⟨Z2230,Z6260,Z2230,Z2230⟩,⟨Z3031,Z6937,Z3031,Z3031⟩⟩,⟨⟨Z920,Z4905,Z7695,Z920⟩,⟨(R u96 Z1649 96),Z5603,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2364 48),Z6508,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u119 Z3255 119),Z7058,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R u118 Z1141 118),Z5081,(R (R Z7807 u37 37) u61 61),(R u118 Z1141 118)⟩,⟨Z1870,Z5804,Z1870,Z1870⟩,⟨(R u113 Z2552 113),(R Z6713 u4 4),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3463,Z7152,Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33),Z3493,Z7161,(R (R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17) u33 33)⟩,⟨(R Z1173 u55 55),Z5091,(R Z7822 u61 61),(R Z1173 u55 55)⟩,⟨(R (R (R Z1923 u69 69) u97 97) u117 117),Z5826,(R (R (R Z1923 u69 69) u97 97) u117 117),(R (R (R Z1923 u69 69) u97 97) u117 117)⟩,⟨(R u113 Z2557 113),(R Z6720 u4 4),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z323 u3 3),Z3704,Z7402,(R Z323 u3 3)⟩,⟨Z1363,Z5233,Z1363,Z1363⟩,⟨(R u112 Z2076 112),Z6040,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u119 (R Z2837 u117 117) 119),(R Z6833 u4 4),(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z634,Z4733,(R Z7530 u61 61),Z634⟩,⟨Z1515,Z5374,Z1515,Z1515⟩,⟨Z2238,Z6270,Z2238,Z2238⟩,⟨Z3041,Z6946,Z3041,Z3041⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4914,Z7702,(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1654 96),Z5649,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2385 112),(R Z6532 u61 61),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7065,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨(R u67 Z172 67),Z3522,(R Z7312 u37 37),(R u67 Z172 67)⟩,⟨(R u32 Z1221 32),Z5138,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1963,Z5857,Z1963,Z1963⟩,⟨Z2648,(R (R Z6740 u4 4) u37 37),Z2648,Z2648⟩⟩,⟨⟨Z404,Z3762,(R Z7436 u37 37),Z404⟩,⟨Z1397,Z5263,Z1397,Z1397⟩,⟨Z2138,Z6089,Z2138,Z2138⟩,⟨(R u113 Z2933 113),(R (R Z6855 u4 4) u61 61),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z679,Z4763,Z7555,Z679⟩,⟨(R u96 Z1549 96),Z5404,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2273 112),Z6316,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3075,Z6968,Z3075,Z3075⟩⟩,⟨⟨Z996,Z4960,(R Z7731 u61 61),Z996⟩,⟨(R (R Z1761 u66 66) u97 97),Z5690,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u48 Z2411 48),(R Z6567 u61 61),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3328,Z7085,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3591,Z7346,(R u21 (R u1 Z211 1) 21)⟩,⟨Z1284,Z5164,Z1284,Z1284⟩,⟨Z2010,(R Z5954 u4 4),Z2010,Z2010⟩,⟨Z2676,(R Z6780 u4 4),Z2676,Z2676⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3843,(R Z7462 u37 37),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1420 32),Z5292,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u74 Z2172 74),Z6120,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2982,Z6885,Z2982,Z2982⟩⟩,⟨⟨Z746,Z4805,(R Z7596 u61 61),Z746⟩,⟨(R u32 Z1582 32),Z5507,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2328,Z6368,Z2328,Z2328⟩,⟨Z3143,Z6999,Z3143,Z3143⟩⟩,⟨⟨Z1035,Z5036,(R Z7753 u61 61),Z1035⟩,⟨Z1820,Z5727,Z1820,Z1820⟩,⟨(R u48 Z2465 48),(R Z6605 u37 37),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3394,(R Z7106 u61 61),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z293,Z3645,(R Z7370 u37 37),Z293⟩,⟨(R Z1333 u10 10),Z5186,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u48 Z2039 48),(R (R Z5997 u4 4) u37 37),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u118 (R Z2782 u117 117) 118),(R Z6800 u4 4),(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨(R (R Z586 u4 4) u10 10),Z3866,Z7499,(R (R Z586 u4 4) u10 10)⟩,⟨(R u96 Z1458 96),Z5312,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2205,Z6164,Z2205,Z2205⟩,⟨Z3006,Z6923,Z3006,Z3006⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4868,Z7620,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1635 32),Z5571,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨Z2344,Z6424,Z2344,Z2344⟩,⟨Z3207,(R Z7021 u61 61),Z3207,Z3207⟩⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),Z5065,Z7785,(R u21 (R Z1063 u17 17) 21)⟩,⟨Z1856,Z5773,Z1856,Z1856⟩,⟨(R u112 Z2483 112),Z6648,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3446,(R Z7137 u37 37),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u4 4) u10 10),Z3500,(R Z7172 u61 61),(R (R Z61 u4 4) u10 10)⟩,⟨(R u119 Z1193 119),Z5100,Z7840,(R u119 Z1193 119)⟩,⟨(R Z1946 u37 37),Z5836,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨(R u113 Z2604 113),(R Z6724 u4 4),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u67 Z345 67),Z3710,Z7408,(R u67 Z345 67)⟩,⟨Z1372,Z5248,Z1372,Z1372⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6058,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z2865 u55 55),(R Z6839 u4 4),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨(R Z643 u9 9),Z4741,Z7536,(R Z643 u9 9)⟩,⟨(R u32 Z1520 32),Z5379,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2242,Z6286,Z2242,Z2242⟩,⟨Z3047,(R Z6951 u37 37),Z3047,Z3047⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4923,(R Z7706 u37 37),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1658 96),Z5659,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2389 112),(R Z6538 u37 37),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7069,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨(R u67 Z176 67),Z3540,Z7318,(R u67 Z176 67)⟩,⟨(R u96 Z1238 96),Z5144,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u118 Z1970 118),Z5862,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6746 u4 4),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R u74 Z501 74),Z3794,Z7444,(R u74 Z501 74)⟩,⟨Z1402,Z5267,Z1402,Z1402⟩,⟨Z2144,Z6094,Z2144,Z2144⟩,⟨(R u113 Z2939 113),(R (R Z6861 u4 4) u37 37),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u74 Z702 74),Z4773,(R Z7566 u61 61),(R u74 Z702 74)⟩,⟨(R u96 Z1559 96),Z5413,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2280 112),Z6324,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3081,Z6983,Z3081,Z3081⟩⟩,⟨⟨Z1016,Z5001,Z7735,Z1016⟩,⟨Z1770,Z5695,Z1770,Z1770⟩,⟨(R u112 Z2431 112),Z6573,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3335,Z7089,Z3335,Z3335⟩⟩⟩,⟨⟨⟨Z259,Z3616,Z7353,Z259⟩,⟨(R (R Z1304 u73 73) u81 81),Z5170,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u119 Z2017 119),(R Z5966 u4 4),(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z2680,(R (R Z6785 u4 4) u37 37),Z2680,Z2680⟩⟩,⟨⟨(R u67 Z543 67),Z3850,Z7468,(R u67 Z543 67)⟩,⟨(R u32 Z1430 32),Z5297,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u74 Z2181 74),Z6131,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z2986,Z6890,Z2986,Z2986⟩⟩,⟨⟨Z761,Z4839,Z7602,Z761⟩,⟨(R u96 Z1602 96),Z5529,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2332,Z6379,Z2332,Z2332⟩,⟨(R Z3153 u117 117),Z7003,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z1039,Z5043,(R Z7767 u61 61),Z1039⟩,⟨Z1830,Z5744,Z1830,Z1830⟩,⟨(R u48 Z2471 48),(R Z6618 u37 37),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3424,Z7121,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3653,(R (R Z7376 u37 37) u61 61),(R (R Z298 u66 66) u69 69)⟩,⟨(R u74 Z1339 74),Z5192,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u48 Z2047 48),(R Z6002 u4 4),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u119 Z2818 119),(R Z6808 u4 4),(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨(R u74 Z593 74),Z3875,(R Z7514 u37 37),(R u74 Z593 74)⟩,⟨Z1478,Z5337,Z1478,Z1478⟩,⟨Z2214,Z6238,Z2214,Z2214⟩,⟨(R (R Z3021 u51 51) u57 57),Z6929,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z883,Z4888,(R Z7631 u61 61),Z883⟩,⟨(R u32 Z1642 32),Z5576,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2351 48),(R Z6446 u61 61),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3236 u55 55),Z7034,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R u21 Z1103 21),Z5069,(R Z7796 u61 61),(R u21 Z1103 21)⟩,⟨Z1860,Z5783,Z1860,Z1860⟩,⟨(R u113 Z2506 113),Z6668,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3452,Z7143,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z118 65) 67),Z3506,Z7298,(R u67 (R u65 Z118 65) 67)⟩,⟨(R u32 Z1206 32),Z5113,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1954,Z5841,Z1954,Z1954⟩,⟨(R u119 (R u113 Z2614 113) 119),(R (R Z6730 u4 4) u61 61),(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨Z377,Z3733,Z7414,Z377⟩,⟨Z1378,Z5252,Z1378,Z1378⟩,⟨Z2115,Z6068,Z2115,Z2115⟩,⟨(R u119 (R u118 Z2870 118) 119),(R Z6845 u4 4),(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩⟩,⟨⟨Z654,Z4749,(R Z7540 u37 37),Z654⟩,⟨(R u32 Z1531 32),Z5390,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2249 48),Z6298,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3051,Z6957,Z3051,Z3051⟩⟩,⟨⟨(R u67 Z968 67),Z4930,Z7712,(R u67 Z968 67)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5668,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2403 48),Z6544,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3319,(R Z7074 u37 37),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z186,Z3559,(R Z7324 u37 37),Z186⟩,⟨(R u96 Z1247 96),Z5148,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1995,Z5871,Z1995,Z1995⟩,⟨Z2664,(R Z6769 u4 4),Z2664,Z2664⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3826,Z7451,(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1408,Z5272,Z1408,Z1408⟩,⟨(R Z2161 u10 10),(R Z6100 u61 61),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z2959,(R Z6867 u4 4),Z2959,Z2959⟩⟩,⟨⟨Z724,Z4778,Z7581,Z724⟩,⟨(R u32 Z1573 32),Z5425,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2287 112),Z6340,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3100,Z6989,Z3100,Z3100⟩⟩,⟨⟨Z1022,Z5015,(R Z7741 u37 37),Z1022⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5702,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2435 112),Z6580,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3372,Z7096,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z263,Z3620,Z7359,Z263⟩,⟨Z1309,Z5177,Z1309,Z1309⟩,⟨Z2021,(R Z5978 u4 4),Z2021,Z2021⟩,⟨(R u118 Z2774 118),(R Z6791 u4 4),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R u67 Z547 67),Z3856,(R Z7488 u61 61),(R u67 Z547 67)⟩,⟨(R u96 Z1444 96),Z5302,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2191,(R Z6138 u37 37),Z2191,Z2191⟩,⟨Z2993,Z6894,Z2993,Z2993⟩⟩,⟨⟨Z773,Z4849,(R Z7606 u37 37),Z773⟩,⟨(R u96 Z1606 96),Z5544,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2336,Z6410,Z2336,Z2336⟩,⟨Z3158,(R Z7009 u37 37),Z3158,Z3158⟩⟩,⟨⟨(R u53 (R u21 Z1046 21) 53),Z5055,(R Z7773 u37 37),(R u53 (R u21 Z1046 21) 53)⟩,⟨(R Z1844 u4 4),Z5751,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u112 Z2475 112),(R Z6623 u37 37),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3432,(R Z7127 u61 61),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z309,Z3677,Z7385,Z309⟩,⟨(R u74 Z1343 74),Z5203,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u112 Z2061 112),(R Z6018 u4 4),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u119 Z2822 119),(R Z6812 u4 4),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z616,Z3879,Z7520,Z616⟩,⟨Z1499,Z5356,Z1499,Z1499⟩,⟨Z2227,Z6252,Z2227,Z2227⟩,⟨Z3028,Z6933,Z3028,Z3028⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z4902,Z7690,(R (R Z906 u17 17) u50 50)⟩,⟨(R u96 Z1646 96),Z5585,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2361 48),(R Z6502 u37 37),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u119 Z3251 119),Z7054,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z1138,Z5077,(R (R Z7802 u37 37) u61 61),Z1138⟩,⟨Z1867,Z5787,Z1867,Z1867⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z6708 u61 61),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3458,(R Z7149 u37 37),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3514,Z7307,(R u67 (R u65 Z128 65) 67)⟩,⟨(R u32 Z1215 32),Z5132,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u118 Z1958 118),Z5848,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2628,(R Z6735 u4 4),Z2628,Z2628⟩⟩,⟨⟨Z391,Z3758,Z7420,Z391⟩,⟨Z1389,Z5259,Z1389,Z1389⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6072 u37 37),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u113 Z2924 113),(R Z6849 u4 4),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z668 u69 69),Z4757,Z7546,(R Z668 u69 69)⟩,⟨(R u32 Z1535 32),Z5397,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2259 48),Z6308,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3056,Z6962,Z3056,Z3056⟩⟩,⟨⟨Z989,Z4936,Z7720,Z989⟩,⟨(R (R Z1737 u33 33) u50 50),Z5680,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2407 48),Z6563,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3324,Z7080,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3566,(R Z7331 u61 61),(R u1 Z199 1)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5153,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2004,Z5930,Z2004,Z2004⟩,⟨Z2671,(R Z6773 u4 4),Z2671,Z2671⟩⟩,⟨⟨Z518,Z3830,Z7455,Z518⟩,⟨Z1412,Z5280,Z1412,Z1412⟩,⟨Z2167,Z6113,Z2167,Z2167⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z6873 u4 4) u61 61),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z738,Z4791,Z7590,Z738⟩,⟨(R u32 Z1578 32),Z5473,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R Z2317 u37 37),(R Z6348 u61 61),(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨Z3132,(R Z6993 u37 37),Z3132,Z3132⟩⟩,⟨⟨Z1029,Z5028,(R (R Z7747 u37 37) u61 61),Z1029⟩,⟨(R u67 Z1809 67),Z5707,(R u67 Z1809 67),(R u67 Z1809 67)⟩,⟨(R u48 Z2457 48),(R Z6598 u61 61),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3388,Z7100,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z268,Z3639,Z7363,Z268⟩,⟨Z1325,Z5182,Z1325,Z1325⟩,⟨Z2030,(R Z5990 u4 4),Z2030,Z2030⟩,⟨(R u118 Z2778 118),(R Z6796 u4 4),(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z557,Z3860,(R Z7493 u37 37),Z557⟩,⟨(R u96 Z1451 96),Z5306,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2201,Z6144,Z2201,Z2201⟩,⟨Z2997,(R Z6900 u61 61),Z2997,Z2997⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4861,Z7612,(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1628 32),Z5564,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2340,Z6416,Z2340,Z2340⟩,⟨(R (R Z3182 u54 54) u61 61),(R (R Z7015 u37 37) u61 61),(R (R Z3182 u54 54) u61 61),(R (R Z3182 u54 54) u61 61)⟩⟩,⟨⟨(R u21 Z1056 21),Z5061,Z7779,(R u21 Z1056 21)⟩,⟨Z1848,Z5768,Z1848,Z1848⟩,⟨(R u112 Z2479 112),Z6632,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3437,Z7131,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z316,Z3697,(R Z7396 u61 61),Z316⟩,⟨(R u74 Z1352 74),Z5217,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u112 Z2070 112),(R (R Z6026 u4 4) u61 61),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u119 Z2833 119),(R Z6829 u4 4),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z622,Z3883,Z7524,Z622⟩,⟨Z1508,Z5361,Z1508,Z1508⟩,⟨Z2231,(R Z6262 u37 37),Z2231,Z2231⟩,⟨Z3032,Z6939,Z3032,Z3032⟩⟩,⟨⟨Z927,Z4906,(R Z7696 u61 61),Z927⟩,⟨(R u96 Z1650 96),Z5616,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2375 112),Z6512,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3260,Z7059,Z3260,Z3260⟩⟩,⟨⟨(R Z1142 u85 85),Z5082,(R Z7815 u37 37),(R Z1142 u85 85)⟩,⟨Z1899,Z5813,Z1899,Z1899⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z6715 u4 4),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3465,Z7155,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z41 1),Z3495,(R Z7162 u61 61),(R u1 Z41 1)⟩,⟨(R u119 Z1181 119),Z5092,Z7830,(R u119 Z1181 119)⟩,⟨Z1924,Z5827,Z1924,Z1924⟩,⟨(R u113 Z2558 113),(R Z6721 u4 4),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z326 u3 3),Z3706,(R Z7403 u37 37),(R Z326 u3 3)⟩,⟨Z1368,Z5236,Z1368,Z1368⟩,⟨Z2083,Z6042,Z2083,Z2083⟩,⟨(R u119 (R Z2839 u117 117) 119),(R Z6836 u4 4),(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨Z638,Z4735,(R Z7531 u37 37),Z638⟩,⟨(R Z1516 u85 85),Z5375,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2239,Z6272,Z2239,Z2239⟩,⟨Z3044,Z6948,Z3044,Z3044⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4915,Z7703,(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1655 96),Z5651,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2386 112),Z6534,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7066,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨(R u67 Z173 67),Z3524,Z7313,(R u67 Z173 67)⟩,⟨(R u96 Z1229 96),Z5139,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u118 Z1966 118),Z5858,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6741 u4 4),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z405,Z3763,Z7437,Z405⟩,⟨Z1399,Z5264,Z1399,Z1399⟩,⟨Z2139,Z6090,Z2139,Z2139⟩,⟨(R u113 Z2934 113),(R (R Z6856 u4 4) u37 37),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z680,Z4768,(R Z7556 u61 61),Z680⟩,⟨(R u96 Z1556 96),Z5405,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2274 112),(R Z6318 u37 37),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3077,Z6969,Z3077,Z3077⟩⟩,⟨⟨Z1002,Z4992,(R Z7732 u61 61),Z1002⟩,⟨(R (R Z1762 u66 66) u97 97),Z5691,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2428 112),(R Z6568 u61 61),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3331,Z7086,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z247,Z3613,Z7347,Z247⟩,⟨Z1287,Z5166,Z1287,Z1287⟩,⟨Z2014,(R Z5956 u4 4),Z2014,Z2014⟩,⟨Z2677,(R Z6782 u4 4),Z2677,Z2677⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3847,(R Z7465 u37 37),(R (R Z534 u3 3) u9 9)⟩,⟨(R u32 Z1424 32),Z5293,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u74 Z2177 74),Z6128,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z2983,Z6886,Z2983,Z2983⟩⟩,⟨⟨Z747,Z4807,(R Z7597 u37 37),Z747⟩,⟨(R u96 Z1599 96),Z5522,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2329,(R Z6370 u37 37),Z2329,Z2329⟩,⟨Z3147,(R Z7000 u61 61),Z3147,Z3147⟩⟩,⟨⟨Z1036,Z5038,Z7756,Z1036⟩,⟨Z1821,Z5733,Z1821,Z1821⟩,⟨(R u48 Z2466 48),(R Z6606 u37 37),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3395,Z7118,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3647,(R Z7371 u37 37),(R (R Z294 u66 66) u69 69)⟩,⟨Z1335,Z5188,Z1335,Z1335⟩,⟨(R u48 Z2041 48),(R (R Z5998 u4 4) u37 37),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u118 (R Z2783 u117 117) 118),(R Z6803 u4 4),(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨(R Z588 u10 10),Z3868,(R Z7500 u61 61),(R Z588 u10 10)⟩,⟨Z1466,Z5330,Z1466,Z1466⟩,⟨Z2206,(R Z6166 u61 61),Z2206,Z2206⟩,⟨Z3009,(R Z6924 u37 37),Z3009,Z3009⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4870,Z7621,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1636 32),Z5573,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2345,Z6428,Z2345,Z2345⟩,⟨Z3211,Z7024,Z3211,Z3211⟩⟩,⟨⟨Z1095,Z5066,(R Z7786 u61 61),Z1095⟩,⟨Z1857,Z5775,Z1857,Z1857⟩,⟨(R u112 Z2484 112),(R Z6650 u61 61),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3447,Z7138,Z3447,Z3447⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z115 65) 67),Z3501,Z7293,(R u67 (R u65 Z115 65) 67)⟩,⟨(R u119 Z1194 119),Z5108,(R Z7841 u61 61),(R u119 Z1194 119)⟩,⟨(R (R Z1948 u37 37) u54 54),Z5837,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨(R u113 Z2605 113),(R Z6725 u4 4),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z353,Z3713,Z7409,Z353⟩,⟨Z1374,Z5249,Z1374,Z1374⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6061,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z2866 u54 54),(R (R Z6840 u4 4) u37 37),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R Z644 u9 9),Z4742,Z7537,(R Z644 u9 9)⟩,⟨(R u32 Z1521 32),Z5380,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2243 48),Z6288,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3048,Z6952,Z3048,Z3048⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4926,(R Z7709 u37 37),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1712,Z5660,Z1712,Z1712⟩,⟨(R u112 Z2390 112),(R Z6539 u37 37),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7071,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),Z3553,(R Z7319 u61 61),(R u67 Z177 67)⟩,⟨(R u96 Z1241 96),Z5145,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z1972,Z5865,Z1972,Z1972⟩,⟨Z2659,(R (R Z6747 u4 4) u61 61),Z2659,Z2659⟩⟩,⟨⟨(R u74 Z504 74),Z3799,(R Z7445 u37 37),(R u74 Z504 74)⟩,⟨Z1404,Z5269,Z1404,Z1404⟩,⟨Z2153,Z6095,Z2153,Z2153⟩,⟨Z2942,(R (R (R Z6862 u4 4) u37 37) u61 61),Z2942,Z2942⟩⟩,⟨⟨(R u74 Z714 74),Z4774,Z7578,(R u74 Z714 74)⟩,⟨(R u96 Z1560 96),Z5414,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2281 112),Z6326,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3086,(R Z6984 u37 37),Z3086,Z3086⟩⟩,⟨⟨Z1017,Z5007,Z7738,Z1017⟩,⟨(R (R Z1787 u3 3) u33 33),Z5696,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2432 112),Z6574,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3337,Z7092,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z260,Z3617,(R Z7354 u37 37),Z260⟩,⟨(R (R Z1305 u73 73) u81 81),Z5172,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2018,(R Z5968 u4 4),Z2018,Z2018⟩,⟨(R u118 Z2771 118),(R Z6786 u4 4),(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z544,Z3852,Z7472,Z544⟩,⟨(R u32 Z1431 32),Z5298,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u74 Z2182 74),Z6134,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z2987,Z6891,Z2987,Z2987⟩⟩,⟨⟨Z762,Z4843,Z7603,Z762⟩,⟨(R u96 Z1603 96),Z5530,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2333,(R Z6400 u61 61),Z2333,Z2333⟩,⟨(R Z3155 u117 117),Z7006,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z1040,Z5045,(R Z7768 u61 61),Z1040⟩,⟨Z1832,Z5745,Z1832,Z1832⟩,⟨(R u112 Z2472 112),(R Z6619 u37 37),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3427,Z7122,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3658,Z7377,(R Z299 u66 66)⟩,⟨Z1340,Z5193,Z1340,Z1340⟩,⟨(R u48 Z2048 48),(R Z6004 u4 4),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u119 Z2819 119),(R Z6809 u4 4),(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨(R u74 Z595 74),Z3876,Z7515,(R u74 Z595 74)⟩,⟨(R u21 Z1480 21),Z5338,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2218,Z6242,Z2218,Z2218⟩,⟨(R (R Z3023 u51 51) u57 57),Z6930,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z894,Z4892,(R Z7632 u61 61),Z894⟩,⟨(R u96 Z1643 96),Z5581,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2352 48),(R Z6448 u61 61),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u119 Z3248 119),(R Z7035 u61 61),(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z1133,Z5070,(R Z7797 u37 37),Z1133⟩,⟨Z1864,Z5784,Z1864,Z1864⟩,⟨(R u113 Z2508 113),(R Z6670 u61 61),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3454,(R Z7144 u61 61),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3509,(R Z7299 u37 37),(R u67 (R u65 Z125 65) 67)⟩,⟨(R u32 Z1209 32),Z5122,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1955,Z5842,Z1955,Z1955⟩,⟨(R u113 Z2615 113),(R Z6732 u4 4),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z378 u4 4),Z3735,(R Z7415 u37 37),(R Z378 u4 4)⟩,⟨Z1380,Z5253,Z1380,Z1380⟩,⟨Z2121,(R Z6069 u37 37),Z2121,Z2121⟩,⟨(R u119 Z2873 119),(R Z6846 u4 4),(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z660,Z4751,(R Z7543 u37 37),Z660⟩,⟨(R u32 Z1532 32),Z5393,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2253 48),Z6300,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3052,(R Z6958 u61 61),Z3052,Z3052⟩⟩,⟨⟨(R u67 Z970 67),Z4931,Z7715,(R u67 Z970 67)⟩,⟨(R Z1734 u33 33),Z5669,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u48 Z2404 48),Z6548,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3320,Z7075,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z187,Z3560,Z7325,Z187⟩,⟨Z1254,Z5149,Z1254,Z1254⟩,⟨(R Z1999 u37 37),Z5872,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2666,(R Z6770 u4 4),Z2666,Z2666⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3827,(R Z7452 u61 61),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨Z1409,Z5273,Z1409,Z1409⟩,⟨(R Z2162 u10 10),Z6106,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2962,(R (R Z6868 u4 4) u61 61),Z2962,Z2962⟩⟩,⟨⟨Z735,Z4779,(R Z7587 u61 61),Z735⟩,⟨(R u32 Z1574 32),Z5458,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2295,Z6342,Z2295,Z2295⟩,⟨Z3101,Z6990,Z3101,Z3101⟩⟩,⟨⟨Z1025,Z5017,(R Z7742 u37 37),Z1025⟩,⟨Z1796,Z5703,Z1796,Z1796⟩,⟨(R u112 Z2436 112),Z6592,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3378,Z7097,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z265,Z3632,Z7360,Z265⟩,⟨Z1312,Z5178,Z1312,Z1312⟩,⟨(R u119 Z2022 119),(R Z5980 u4 4),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u118 Z2775 118),(R (R Z6792 u4 4) u61 61),(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z548,Z3857,Z7490,Z548⟩,⟨(R u96 Z1445 96),Z5303,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2193,(R Z6139 u37 37),Z2193,Z2193⟩,⟨Z2994,Z6895,Z2994,Z2994⟩⟩,⟨⟨Z774,Z4854,(R Z7609 u37 37),Z774⟩,⟨(R u96 Z1607 96),Z5547,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2337,Z6411,Z2337,Z2337⟩,⟨(R (R Z3179 u54 54) u61 61),(R Z7010 u37 37),(R (R Z3179 u54 54) u61 61),(R (R Z3179 u54 54) u61 61)⟩⟩,⟨⟨(R u21 Z1050 21),Z5056,(R Z7774 u37 37),(R u21 Z1050 21)⟩,⟨Z1845,Z5760,Z1845,Z1845⟩,⟨(R u112 Z2476 112),(R Z6624 u37 37),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3433,Z7128,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z310,Z3679,Z7386,Z310⟩,⟨(R u74 Z1347 74),Z5206,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u112 Z2064 112),(R Z6020 u4 4),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u119 Z2823 119),(R Z6815 u4 4),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z618,Z3880,(R Z7521 u61 61),Z618⟩,⟨Z1502,Z5357,Z1502,Z1502⟩,⟨Z2228,Z6254,Z2228,Z2228⟩,⟨Z3029,Z6935,Z3029,Z3029⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z4903,Z7691,(R (R Z907 u17 17) u50 50)⟩,⟨(R u96 Z1647 96),Z5586,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2362 48),(R Z6504 u37 37),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u119 Z3252 119),Z7055,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R u118 Z1139 118),Z5078,(R Z7805 u37 37),(R u118 Z1139 118)⟩,⟨Z1868,Z5788,Z1868,Z1868⟩,⟨(R u113 Z2550 113),(R Z6710 u61 61),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3460,(R Z7150 u37 37),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z3515,Z7309,(R u67 (R u65 Z129 65) 67)⟩,⟨(R u32 Z1216 32),Z5133,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1959,Z5849,Z1959,Z1959⟩,⟨Z2645,(R Z6737 u4 4),Z2645,Z2645⟩⟩,⟨⟨Z400,Z3759,Z7421,Z400⟩,⟨Z1390,Z5260,Z1390,Z1390⟩,⟨(R (R Z2134 u73 73) u97 97),Z6074,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R u113 Z2927 113),(R Z6850 u4 4),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4758,Z7550,(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1546 96),Z5400,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2260 48),Z6310,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3067,(R Z6963 u37 37),Z3067,Z3067⟩⟩,⟨⟨Z990,Z4937,Z7721,Z990⟩,⟨Z1749,Z5685,Z1749,Z1749⟩,⟨(R u48 Z2408 48),Z6564,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3325,(R Z7081 u61 61),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3572,Z7343,(R u21 (R u1 Z200 1) 21)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5155,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u119 Z2006 119),Z5942,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨Z2672,(R Z6776 u4 4),Z2672,Z2672⟩⟩,⟨⟨Z519,Z3831,Z7458,Z519⟩,⟨(R u32 Z1414 32),Z5286,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u74 Z2169 74),Z6114,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z6881 u4 4),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z739,Z4793,Z7591,Z739⟩,⟨(R u32 Z1579 32),Z5488,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R (R Z2319 u37 37) u61 61),Z6352,(R (R Z2319 u37 37) u61 61),(R (R Z2319 u37 37) u61 61)⟩,⟨Z3134,Z6994,Z3134,Z3134⟩⟩,⟨⟨Z1030,Z5029,Z7748,Z1030⟩,⟨(R Z1812 u97 97),Z5712,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u48 Z2458 48),(R Z6600 u61 61),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3390,Z7101,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z287,Z3641,Z7367,Z287⟩,⟨(R Z1328 u10 10),Z5183,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u48 Z2032 48),(R Z5992 u4 4),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u118 Z2779 118),(R Z6797 u4 4),(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R u67 Z558 67),Z3861,Z7494,(R u67 Z558 67)⟩,⟨(R u96 Z1452 96),Z5308,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2202,Z6148,Z2202,Z2202⟩,⟨Z2998,Z6918,Z2998,Z2998⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4862,Z7615,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1629 32),Z5565,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2341,(R Z6418 u37 37),Z2341,Z2341⟩,⟨(R Z3184 u54 54),Z7016,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R u53 (R u21 Z1057 21) 53),Z5062,Z7780,(R u53 (R u21 Z1057 21) 53)⟩,⟨Z1850,Z5770,Z1850,Z1850⟩,⟨(R u112 Z2480 112),Z6644,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3439,Z7134,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z320,Z3699,(R Z7397 u61 61),Z320⟩,⟨(R u74 Z1353 74),Z5224,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2071 112),Z6030,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u119 (R Z2834 u117 117) 119),(R Z6830 u4 4),(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨Z628,Z3884,Z7525,Z628⟩,⟨Z1511,Z5362,Z1511,Z1511⟩,⟨Z2235,(R Z6264 u37 37),Z2235,Z2235⟩,⟨Z3033,Z6940,Z3033,Z3033⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4909,(R Z7697 u37 37),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1651 96),Z5624,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2376 112),Z6524,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3264,(R Z7060 u37 37),Z3264,Z3264⟩⟩,⟨⟨Z1148,Z5083,(R (R Z7816 u37 37) u61 61),Z1148⟩,⟨(R (R Z1918 u97 97) u117 117),Z5815,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z6716 u4 4),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨Z3467,Z7156,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z42 1),Z3496,Z7170,(R u1 Z42 1)⟩,⟨(R u119 Z1184 119),Z5094,(R Z7831 u61 61),(R u119 Z1184 119)⟩,⟨Z1937,Z5833,Z1937,Z1937⟩,⟨(R u119 (R u113 Z2602 113) 119),(R Z6722 u4 4),(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩⟩,⟨⟨(R u67 Z333 67),Z3707,Z7404,(R u67 Z333 67)⟩,⟨Z1369,Z5242,Z1369,Z1369⟩,⟨Z2084,Z6046,Z2084,Z2084⟩,⟨Z2840,(R Z6837 u4 4),Z2840,Z2840⟩⟩,⟨⟨(R Z639 u9 9),Z4736,Z7532,(R Z639 u9 9)⟩,⟨(R Z1517 u85 85),Z5376,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2240,Z6282,Z2240,Z2240⟩,⟨Z3045,Z6949,Z3045,Z3045⟩⟩,⟨⟨Z936,Z4916,(R Z7704 u61 61),Z936⟩,⟨(R u96 Z1656 96),Z5657,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2387 112),Z6536,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7067 u61 61),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨(R u67 Z174 67),Z3525,Z7314,(R u67 Z174 67)⟩,⟨(R u96 Z1232 96),Z5140,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u118 Z1967 118),Z5859,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6742 u4 4),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨(R u74 Z497 74),Z3764,Z7441,(R u74 Z497 74)⟩,⟨Z1400,Z5265,Z1400,Z1400⟩,⟨Z2141,Z6092,Z2141,Z2141⟩,⟨(R u113 Z2936 113),(R (R Z6857 u4 4) u37 37),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R Z694 u10 10),Z4769,Z7564,(R Z694 u10 10)⟩,⟨(R u96 Z1557 96),Z5406,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2275 112),(R Z6320 u37 37),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3078,(R Z6970 u61 61),Z3078,Z3078⟩⟩,⟨⟨(R Z1014 u4 4),Z4994,(R Z7733 u37 37),(R Z1014 u4 4)⟩,⟨(R (R Z1763 u66 66) u97 97),Z5692,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2429 112),(R Z6570 u37 37),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3332,(R Z7087 u37 37),Z3332,Z3332⟩⟩⟩,⟨⟨⟨Z257,Z3614,Z7351,Z257⟩,⟨(R (R Z1301 u73 73) u81 81),Z5167,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u119 Z2015 119),(R Z5958 u4 4),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2678,(R Z6783 u4 4),Z2678,Z2678⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3848,(R Z7466 u37 37),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1425 32),Z5294,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u74 Z2178 74),Z6129,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2984,Z6887,Z2984,Z2984⟩⟩,⟨⟨Z748,Z4816,Z7598,Z748⟩,⟨(R u96 Z1600 96),Z5525,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2330,(R Z6372 u37 37),Z2330,Z2330⟩,⟨Z3150,(R Z7001 u37 37),Z3150,Z3150⟩⟩,⟨⟨Z1037,Z5040,Z7757,Z1037⟩,⟨Z1824,Z5737,Z1824,Z1824⟩,⟨(R u48 Z2468 48),(R Z6607 u37 37),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3397,Z7119,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3649,(R Z7374 u37 37),(R (R Z295 u66 66) u69 69)⟩,⟨(R u74 Z1336 74),Z5189,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u48 Z2044 48),(R (R Z5999 u4 4) u37 37),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R Z6804 u4 4),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨(R Z590 u4 4),Z3873,Z7512,(R Z590 u4 4)⟩,⟨Z1472,Z5333,Z1472,Z1472⟩,⟨Z2209,(R Z6168 u61 61),Z2209,Z2209⟩,⟨Z3018,Z6925,Z3018,Z3018⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4873,(R Z7622 u61 61),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1638 32),Z5574,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2349 48),Z6440,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R (R Z3232 u55 55) u61 61),Z7025,(R (R Z3232 u55 55) u61 61),(R (R Z3232 u55 55) u61 61)⟩⟩,⟨⟨(R u21 Z1100 21),Z5067,Z7794,(R u21 Z1100 21)⟩,⟨Z1858,Z5776,Z1858,Z1858⟩,⟨(R u112 Z2485 112),(R Z6652 u61 61),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3449,Z7139,Z3449,Z3449⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z116 65) 67),Z3503,Z7294,(R u67 (R u65 Z116 65) 67)⟩,⟨(R Z1195 u85 85),Z5109,(R Z7842 u61 61),(R Z1195 u85 85)⟩,⟨Z1951,Z5839,Z1951,Z1951⟩,⟨(R u119 (R u113 Z2612 113) 119),(R Z6728 u4 4),(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨Z356,Z3716,(R Z7410 u61 61),Z356⟩,⟨Z1375,Z5250,Z1375,Z1375⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6062,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u119 (R u118 Z2867 118) 119),(R Z6841 u4 4),(R u119 (R u118 Z2867 118) 119),(R u119 (R u118 Z2867 118) 119)⟩⟩,⟨⟨Z647,Z4743,(R Z7538 u61 61),Z647⟩,⟨(R u32 Z1522 32),Z5381,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2247 48),(R Z6290 u61 61),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3049,Z6953,Z3049,Z3049⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4927,(R Z7710 u37 37),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1723,Z5665,Z1723,Z1723⟩,⟨Z2401,(R Z6540 u37 37),Z2401,Z2401⟩,⟨Z3317,Z7072,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z184,Z3555,Z7322,Z184⟩,⟨(R u96 Z1242 96),Z5146,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z1977,Z5867,Z1977,Z1977⟩,⟨Z2662,(R Z6765 u4 4),Z2662,Z2662⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3800,Z7446,(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨Z1405,Z5270,Z1405,Z1405⟩,⟨(R Z2158 u10 10),(R Z6097 u61 61),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2946,(R Z6863 u4 4),Z2946,Z2946⟩⟩,⟨⟨(R u74 Z715 74),Z4775,Z7579,(R u74 Z715 74)⟩,⟨(R u96 Z1561 96),Z5416,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2285 112),Z6328,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3092,Z6985,Z3092,Z3092⟩⟩,⟨⟨Z1018,Z5013,Z7739,Z1018⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5697,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2433 112),Z6575,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3339,Z7093,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z261,Z3618,Z7355,Z261⟩,⟨(R (R Z1306 u73 73) u81 81),Z5173,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨(R u119 Z2019 119),(R Z5970 u4 4),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u118 Z2772 118),(R Z6787 u4 4),(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨Z545,Z3854,Z7476,Z545⟩,⟨(R u32 Z1432 32),Z5299,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2183,Z6136,Z2183,Z2183⟩,⟨Z2988,Z6892,Z2988,Z2988⟩⟩,⟨⟨Z764,Z4847,(R Z7604 u61 61),Z764⟩,⟨(R u96 Z1604 96),Z5537,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2334,Z6408,Z2334,Z2334⟩,⟨(R Z3156 u117 117),Z7007,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨Z1041,Z5052,(R Z7769 u37 37),Z1041⟩,⟨Z1839,Z5746,Z1839,Z1839⟩,⟨(R u112 Z2473 112),(R Z6620 u37 37),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3428,Z7125,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z300,Z3672,Z7381,Z300⟩,⟨(R u74 Z1341 74),Z5197,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u48 Z2050 48),(R Z6006 u4 4),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u119 Z2820 119),(R (R Z6810 u4 4) u37 37),(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨(R u74 Z605 74),Z3877,Z7516,(R u74 Z605 74)⟩,⟨(R u21 Z1483 21),Z5352,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨Z2219,Z6244,Z2219,Z2219⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z6931 u61 61),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z897,Z4899,Z7688,Z897⟩,⟨(R u96 Z1644 96),Z5582,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2359 48),Z6494,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3249,(R Z7036 u61 61),Z3249,Z3249⟩⟩,⟨⟨(R u118 Z1134 118),Z5071,(R Z7800 u37 37),(R u118 Z1134 118)⟩,⟨Z1865,Z5785,Z1865,Z1865⟩,⟨(R u113 Z2512 113),(R Z6672 u61 61),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3455,(R Z7145 u37 37),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3510,Z7305,(R u67 (R u65 Z126 65) 67)⟩,⟨(R u32 Z1210 32),Z5127,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u118 Z1956 118),Z5846,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u113 Z2616 113),(R Z6733 u4 4),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z379 u4 4),Z3741,Z7416,(R Z379 u4 4)⟩,⟨Z1385,Z5256,Z1385,Z1385⟩,⟨(R Z2130 u97 97),(R Z6070 u37 37),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u118 Z2879 118),(R (R Z6847 u4 4) u61 61),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4752,(R Z7544 u37 37),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1533 32),Z5395,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2254 48),Z6305,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3054,Z6960,Z3054,Z3054⟩⟩,⟨⟨(R u67 Z972 67),Z4932,Z7716,(R u67 Z972 67)⟩,⟨(R (R Z1735 u33 33) u50 50),Z5670,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2405 48),Z6560,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3321,Z7076,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3561,Z7329,(R Z193 u66 66)⟩,⟨Z1255,Z5150,Z1255,Z1255⟩,⟨(R (R Z2001 u37 37) u55 55),Z5879,(R (R Z2001 u37 37) u55 55),(R (R Z2001 u37 37) u55 55)⟩,⟨Z2669,(R (R Z6771 u4 4) u37 37),Z2669,Z2669⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3828,(R Z7453 u37 37),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1410,Z5275,Z1410,Z1410⟩,⟨Z2164,Z6108,Z2164,Z2164⟩,⟨Z2965,(R Z6871 u4 4),Z2965,Z2965⟩⟩,⟨⟨Z736,Z4782,Z7588,Z736⟩,⟨(R u32 Z1575 32),Z5459,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2302,Z6344,Z2302,Z2302⟩,⟨Z3103,(R Z6991 u61 61),Z3103,Z3103⟩⟩,⟨⟨Z1027,Z5019,(R Z7745 u37 37),Z1027⟩,⟨(R u67 Z1798 67),Z5704,(R u67 Z1798 67),(R u67 Z1798 67)⟩,⟨(R u112 Z2437 112),Z6594,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3384,Z7098,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z266,Z3633,(R Z7361 u61 61),Z266⟩,⟨Z1316,Z5179,Z1316,Z1316⟩,⟨(R u119 Z2023 119),(R Z5986 u4 4),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u118 Z2776 118),(R Z6793 u4 4),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R u67 Z555 67),Z3858,Z7491,(R u67 Z555 67)⟩,⟨(R u96 Z1446 96),Z5304,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2197,(R Z6140 u37 37),Z2197,Z2197⟩,⟨Z2995,Z6898,Z2995,Z2995⟩⟩,⟨⟨Z775,Z4859,(R Z7610 u37 37),Z775⟩,⟨(R u96 Z1608 96),Z5548,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2338,Z6412,Z2338,Z2338⟩,⟨(R (R Z3180 u54 54) u61 61),(R Z7013 u37 37),(R (R Z3180 u54 54) u61 61),(R (R Z3180 u54 54) u61 61)⟩⟩,⟨⟨(R u53 (R u21 Z1051 21) 53),Z5057,(R (R Z7775 u37 37) u61 61),(R u53 (R u21 Z1051 21) 53)⟩,⟨Z1846,Z5761,Z1846,Z1846⟩,⟨(R u112 Z2477 112),(R (R Z6626 u37 37) u61 61),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3434,(R Z7129 u37 37),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z314,Z3680,(R Z7387 u61 61),Z314⟩,⟨(R u74 Z1349 74),Z5211,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u112 Z2065 112),(R Z6022 u4 4),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u119 Z2830 119),(R Z6816 u4 4),(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨Z620,Z3881,Z7522,Z620⟩,⟨Z1504,Z5359,Z1504,Z1504⟩,⟨Z2229,Z6258,Z2229,Z2229⟩,⟨Z3030,Z6936,Z3030,Z3030⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z4904,Z7694,(R (R Z908 u17 17) u50 50)⟩,⟨(R u96 Z1648 96),Z5597,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2363 48),Z6506,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u119 Z3254 119),Z7057,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R u118 Z1140 118),Z5080,(R Z7806 u37 37),(R u118 Z1140 118)⟩,⟨Z1869,Z5801,Z1869,Z1869⟩,⟨(R u113 Z2551 113),(R Z6712 u61 61),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3462,(R (R Z7151 u37 37) u61 61),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z130 65) 67),Z3519,Z7310,(R u67 (R u65 Z130 65) 67)⟩,⟨(R u32 Z1218 32),Z5136,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u118 Z1960 118),Z5851,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2646,(R Z6738 u4 4),Z2646,Z2646⟩⟩,⟨⟨Z401,Z3760,(R Z7422 u61 61),Z401⟩,⟨Z1395,Z5261,Z1395,Z1395⟩,⟨(R (R Z2135 u73 73) u97 97),Z6076,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R u113 Z2928 113),(R Z6853 u4 4),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4760,(R Z7551 u61 61),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1547 96),Z5401,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2261 48),Z6312,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3068,Z6964,Z3068,Z3068⟩⟩,⟨⟨Z991,Z4938,(R Z7722 u61 61),Z991⟩,⟨(R Z1759 u97 97),Z5686,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2409 48),(R Z6565 u61 61),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3326,Z7082,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3575,Z7344,(R u1 Z205 1)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5157,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2007,Z5943,Z2007,Z2007⟩,⟨Z2674,(R (R Z6778 u4 4) u61 61),Z2674,Z2674⟩⟩,⟨⟨Z522,Z3832,Z7459,Z522⟩,⟨(R u32 Z1418 32),Z5290,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2170,Z6115,Z2170,Z2170⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z6882 u4 4) u61 61),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z740,Z4797,Z7594,Z740⟩,⟨(R u32 Z1580 32),Z5497,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2326,Z6362,Z2326,Z2326⟩,⟨Z3137,Z6995,Z3137,Z3137⟩⟩,⟨⟨Z1031,Z5030,Z7751,Z1031⟩,⟨Z1818,Z5716,Z1818,Z1818⟩,⟨(R u48 Z2461 48),(R Z6602 u37 37),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3392,Z7104,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z288,Z3642,Z7368,Z288⟩,⟨Z1329,Z5184,Z1329,Z1329⟩,⟨(R u48 Z2035 48),(R Z5994 u4 4),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u118 Z2780 118),(R (R Z6798 u4 4) u37 37),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R Z561 u73 73),Z3862,Z7495,(R Z561 u73 73)⟩,⟨(R u96 Z1456 96),Z5309,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2203,Z6158,Z2203,Z2203⟩,⟨Z2999,Z6919,Z2999,Z2999⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4864,Z7616,(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1632 32),Z5566,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨Z2342,(R Z6420 u37 37),Z2342,Z2342⟩,⟨(R u118 Z3189 118),Z7019,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R u53 (R u21 Z1058 21) 53),Z5063,(R Z7781 u61 61),(R u53 (R u21 Z1058 21) 53)⟩,⟨Z1852,Z5771,Z1852,Z1852⟩,⟨(R u112 Z2481 112),Z6646,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3443,Z7135,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z321 u3 3),Z3701,Z7400,(R Z321 u3 3)⟩,⟨Z1355,Z5225,Z1355,Z1355⟩,⟨(R u112 Z2073 112),Z6032,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u119 (R Z2835 u117 117) 119),(R (R Z6831 u4 4) u37 37),(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨Z632,Z3885,Z7528,Z632⟩,⟨(R Z1513 u85 85),Z5368,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2236,Z6266,Z2236,Z2236⟩,⟨Z3034,Z6943,Z3034,Z3034⟩⟩,⟨⟨(R Z931 u81 81),Z4910,Z7698,(R Z931 u81 81)⟩,⟨(R u96 Z1652 96),Z5637,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2377 112),Z6528,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7061,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u21 Z1159 21),Z5086,(R (R Z7817 u37 37) u61 61),(R u21 Z1159 21)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u117 117),Z5816,(R (R (R Z1920 u69 69) u97 97) u117 117),(R (R (R Z1920 u69 69) u97 97) u117 117)⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z6717 u4 4),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3488,(R Z7157 u61 61),Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40408 ok40408)
