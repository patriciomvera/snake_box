import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s24736 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 8043564128240474112028) (lf 1138821) (lf 1138821)) (node (lf 31889461510195) (lf 9372062994310682837068) (lf 31889461510195) (lf 31889461510195)) (node (lf 121510330785941) (lf 1126030756914511905) (lf 121510330785941) (lf 121510330785941)) (node (lf 9445881521099734106302) (lf 93465468026902) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 113809185431691) (lf 8043600158137004769310) (lf 113809185431691) (lf 113809185431691)) (node (lf 4094124085) (lf 725160913396727822) (lf 4094124085) (lf 4094124085)) (node (lf 1126021967399051474) (lf 9224263826554996965388) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3547567) (lf 7785037850) (lf 3547567) (lf 3547567))) (node (node (lf 12416393365) (lf 6862999539014284247086) (lf 12416393365) (lf 12416393365)) (node (lf 2105529) (lf 2416189466) (lf 2105529) (lf 2105529)) (node (lf 1777873) (lf 7748398200965493506062) (lf 1777873) (lf 1777873)) (node (lf 6862891436130552741904) (lf 1126015363751493668) (lf 6862891436130552741904) (lf 6862891436130552741904))) (node (node (lf 1515689) (lf 8855392017465150701620) (lf 1515689) (lf 1515689)) (node (lf 114912858300615) (lf 141298653626410) (lf 114912858300615) (lf 114912858300615)) (node (lf 69277286588470) (lf 1125981278890573844) (lf 69277286588470) (lf 69277286588470)) (node (lf 6862972505321892069400) (lf 945866977925742660) (lf 6862972505321892069400) (lf 6862972505321892069400)))) (node (node (node (lf 13490266245) (lf 7822257242551085383708) (lf 13490266245) (lf 13490266245)) (node (lf 103366442524820) (lf 9150566961834990714964) (lf 103366442524820) (lf 103366442524820)) (node (lf 135804250415303) (lf 765688905285681164) (lf 135804250415303) (lf 135804250415303)) (node (lf 3514795) (lf 115454224400406) (lf 3514795) (lf 3514795))) (node (node (lf 10035389090458612408334) (lf 9371900839435329765406) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 16980091061) (lf 945844441963970574) (lf 16980091061) (lf 16980091061)) (node (lf 16980353243) (lf 666610814739972110) (lf 16980353243) (lf 16980353243)) (node (lf 3408225) (lf 111058459639834) (lf 3408225) (lf 3408225))) (node (node (lf 85837127663781805736280076) (lf 7822338317239982850094) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 118211393167559) (lf 17247830042) (lf 118211393167559) (lf 118211393167559)) (node (lf 16980517069) (lf 909805195021025294) (lf 16980517069) (lf 16980517069)) (node (lf 8043492064049366286352) (lf 1107978974740906026) (lf 8043492064049366286352) (lf 8043492064049366286352))) (node (node (lf 26941055131685) (lf 9298059833138968330294) (lf 26941055131685) (lf 26941055131685)) (node (lf 8781650092566125297806) (lf 141304022384690) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 113643749955258445145505848) (lf 9224137730163476873236) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (node (lf 9297969744653746339864) (lf 108859436630086) (lf 9297969744653746339864) (lf 9297969744653746339864)))) (node (node (node (lf 909820592747806859) (lf 9298113862040845713436) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 8120639529) (lf 9372081032898448162936) (lf 8120639529) (lf 8120639529)) (node (lf 8120901705) (lf 76973598785548) (lf 8120901705) (lf 8120901705)) (node (lf 3391773) (lf 1126015363751493654) (lf 3391773) (lf 3391773))) (node (node (lf 46182978224149) (lf 9297996775047603634216) (lf 46182978224149) (lf 46182978224149)) (node (lf 12819325111) (lf 88520618704916) (lf 12819325111) (lf 12819325111)) (node (lf 8523603999) (lf 945833992576483342) (lf 8523603999) (lf 8523603999)) (node (lf 3375485) (lf 1071950177184858148) (lf 3375485) (lf 3375485))) (node (node (lf 34636696838159) (lf 9298276001523035996206) (lf 34636696838159) (lf 34636696838159)) (node (lf 6040420427) (lf 10805084196) (lf 6040420427) (lf 6040420427)) (node (lf 140203907735759) (lf 9224281842053018107918) (lf 140203907735759) (lf 140203907735759)) (node (lf 6420169582758764707864) (lf 9224317886243199926314) (lf 6420169582758764707864) (lf 6420169582758764707864))) (node (node (lf 91277957943850287122169870) (lf 8043699252721969889338) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027432137) (lf 945864784204152902) (lf 14027432137) (lf 14027432137)) (node (lf 140204578660539) (lf 8781596016378737475604) (lf 140204578660539) (lf 140204578660539)) (lf 9298077831044803428376))) (node (node (node (lf 6346382602072256233604) (lf 8043555122140730982430) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 67624193450011) (lf 891789696731193356) (lf 67624193450011) (lf 67624193450011)) (node (lf 52232909840411) (lf 9224137725765430362124) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457327) (lf 130849265975322) (lf 3457327) (lf 3457327))) (node (node (lf 7822230218758660702340) (lf 7896017206044386557996) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 499745) (lf 4563673110) (lf 499745) (lf 499745)) (node (lf 761937) (lf 1107963581577773070) (lf 761937) (lf 761937)) (node (lf 6198790635077291409424) (lf 7785185316) (lf 6198790635077291409424) (lf 6198790635077291409424))) (node (node (lf 1319057) (lf 7822320306140008218676) (lf 1319057) (lf 1319057)) (node (lf 14027432139) (lf 93461844148257) (lf 14027432139) (lf 14027432139)) (node (lf 16175194289) (lf 765693303332192276) (lf 16175194289) (lf 16175194289)) (node (lf 6862900447727854010392) (lf 1126008766681628722) (lf 6862900447727854010392) (lf 6862900447727854010392))) (node (node (lf 3288703017) (lf 9371864833728054919240) (lf 3288703017) (lf 3288703017)) (node (lf 117661972979858) (lf 141300801110090) (lf 117661972979858) (lf 117661972979858)) (node (lf 2089087) (lf 93461307228182) (lf 2089087) (lf 2089087)) (lf 6862900449926877265948)))) (node (node (node (node (lf 1155205) (lf 6862999529118679597084) (lf 1155205) (lf 1155205)) (node (lf 1482805) (lf 9150548944137946316878) (lf 1482805) (lf 1482805)) (node (lf 120960574963860) (lf 1157562559697469558) (lf 120960574963860) (lf 120960574963860)) (node (lf 2105473) (lf 1125993373518610454) (lf 2105473) (lf 2105473))) (node (node (lf 96217938911371) (lf 7896044219945569435678) (lf 96217938911371) (lf 96217938911371)) (node (lf 4094074925) (lf 88520215789582) (lf 4094074925) (lf 4094074925)) (node (lf 6241869909) (lf 9076707888363561631756) (lf 6241869909) (lf 6241869909)) (node (lf 3490121) (lf 111055641018394) (lf 3490121) (lf 3490121))) (node (node (lf 50031738724379) (lf 7896017207143898185774) (lf 50031738724379) (lf 50031738724379)) (node (lf 9445588753034933305504) (lf 3355713562) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1712289) (lf 9076563774274997141518) (lf 1712289) (lf 1712289)) (node (lf 7895909104260166680592) (lf 891806189405749290) (lf 7895909104260166680592) (lf 7895909104260166680592))) (node (node (lf 3087368235) (lf 8043744285419708792884) (lf 3087368235) (lf 3087368235)) (node (lf 122609439695047) (lf 10805084210) (lf 122609439695047) (lf 122609439695047)) (node (lf 140204444672183) (lf 891794094777729044) (lf 140204444672183) (lf 140204444672183)) (node (lf 7822203197156533583896) (lf 7785480260) (lf 7822203197156533583896) (lf 7822203197156533583896)))) (node (node (node (lf 13490266265) (lf 9297996768450533867548) (lf 13490266265) (lf 13490266265)) (node (lf 1499191) (lf 9298276022413756923988) (lf 1499191) (lf 1499191)) (node (lf 135804653068487) (lf 909804095509020684) (lf 135804653068487) (lf 135804653068487)) (node (lf 3375377) (lf 909835981346619414) (lf 3375377) (lf 3375377))) (node (node (lf 11879456911) (lf 9150566932148176764958) (lf 11879456911) (lf 11879456911)) (node (lf 9298010295745849426076) (lf 1157555955648282638) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14832803997) (lf 666610817155891214) (lf 14832803997) (lf 14832803997)) (node (lf 3514795) (lf 135247849914394) (lf 3514795) (lf 3514795))) (node (node (lf 121508719730837) (lf 9150512897748741242926) (lf 121508719730837) (lf 121508719730837)) (node (lf 14362984647) (lf 17247928346) (lf 14362984647) (lf 14362984647)) (node (lf 2072749) (lf 1125977980356034574) (lf 2072749) (lf 2072749)) (node (lf 9371756716550672252944) (lf 891806191687614506) (lf 9371756716550672252944) (lf 9371756716550672252944))) (node (node (lf 11068316686594672508964) (lf 9298086854736732602422) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 5436465229) (lf 141300800766020) (lf 5436465229) (lf 5436465229)) (node (lf 1153058410315055288) (lf 945837291111596052) (lf 1153058410315055288) (lf 1153058410315055288)) (node (lf 7527109335172172431384) (lf 945866980207509578) (lf 7527109335172172431384) (lf 7527109335172172431384)))) (node (node (node (lf 42334217707533) (lf 8855419025868775440412) (lf 42334217707533) (lf 42334217707533)) (node (lf 12416639129) (lf 639588115115261964) (lf 12416639129) (lf 12416639129)) (node (lf 14564384969) (lf 76969169682444) (lf 14564384969) (lf 14564384969)) (node (lf 3359007) (lf 137447141605398) (lf 3359007) (lf 3359007))) (node (node (lf 117108257235091) (lf 9371927866530652176424) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819292335) (lf 945837291111456788) (lf 12819292335) (lf 12819292335)) (node (lf 14967070879) (lf 1107963581577740302) (lf 14967070879) (lf 14967070879)) (node (lf 3473789) (lf 4563812388) (lf 3473789) (lf 3473789))) (node (node (lf 122056529404046) (lf 7896026217641687826484) (lf 122056529404046) (lf 122056529404046)) (node (lf 119860593524939) (lf 108860308766756) (lf 119860593524939) (lf 119860593524939)) (node (lf 139654084813006) (lf 1071934784022577166) (lf 139654084813006) (lf 139654084813006)) (node (lf 7526974227183351070744) (lf 108856349327410) (lf 7526974227183351070744) (lf 7526974227183351070744))) (node (node (lf 11879702671) (lf 7896161328929044070458) (lf 11879702671) (lf 11879702671)) (node (lf 16174948497) (lf 1157555959406379078) (lf 16174948497) (lf 16174948497)) (node (lf 138555311210682) (lf 2416132118) (lf 138555311210682) (lf 138555311210682)) (lf 9298113859841822457880))) (node (node (node (lf 7527046286980775231620) (lf 9297942726354516951070) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 67623924883483) (lf 909815644810723340) (lf 67623924883483) (lf 67623924883483)) (node (lf 67626072629275) (lf 945832893065084940) (lf 67626072629275) (lf 67626072629275)) (node (lf 3424565) (lf 93461844148250) (lf 3424565) (lf 3424565))) (node (node (lf 30238650343447) (lf 8043618180232095678508) (lf 30238650343447) (lf 30238650343447)) (node (lf 96718788214909369626001440) (lf 108862456250390) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1056849) (lf 78069889269774) (lf 1056849) (lf 1056849)) (node (lf 6862873421732043227152) (lf 945864778902454308) (lf 6862873421732043227152) (lf 6862873421732043227152))) (node (node (lf 3490021413) (lf 9371846808334429126708) (lf 3490021413) (lf 3490021413)) (node (lf 14027432077) (lf 141298653233194) (lf 14027432077) (lf 14027432077)) (node (lf 66528305913909) (lf 909808493555531796) (lf 66528305913909) (lf 66528305913909)) (node (lf 8855148807692109463576) (lf 1107996566926999602) (lf 8855148807692109463576) (lf 8855148807692109463576))) (node (node (lf 7583703081) (lf 9371900862525073948744) (lf 7583703081) (lf 7583703081)) (node (lf 48933972369477) (lf 1157555960211685458) (lf 48933972369477) (lf 48933972369477)) (node (lf 69826975227999) (lf 111055640756246) (lf 69826975227999) (lf 69826975227999)) (lf 7822131141761518780444)))) (node (node (node (node (lf 581647) (lf 7822230220953321111580) (lf 581647) (lf 581647)) (node (lf 64324987412517) (lf 9150666037728258162766) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426781003847) (lf 7748272099076415275020) (lf 65426781003847) (lf 65426781003847)) (node (lf 1056881) (lf 115454224252950) (lf 1056881) (lf 1056881))) (node (node (lf 783713206245908618) (lf 9297996769550045495326) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8389107757) (lf 78069889245198) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 76973599424524) (lf 6241820749) (lf 6241820749)) (node (lf 3539277) (lf 135247849619482) (lf 3539277) (lf 3539277))) (node (node (lf 49481915809819) (lf 8043618181331607306286) (lf 49481915809819) (lf 49481915809819)) (node (lf 5637734469) (lf 10805084186) (lf 5637734469) (lf 5637734469)) (node (lf 62129453998121) (lf 909805195020877838) (lf 62129453998121) (lf 62129453998121)) (node (lf 6198817656675055681552) (lf 93466273398826) (lf 6198817656675055681552) (lf 6198817656675055681552))) (node (node (lf 96218878664843) (lf 9371927873127721943092) (lf 96218878664843) (lf 96218878664843)) (node (lf 131405532717199) (lf 111061479538738) (lf 131405532717199) (lf 131405532717199)) (node (lf 139654621749430) (lf 81371645378580) (lf 139654621749430) (lf 139654621749430)) (node (lf 6715425574329711493144) (lf 7748542346939895201862) (lf 6715425574329711493144) (lf 6715425574329711493144)))) (node (node (node (lf 109962438312068) (lf 7822338307344378200092) (lf 109962438312068) (lf 109962438312068)) (node (lf 16577405111) (lf 9372062999808240975958) (lf 16577405111) (lf 16577405111)) (node (lf 1108007568621101254) (lf 76973598752780) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3490065) (lf 108859436351510) (lf 3490065) (lf 3490065))) (node (node (lf 7674638256168252850316) (lf 9372080983420424912926) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4228341791) (lf 1157560353694859278) (lf 4228341791) (lf 4228341791)) (node (lf 6376087631) (lf 9224038647673139658766) (lf 6376087631) (lf 6376087631)) (node (lf 3482023) (lf 135247850012698) (lf 3482023) (lf 3482023))) (node (node (lf 990895282853224588) (lf 9150539919346505515054) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12101532535098593321030) (lf 137449758998554) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 1957999) (lf 891790799330131982) (lf 1957999) (lf 1957999)) (node (lf 9371783738148436525072) (lf 7748542331546732412970) (lf 9371783738148436525072) (lf 9371783738148436525072))) (node (node (lf 11611234445) (lf 9298122883533751631926) (lf 11611234445) (lf 11611234445)) (node (lf 5436448785) (lf 141303216980036) (lf 5436448785) (lf 5436448785)) (node (lf 69827377979451) (lf 7453376399873705295892) (lf 69827377979451) (lf 69827377979451)) (node (lf 8855274908481676066840) (lf 9224444004624952574026) (lf 8855274908481676066840) (lf 8855274908481676066840)))) (node (node (node (lf 95117487743115) (lf 9372026939125384740892) (lf 95117487743115) (lf 95117487743115)) (node (lf 12416524441) (lf 88520081457164) (lf 12416524441) (lf 12416524441)) (node (lf 16711885013) (lf 76972793561100) (lf 16711885013) (lf 16711885013)) (node (lf 3424553) (lf 137447141703702) (lf 3424553) (lf 3424553))) (node (node (lf 99516339658901) (lf 6641611587432091074604) (lf 99516339658901) (lf 99516339658901)) (node (lf 17114325167) (lf 88520619098132) (lf 17114325167) (lf 17114325167)) (node (lf 17114587343) (lf 78068681228302) (lf 17114587343) (lf 17114587343)) (node (lf 3383707) (lf 130849266090020) (lf 3383707) (lf 3383707))) (node (node (lf 1318945) (lf 7527109350565335220276) (lf 1318945) (lf 1318945)) (node (lf 1679437) (lf 141301337702436) (lf 1679437) (lf 1679437)) (node (lf 139654017433774) (lf 1071934784425279502) (lf 139654017433774) (lf 139654017433774)) (node (lf 8855139800492854706200) (lf 7785185330) (lf 8855139800492854706200) (lf 8855139800492854706200))) (node (node (lf 16040452267) (lf 9150566947541339553850) (lf 16040452267) (lf 16040452267)) (node (lf 5772050515) (lf 1126008766681628705) (lf 5772050515) (lf 5772050515)) (node (lf 114852675792889672658288700) (lf 108856348983318) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 9371909843336049639448))) (node (node (node (lf 25840603766799) (lf 7527082316872943042590) (lf 25840603766799) (lf 25840603766799)) (node (lf 138001528610987) (lf 1157555955514064908) (lf 138001528610987) (lf 138001528610987)) (node (lf 138003542139091) (lf 1107962482066341900) (lf 138003542139091) (lf 138003542139091)) (node (lf 3506491) (lf 93466273333274) (lf 3506491) (lf 3506491))) (node (node (lf 3691241495) (lf 8043708252224643252268) (lf 3691241495) (lf 3691241495)) (node (lf 1564833) (lf 141301337702422) (lf 1564833) (lf 1564833)) (node (lf 1827033) (lf 78072305188878) (lf 1827033) (lf 1827033)) (node (lf 8043465042451602014224) (lf 1126008766681628708) (lf 8043465042451602014224) (lf 8043465042451602014224))) (node (node (lf 1491112) (lf 9298077846437966217268) (lf 1491112) (lf 1491112)) (node (lf 61028197556295) (lf 909820594022334506) (lf 61028197556295) (lf 61028197556295)) (node (lf 65978550091828) (lf 1125981278890541076) (lf 65978550091828) (lf 65978550091828)) (node (lf 6641584554839210524696) (lf 115456506216498) (lf 6641584554839210524696) (lf 6641584554839210524696))) (node (node (lf 11879702673) (lf 9298276015816687157320) (lf 11879702673) (lf 11879702673)) (node (lf 64327135158293) (lf 1126015363751493665) (lf 64327135158293) (lf 64327135158293)) (node (lf 115457138711704186097745982) (lf 7784923158) (lf 115457138711704186097745982) (lf 115457138711704186097745982)) (lf 9150296715071022415900)))) (node (node (node (node (lf 11342585989) (lf 6863008536317934354460) (lf 11342585989) (lf 11342585989)) (node (lf 93091568025198314593337364) (lf 8043744303011894837332) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215151174) (lf 666609712141336588) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2105585) (lf 135247849472022) (lf 2105585) (lf 2105585))) (node (node (lf 927837191354310794) (lf 8043699237328807100446) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12685107357) (lf 891801246435426318) (lf 12685107357) (lf 12685107357)) (node (lf 6241755165) (lf 666610811652964366) (lf 6241755165) (lf 6241755165)) (node (lf 3424597) (lf 108858631045146) (lf 3424597) (lf 3424597))) (node (node (lf 51129237069845) (lf 7600959373956556062766) (lf 51129237069845) (lf 51129237069845)) (node (lf 5302198343) (lf 141300800765978) (lf 5302198343) (lf 5302198343)) (node (lf 65977744687144) (lf 78073110609934) (lf 65977744687144) (lf 65977744687144)) (node (lf 6862900443329807499280) (lf 909820588183814186) (lf 6862900443329807499280) (lf 6862900443329807499280))) (node (node (lf 95669055742090) (lf 9372080995515052818484) (lf 95669055742090) (lf 95669055742090)) (node (lf 131406606491791) (lf 141303216980018) (lf 131406606491791) (lf 131406606491791)) (node (lf 66528440393833) (lf 7453250299084138692628) (lf 66528440393833) (lf 66528440393833)) (node (lf 7600869289869380583448) (lf 9224281872839343685702) (lf 7600869289869380583448) (lf 7600869289869380583448)))) (node (node (node (lf 13624254603) (lf 9371864809538799108124) (lf 13624254603) (lf 13624254603)) (node (lf 3825655833) (lf 9298276025712291807322) (lf 3825655833) (lf 3825655833)) (node (lf 5973401625) (lf 765688905285713932) (lf 5973401625) (lf 5973401625)) (node (lf 3424537) (lf 111058459639830) (lf 3424537) (lf 3424537))) (node (node (lf 29139004497941) (lf 7379535391378320605224) (lf 29139004497941) (lf 29139004497941)) (node (lf 8523341879) (lf 88520618442772) (lf 8523341879) (lf 8523341879)) (node (lf 8523604055) (lf 78068681195534) (lf 8523604055) (lf 8523604055)) (node (lf 3424633) (lf 93463052107812) (lf 3424633) (lf 3424633))) (node (node (lf 52228882915351) (lf 8855419035764380090414) (lf 52228882915351) (lf 52228882915351)) (node (lf 118761216090310) (lf 141298653020196) (lf 118761216090310) (lf 118761216090310)) (node (lf 69826438094895) (lf 909805197034340366) (lf 69826438094895) (lf 69826438094895)) (node (lf 9372080975723843518480) (lf 9076707904856236048426) (lf 9372080975723843518480) (lf 9372080975723843518480))) (node (node (lf 1433647) (lf 9372080996614564446262) (lf 1433647) (lf 1433647)) (node (lf 14027448525) (lf 141303753916484) (lf 14027448525) (lf 14027448525)) (node (lf 68177976049722) (lf 9076689878363098628116) (lf 68177976049722) (lf 68177976049722)) (lf 7896107267041817853976))) (node (node (node (lf 95118293082253) (lf 6862963501421172195358) (lf 95118293082253) (lf 95118293082253)) (node (lf 1531963) (lf 141296639705100) (lf 1531963) (lf 1531963)) (node (lf 16711884953) (lf 7305676342096147333132) (lf 16711884953) (lf 16711884953)) (node (lf 3440941) (lf 108856349065242) (lf 3440941) (lf 3440941))) (node (node (lf 117110136316053) (lf 9371729710346070769708) (lf 117110136316053) (lf 117110136316053)) (node (lf 516145) (lf 2416189462) (lf 516145) (lf 516145)) (node (lf 778329) (lf 945833992576516110) (lf 778329) (lf 778329)) (node (lf 3506559) (lf 108856349327396) (lf 3506559) (lf 3506559))) (node (node (lf 270353) (lf 8043618184630142189620) (lf 270353) (lf 270353)) (node (lf 44535388872717) (lf 17247928356) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577380161132323012656) (lf 1125977980356427790) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 6198817661073102192664) (lf 945864778902454322) (lf 6198817661073102192664) (lf 6198817661073102192664))) (node (node (lf 16040452239) (lf 9372026955618059157562) (lf 16040452239) (lf 16040452239)) (node (lf 118211795902611) (lf 141300801011786) (lf 118211795902611) (lf 118211795902611)) (node (lf 16980598973) (lf 130849265893398) (lf 16980598973) (lf 16980598973)) (lf 6346391615862070296604))) (node (node (node (lf 5301985295) (lf 8043591150937750011934) (lf 5301985295) (lf 5301985295)) (node (lf 1126004373065261226) (lf 1125976880844120076) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 138003676356811) (lf 7453376395475658784780) (lf 138003676356811) (lf 138003676356811)) (node (lf 3440961) (lf 111055640870938) (lf 3440961) (lf 3440961))) (node (node (lf 10330573015638421454868) (lf 9298113870836938735660) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1548449) (lf 17247928342) (lf 1548449) (lf 1548449)) (node (lf 1810649) (lf 765690005334343694) (lf 1810649) (lf 1810649)) (node (lf 5829873768000938803216) (lf 1107996566926999588) (lf 5829873768000938803216) (lf 5829873768000938803216))) (node (node (lf 1333096279248805924) (lf 9150512901047276126260) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 61028197523471) (lf 141298653528106) (lf 61028197523471) (lf 61028197523471)) (node (lf 69827109511223) (lf 81368424071188) (lf 69827109511223) (lf 69827109511223)) (node (lf 7895981166252251250712) (lf 137447141703730) (lf 7895981166252251250712) (lf 7895981166252251250712))) (node (node (lf 11879653521) (lf 7896161338824648720460) (lf 11879653521) (lf 11879653521)) (node (lf 102762974726248130400632900) (lf 141303753916520) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 140204578824415) (lf 93463052107798) (lf 140204578824415) (lf 140204578824415)) (lf 8043555121041219354652))))) (node (node (node (node (node (lf 1204357) (lf 8855220867485170778140) (lf 1204357) (lf 1204357)) (node (lf 3624304691) (lf 9372081008709192351820) (lf 3624304691) (lf 3624304691)) (node (lf 120960776315090) (lf 1157562559160598638) (lf 120960776315090) (lf 120960776315090)) (node (lf 9445881521099733975230) (lf 1071950177184858134) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 96217938927759) (lf 9297978755151535980574) (lf 96217938927759) (lf 96217938927759)) (node (lf 4094124077) (lf 141296773808142) (lf 4094124077) (lf 4094124077)) (node (lf 1126021967399051466) (lf 7748542315054057996300) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3408201) (lf 135247849472026) (lf 3408201) (lf 3408201))) (node (node (lf 972878685320454292) (lf 7379508373079091216430) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 1450145) (lf 10804822042) (lf 1450145) (lf 1450145)) (node (lf 2105561) (lf 765690008958222350) (lf 2105561) (lf 2105561)) (node (lf 7379400270195359711248) (lf 1108016358136594468) (lf 7379400270195359711248) (lf 7379400270195359711248))) (node (node (lf 1400875) (lf 9150539922645040398388) (lf 1400875) (lf 1400875)) (node (lf 114912858300559) (lf 1157560355573907498) (lf 114912858300559) (lf 114912858300559)) (node (lf 65978684325942) (lf 765693303332306964) (lf 65978684325942) (lf 65978684325942)) (node (lf 7379481339386699038744) (lf 1126010965704917060) (lf 7379481339386699038744) (lf 7379481339386699038744)))) (node (node (node (lf 11342651537) (lf 8043618171436002656284) (lf 11342651537) (lf 11342651537)) (node (lf 12349513876) (lf 9371927890719907987540) (lf 12349513876) (lf 12349513876)) (node (lf 122609976631495) (lf 76969169567756) (lf 122609976631495) (lf 122609976631495)) (node (lf 3547567) (lf 130849266237462) (lf 3547567) (lf 3547567))) (node (node (lf 10035389090458612408332) (lf 8043744273325080887326) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 12684992669) (lf 1157540562485264398) (lf 12684992669) (lf 12684992669)) (node (lf 14832853149) (lf 7305577264003856629774) (lf 14832853149) (lf 14832853149)) (node (lf 3440993) (lf 115456506216474) (lf 3440993) (lf 3440993))) (node (node (lf 85837127663781805736230924) (lf 8855355985369596788782) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 117661570236615) (lf 130852689133594) (lf 117661570236615) (lf 117661570236615)) (node (lf 16980517037) (lf 945833992576860174) (lf 16980517037) (lf 16980517037)) (node (lf 9297870661063897497616) (lf 1125993373518823466) (lf 9297870661063897497616) (lf 9297870661063897497616))) (node (node (lf 33538124898341) (lf 9371846809433940754486) (lf 33538124898341) (lf 33538124898341)) (node (lf 8781650092566125265038) (lf 108856349327393) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 113643749955257345633878072) (lf 81368424267796) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (node (lf 9371756720948718764056) (lf 1107994367903989830) (lf 9371756720948718764056) (lf 9371756720948718764056)))) (node (node (node (lf 1155085) (lf 9371900838335818137628) (lf 1155085) (lf 1155085)) (node (lf 8120639513) (lf 88520082333708) (lf 8120639513) (lf 8120639513)) (node (lf 5973286937) (lf 1107962482066145292) (lf 5973286937) (lf 5973286937)) (node (lf 3440925) (lf 130849266532374) (lf 3440925) (lf 3440925))) (node (node (lf 46182978256917) (lf 9371783751342576058408) (lf 46182978256917) (lf 46182978256917)) (node (lf 12819325103) (lf 891794094777704468) (lf 12819325103) (lf 12819325103)) (node (lf 14967070935) (lf 78072305074190) (lf 14967070935) (lf 14967070935)) (node (lf 3391869) (lf 93466273333284) (lf 3391869) (lf 3391869))) (node (node (lf 52228882882575) (lf 9372062977818008420398) (lf 52228882882575) (lf 52228882882575)) (node (lf 6040436811) (lf 17247535140) (lf 6040436811) (lf 6040436811)) (node (lf 140203907735727) (lf 945833994053369870) (lf 140203907735727) (lf 140203907735727)) (node (lf 6641530511643681980440) (lf 1071950177588068394) (lf 6641530511643681980440) (lf 6641530511643681980440))) (node (node (lf 11142328850567662002190) (lf 8043708259921224646714) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 14027432081) (lf 1157540566243360838) (lf 14027432081) (lf 14027432081)) (node (lf 139654890217690) (lf 945837293393559572) (lf 139654890217690) (lf 139654890217690)) (lf 9371864807339775852568))) (node (node (node (lf 7526974222789667537028) (lf 6862972508620426952734) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 32439015923739) (lf 891801246301208588) (lf 32439015923739) (lf 32439015923739)) (node (lf 67626072694859) (lf 76970377756684) (lf 67626072694859) (lf 67626072694859)) (node (lf 3506479) (lf 7784923162) (lf 3506479) (lf 3506479))) (node (node (lf 7822230220957683957892) (lf 9297969755648862617644) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 466993) (lf 10805084182) (lf 466993) (lf 466993)) (node (lf 761889) (lf 1125977980355690510) (lf 761889) (lf 761889)) (node (lf 6346364587667236257808) (lf 135247849619492) (lf 6346364587667236257808) (lf 6346364587667236257808))) (node (node (lf 29140078370853) (lf 7896107282434980642868) (lf 29140078370853) (lf 29140078370853)) (node (lf 14832738507) (lf 93469293297706) (lf 14832738507) (lf 14832738507)) (node (lf 1153054011731607728) (lf 81367216078868) (lf 1153054011731607728) (lf 1153054011731607728)) (node (lf 7379409281792660979736) (lf 945866977925742642) (lf 7379409281792660979736) (lf 7379409281792660979736))) (node (node (lf 3288702993) (lf 8855365006862502707272) (lf 3288702993) (lf 3288702993)) (node (lf 119860996235410) (lf 1157560357721391178) (lf 119860996235410) (lf 119860996235410)) (node (lf 69827243729007) (lf 3355738134) (lf 69827243729007) (lf 69827243729007)) (lf 7379409283991684235292)))) (node (node (node (node (lf 1220741) (lf 7379508363183486566428) (lf 1220741) (lf 1220741)) (node (lf 31339638579237) (lf 9371909873022863589454) (lf 31339638579237) (lf 31339638579237)) (node (lf 120960776315028) (lf 639588115316588556) (lf 120960776315028) (lf 120960776315028)) (node (lf 1056895) (lf 4563812374) (lf 1056895) (lf 1056895))) (node (node (lf 113810124955787) (lf 8043618172535514284062) (lf 113810124955787) (lf 113810124955787)) (node (lf 4094074909) (lf 141296773922830) (lf 4094074909) (lf 4094074909)) (node (lf 6241869901) (lf 9224281840953506480140) (lf 6241869901) (lf 6241869901)) (node (lf 3391821) (lf 115454224400410) (lf 3391821) (lf 3391821))) (node (node (lf 50031738740763) (lf 9297969756748374245422) (lf 50031738740763) (lf 50031738740763)) (node (lf 46734412161093) (lf 10804936730) (lf 46734412161093) (lf 46734412161093)) (node (lf 9445732885817342951584) (lf 9224137726864941989902) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 8043483056850111528976) (lf 909820588183666730) (lf 8043483056850111528976) (lf 8043483056850111528976))) (node (node (lf 3892674603) (lf 9150548929844295155764) (lf 3892674603) (lf 3892674603)) (node (lf 131405532717255) (lf 17247535154) (lf 131405532717255) (lf 131405532717255)) (node (lf 136905775308983) (lf 909808493555646484) (lf 136905775308983) (lf 136905775308983)) (node (lf 7895990173451506008088) (lf 130849669234756) (lf 7895990173451506008088) (lf 7895990173451506008088)))) (node (node (node (lf 92369178460292) (lf 9371783744745506291740) (lf 92369178460292) (lf 92369178460292)) (node (lf 65424767508531) (lf 9372062998708729348180) (lf 65424767508531) (lf 65424767508531)) (node (lf 9076798002144061571270) (lf 945832893064855564) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3408145) (lf 945864778902454294) (lf 3408145) (lf 3408145))) (node (node (lf 14026940559) (lf 9298140884738121613342) (lf 14026940559) (lf 14026940559)) (node (lf 1564735) (lf 78073110470670) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 8781316789903305113614) (lf 14832738461) (lf 14832738461)) (node (lf 3539297) (lf 137447141605402) (lf 3539297) (lf 3539297))) (node (node (lf 846764701413179532) (lf 9298086850338686091310) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1646665) (lf 135250735710234) (lf 1646665) (lf 1646665)) (node (lf 1679533) (lf 7453376396575170412558) (lf 1679533) (lf 1679533)) (node (lf 9371765723749927010320) (lf 891806192492920874) (lf 9371765723749927010320) (lf 9371765723749927010320))) (node (node (lf 11068316686594672508940) (lf 7896161326730020814902) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 5436465225) (lf 115454224400417) (lf 5436465225) (lf 5436465225)) (node (lf 140754200232120) (lf 81371645493268) (lf 140754200232120) (lf 140754200232120)) (node (lf 7600896311467144855576) (lf 9224317903835385970762) (lf 7600896311467144855576) (lf 7600896311467144855576)))) (node (node (node (lf 42334217805837) (lf 9150566931048665137180) (lf 42334217805837) (lf 42334217805837)) (node (lf 16711622839) (lf 725157614727577612) (lf 16711622839) (lf 16711622839)) (node (lf 16711885015) (lf 76970377641996) (lf 16711885015) (lf 16711885015)) (node (lf 3408159) (lf 130849669234710) (lf 3408159) (lf 3408159))) (node (node (lf 99516339626131) (lf 9372026945722454507560) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819292319) (lf 141297177133076) (lf 12819292319) (lf 12819292319)) (node (lf 14967038159) (lf 1125977980355657742) (lf 14967038159) (lf 14967038159)) (node (lf 3506557) (lf 108856349179940) (lf 3506557) (lf 3506557))) (node (node (lf 122058542678175) (lf 9297978767246163886132) (lf 122058542678175) (lf 122058542678175)) (node (lf 113263389532298) (lf 141300532297764) (lf 113263389532298) (lf 113263389532298)) (node (lf 139654084812974) (lf 78073111052302) (lf 139654084812974) (lf 139654084812974)) (node (lf 7600761203478323494936) (lf 111055641018418) (lf 7600761203478323494936) (lf 7600761203478323494936))) (node (node (lf 16040468655) (lf 8043735281518988918842) (lf 16040468655) (lf 16040468655)) (node (lf 1728595) (lf 108860309143622) (lf 1728595) (lf 1728595)) (node (lf 139654822838458) (lf 93461307146262) (lf 139654822838458) (lf 139654822838458)) (lf 9371900836136794882072))) (node (node (node (lf 7527046286980976582788) (lf 6715425577628246376478) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 94905178124558541550665754) (lf 945844441829752844) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584825608357357961242) (lf 76972793675788) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3424567) (lf 93463052107802) (lf 3424567) (lf 3424567))) (node (node (lf 47830836387863) (lf 9297996777246626889772) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564861) (lf 141300532297750) (lf 1564861) (lf 1564861)) (node (lf 663585) (lf 891790796242845710) (lf 663585) (lf 663585)) (node (lf 7526956208386795044880) (lf 1071965570347876388) (lf 7526956208386795044880) (lf 7526956208386795044880))) (node (node (lf 12282355881) (lf 7822338320538517733428) (lf 12282355881) (lf 12282355881)) (node (lf 14832738445) (lf 891806189405683745) (lf 14832738445) (lf 14832738445)) (node (lf 68727329169461) (lf 1071938082556788756) (lf 68727329169461) (lf 68727329169461)) (node (lf 9150296712871999160344) (lf 1126010965704917042) (lf 9150296712871999160344) (lf 9150296712871999160344))) (node (node (lf 7583703057) (lf 9371909869724328706120) (lf 7583703057) (lf 7583703057)) (node (lf 51132995625029) (lf 115456506216481) (lf 51132995625029) (lf 51132995625029)) (node (lf 69826975227967) (lf 115454224138262) (lf 69826975227967) (lf 69826975227967)) (lf 7895918118056491204636)))) (node (node (node (node (lf 581655) (lf 7896017197248293535772) (lf 581655) (lf 581655)) (node (lf 64324987412501) (lf 9372026966613175435342) (lf 64324987412501) (lf 64324987412501)) (node (lf 47834326425623) (lf 639588120685297676) (lf 47834326425623) (lf 47834326425623)) (node (lf 2105599) (lf 6979731478) (lf 2105599) (lf 2105599))) (node (node (lf 927828394321764490) (lf 9371783745845017919518) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 8389107741) (lf 88520216051726) (lf 8389107741) (lf 8389107741)) (node (lf 8389369941) (lf 1071933684913651724) (lf 8389369941) (lf 8389369941)) (node (lf 3359055) (lf 137447141310490) (lf 3359055) (lf 3359055))) (node (node (lf 1286173) (lf 8855274920576303972398) (lf 1286173) (lf 1286173)) (node (lf 5637767237) (lf 108862456250394) (lf 5637767237) (lf 5637767237)) (node (lf 66527500509225) (lf 945833992576712718) (lf 66527500509225) (lf 66527500509225)) (node (lf 6346391609265000529936) (lf 1107978974740758570) (lf 6346391609265000529936) (lf 6346391609265000529936))) (node (node (lf 102815948431499) (lf 9150666023434607001652) (lf 102815948431499) (lf 102815948431499)) (node (lf 131406606491847) (lf 141300800766002) (lf 131406606491847) (lf 131406606491847)) (node (lf 136356019486902) (lf 765693303869227028) (lf 136356019486902) (lf 136356019486902)) (node (lf 6862999526919656341528) (lf 909835983359918150) (lf 6862999526919656341528) (lf 6862999526919656341528)))) (node (node (node (lf 109962438312080) (lf 7896125283639350624284) (lf 109962438312080) (lf 109962438312080)) (node (lf 16577454263) (lf 9372081014206750490710) (lf 16577454263) (lf 16577454263)) (node (lf 1777753) (lf 1107962482066112524) (lf 1777753) (lf 1777753)) (node (lf 3522833) (lf 1126008766681628694) (lf 3522833) (lf 3522833))) (node (node (lf 14161191059) (lf 7822230227550390878248) (lf 14161191059) (lf 14161191059)) (node (lf 8523341883) (lf 1157562552718147598) (lf 8523341883) (lf 8523341883)) (node (lf 8523604059) (lf 78067070582798) (lf 8523604059) (lf 8523604059)) (node (lf 3506545) (lf 137447141703706) (lf 3506545) (lf 3506545))) (node (node (lf 8117414157133615890572) (lf 9298113871936450363438) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12101532535098593321028) (lf 137447611514906) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 69826572574799) (lf 9076689875064563744782) (lf 69826572574799) (lf 69826572574799)) (node (lf 8043708236831480463376) (lf 909820590197129258) (lf 8043708236831480463376) (lf 8043708236831480463376))) (node (node (lf 11879686285) (lf 9298140897932261146678) (lf 11879686285) (lf 11879686285)) (node (lf 7583965257) (lf 7785185313) (lf 7583965257) (lf 7583965257)) (node (lf 68727731871803) (lf 7748524305053594992660) (lf 68727731871803) (lf 68727731871803)) (node (lf 9297996766251510611992) (lf 1126010965705261130) (lf 9297996766251510611992) (lf 9297996766251510611992)))) (node (node (node (lf 95118293049483) (lf 9372080982320913285148) (lf 95118293049483) (lf 95118293049483)) (node (lf 16711622825) (lf 76968028749836) (lf 16711622825) (lf 16711622825)) (node (lf 14564368537) (lf 76973598867468) (lf 14564368537) (lf 14564368537)) (node (lf 3457321) (lf 93461307228186) (lf 3457321) (lf 3457321))) (node (node (lf 117108525703317) (lf 7600842279266732589100) (lf 117108525703317) (lf 117108525703317)) (node (lf 17114325151) (lf 141297177231380) (lf 17114325151) (lf 17114325151)) (node (lf 14966972575) (lf 78069889187854) (lf 14966972575) (lf 14966972575)) (node (lf 3408255) (lf 7785037860) (lf 3408255) (lf 3408255))) (node (node (lf 270367) (lf 7600896326860307644468) (lf 270367) (lf 270367)) (node (lf 44535388921925) (lf 6979616801) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856913489) (lf 9076870019049658892302) (lf 62129856913489) (lf 62129856913489)) (node (lf 9150287705672744402968) (lf 135247849619506) (lf 9150287705672744402968) (lf 9150287705672744402968))) (node (node (lf 131403384971407) (lf 9298140900131284402234) (lf 131403384971407) (lf 131403384971407)) (node (lf 6040485971) (lf 1157562556476244038) (lf 6040485971) (lf 6040485971)) (node (lf 14020102025499227422780) (lf 111055640674326) (lf 14020102025499227422780) (lf 14020102025499227422780)) (lf 9372026936926361485336))) (node (node (node (lf 43432789811215) (lf 7600869293167915466782) (lf 43432789811215) (lf 43432789811215)) (node (lf 104466222637226) (lf 88520082227212) (lf 104466222637226) (lf 104466222637226)) (node (lf 138003542139083) (lf 1125976880844259340) (lf 138003542139083) (lf 138003542139083)) (node (lf 3522875) (lf 1125993373518610458) (lf 3522875) (lf 3522875))) (node (node (lf 5838725143) (lf 8855364991469339918380) (lf 5838725143) (lf 5838725143)) (node (lf 2105535) (lf 17247830038) (lf 2105535) (lf 2105535)) (node (lf 1827025) (lf 78073110495246) (lf 1827025) (lf 1827025)) (node (lf 8855121781696298680336) (lf 945866977925742628) (lf 8855121781696298680336) (lf 8855121781696298680336))) (node (node (lf 1491118) (lf 9371864822732938641460) (lf 1491118) (lf 1491118)) (node (lf 43435743043599) (lf 909820591874850858) (lf 43435743043599) (lf 43435743043599)) (node (lf 68177573347380) (lf 81366276587540) (lf 68177573347380) (lf 68177573347380)) (node (lf 6862963498122637312024) (lf 1108000964973576242) (lf 6862963498122637312024) (lf 6862963498122637312024))) (node (node (lf 16174686383) (lf 9372062992111659581512) (lf 16174686383) (lf 16174686383)) (node (lf 48933972254741) (lf 1157562557281550418) (lf 48933972254741) (lf 48933972254741)) (node (lf 115457138711701987074490430) (lf 135247849357334) (lf 115457138711701987074490430) (lf 115457138711701987074490430)) (lf 9297870667660967264284)))) (node (node (node (node (lf 13490069637) (lf 8043600157037493141532) (lf 13490069637) (lf 13490069637)) (node (lf 93091568025198314593222676) (lf 9298122900026426048596) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103367511432038939215052822) (lf 666609714020384780) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3416479) (lf 137447141163030) (lf 3416479) (lf 3416479))) (node (node (lf 10035244966473436872716) (lf 8043708244528061857822) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 16980091067) (lf 1157533965415399438) (lf 16980091067) (lf 16980091067)) (node (lf 8389369885) (lf 666610811921399822) (lf 8389369885) (lf 8389369885)) (node (lf 3359063) (lf 108859436351514) (lf 3359063) (lf 3359063))) (node (node (lf 33537051025421) (lf 7822320302841473335342) (lf 33537051025421) (lf 33537051025421)) (node (lf 5839069255) (lf 115459526115354) (lf 5839069255) (lf 5839069255)) (node (lf 2072817) (lf 1107963581577969678) (lf 2072817) (lf 2072817)) (node (lf 7379409277394614468624) (lf 945849385739649066) (lf 7379409277394614468624) (lf 7379409277394614468624))) (node (node (lf 102266125508746) (lf 7379535399074901999670) (lf 102266125508746) (lf 102266125508746)) (node (lf 8781650092566125297862) (lf 17247928370) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 66528440393817) (lf 7748398204264028389396) (lf 66528440393817) (lf 66528440393817)) (node (lf 7822230218754297856024) (lf 945864781184254022) (lf 7822230218754297856024) (lf 7822230218754297856024)))) (node (node (node (lf 11476787339) (lf 8043708243428550230044) (lf 11476787339) (lf 11476787339)) (node (lf 3825639449) (lf 9372063002007264231514) (lf 3825639449) (lf 3825639449)) (node (lf 5973385289) (lf 76969169600524) (lf 5973385289) (lf 5973385289)) (node (lf 3473689) (lf 1126010965704917014) (lf 3473689) (lf 3473689))) (node (node (lf 46731190542357) (lf 8043618178033072422952) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228243487) (lf 765700457271476244) (lf 4228243487) (lf 4228243487)) (node (lf 6376054815) (lf 78069889155086) (lf 6376054815) (lf 6376054815)) (node (lf 3449251) (lf 891806189405683748) (lf 3449251) (lf 3449251))) (node (node (lf 34636696870927) (lf 9371927869829187059758) (lf 34636696870927) (lf 34636696870927)) (node (lf 1663051) (lf 3355738145) (lf 1663051) (lf 1663051)) (node (lf 69276749652014) (lf 8781559984283183562766) (lf 69276749652014) (lf 69276749652014)) (node (lf 5829873772398985314328) (lf 9224281857446180896810) (lf 5829873772398985314328) (lf 5829873772398985314328))) (node (node (lf 61026184060971) (lf 8855337977568157040698) (lf 61026184060971) (lf 61026184060971)) (node (lf 14027448521) (lf 141304022384708) (lf 14027448521) (lf 14027448521)) (node (lf 69277487677498) (lf 9224263830953043476500) (lf 69277487677498) (lf 69277487677498)) (lf 9298059816646293913624))) (node (node (node (lf 112710479126669) (lf 7379472335485979164702) (lf 112710479126669) (lf 112710479126669)) (node (lf 33539064487963) (lf 765700456734605324) (lf 33539064487963) (lf 33539064487963)) (node (lf 1794139) (lf 7748398199865981878284) (lf 1794139) (lf 1794139)) (node (lf 3457325) (lf 111055640756250) (lf 3457325) (lf 3457325))) (node (node (lf 6641530511650192507012) (lf 6862999537914772619308) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 516129) (lf 10804822038) (lf 516129) (lf 516129)) (node (lf 778321) (lf 78072305106958) (lf 778321) (lf 778321)) (node (lf 3539327) (lf 111055641018404) (lf 3539327) (lf 3539327))) (node (node (lf 1319071) (lf 9150422829054728552500) (lf 1319071) (lf 1319071)) (node (lf 12249052440094493458500) (lf 141303753916452) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 111225898279995991730552880) (lf 9224480000436622770190) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (node (lf 6346391613663047041048) (lf 1071965570347876402) (lf 6346391613663047041048) (lf 6346391613663047041048))) (node (node (lf 8781505959783715651726) (lf 9298276008120105762874) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 120410819158163) (lf 1071967769371164705) (lf 120410819158163) (lf 120410819158163)) (node (lf 139105067049149) (lf 7784841238) (lf 139105067049149) (lf 139105067049149)) (lf 6420178592157042720796))) (node (node (node (lf 43433863667727) (lf 9150395795362336374814) (lf 43433863667727) (lf 43433863667727)) (node (lf 137451571470506) (lf 1125988426924900364) (lf 137451571470506) (lf 137451571470506)) (node (lf 138003407855819) (lf 7748524300655548481548) (lf 138003407855819) (lf 138003407855819)) (node (lf 3473729) (lf 115454224252954) (lf 3473729) (lf 3473729))) (node (node (lf 84628054252200188107210772) (lf 9371900847131911159852) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 2105533) (lf 141303753916438) (lf 2105533) (lf 2105533)) (node (lf 1810641) (lf 765690006542303246) (lf 1810641) (lf 1810641)) (node (lf 6198808649475800924176) (lf 1126010965704917028) (lf 6198808649475800924176) (lf 6198808649475800924176))) (node (node (lf 1333122668064800809) (lf 9371873829932193398836) (lf 1333122668064800809) (lf 1333122668064800809)) (node (lf 61029271330831) (lf 1157555957527330858) (lf 61029271330831) (lf 61029271330831)) (node (lf 66528440148023) (lf 891794094777647124) (lf 66528440148023) (lf 66528440148023)) (node (lf 8043555118842196099096) (lf 1126035154961088562) (lf 8043555118842196099096) (lf 8043555118842196099096))) (node (node (lf 16174686377) (lf 9298113888429124780108) (lf 16174686377) (lf 16174686377)) (node (lf 102762089264516544363790356) (lf 141304022384744) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140204578824383) (lf 891806189405683734) (lf 140204578824383) (lf 140204578824383)) (lf 9297933718055750565916))))) (node (node (node (node (node (lf 1204363) (lf 9297942725255005323292) (lf 1204363) (lf 1204363)) (node (lf 3892740147) (lf 7896161339924160348238) (lf 3892740147) (lf 3892740147)) (node (lf 990910679573217428) (lf 141303753916532) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 9445881521099197104318) (lf 93466273333270) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 113810124972175) (lf 7527109338470707314718) (lf 113810124972175) (lf 113810124972175)) (node (lf 4094124061) (lf 88520215707662) (lf 4094124061) (lf 4094124061)) (node (lf 1126020867820241098) (lf 8781559983183671934988) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3424585) (lf 137447141163034) (lf 3424585) (lf 3424585))) (node (node (lf 32437673631771) (lf 7527082325669036064814) (lf 32437673631771) (lf 32437673631771)) (node (lf 2105521) (lf 93469293232154) (lf 2105521) (lf 2105521)) (node (lf 1777825) (lf 8781415869095107444750) (lf 1777825) (lf 1777825)) (node (lf 7600761199080276983824) (lf 1126030756914511908) (lf 7600761199080276983824) (lf 7600761199080276983824))) (node (node (lf 32438747504683) (lf 9298113875234985246772) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405666967751) (lf 1125993376136511530) (lf 131405666967751) (lf 131405666967751)) (node (lf 69277219209270) (lf 81367216193556) (lf 69277219209270) (lf 69277219209270)) (node (lf 7527055291976643887128) (lf 115456506216516) (lf 7527055291976643887128) (lf 7527055291976643887128)))) (node (node (node (lf 13490135185) (lf 8855274910680699322396) (lf 13490135185) (lf 13490135185)) (node (lf 12617949332) (lf 9298239993616737894484) (lf 12617949332) (lf 12617949332)) (node (lf 135804653068499) (lf 76970377527308) (lf 135804653068499) (lf 135804653068499)) (node (lf 3358983) (lf 7785185302) (lf 3358983) (lf 3358983))) (node (node (lf 9731956877) (lf 9298122870339612098590) (lf 9731956877) (lf 9731956877)) (node (lf 16980091053) (lf 141296774479886) (lf 16980091053) (lf 16980091053)) (node (lf 14832804045) (lf 7453151216593801478158) (lf 14832804045) (lf 14832804045)) (node (lf 3473761) (lf 1126015363751493658) (lf 3473761) (lf 3473761))) (node (node (lf 103914386137229) (lf 9298077843139431333934) (lf 103914386137229) (lf 103914386137229)) (node (lf 13826064583) (lf 141303216979994) (lf 13826064583) (lf 13826064583)) (node (lf 16174915757) (lf 78073110757390) (lf 16174915757) (lf 16174915757)) (node (lf 6862963493724590800912) (lf 7453376411968333201450) (lf 6862963493724590800912) (lf 6862963493724590800912))) (node (node (lf 24741897609229) (lf 7896134305132256542774) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092016033906830) (lf 108862456250436) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140754200477912) (lf 891794094777843732) (lf 140754200477912) (lf 140754200477912)) (node (lf 9297978751853001097240) (lf 1071965570750857286) (lf 9297978751853001097240) (lf 9297978751853001097240)))) (node (node (node (lf 24740957921293) (lf 8043744272225569259548) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416639157) (lf 17247830049) (lf 12416639157) (lf 12416639157)) (node (lf 8120901657) (lf 1125976880844062732) (lf 8120901657) (lf 8120901657)) (node (lf 3473693) (lf 7785480214) (lf 3473693) (lf 3473693))) (node (node (lf 86321931657363) (lf 9371846801737359360040) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819325087) (lf 891794098737430548) (lf 12819325087) (lf 12819325087)) (node (lf 14967070927) (lf 1071934784021905422) (lf 14967070927) (lf 14967070927)) (node (lf 3416479) (lf 1107978974740693028) (lf 3416479) (lf 3416479))) (node (node (lf 86441664369572614550765582) (lf 9372080992216517935150) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 120410416455883) (lf 108856349065249) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507191861423) (lf 8781596013080202592270) (lf 132507191861423) (lf 132507191861423)) (node (lf 6862891440528599253016) (lf 1125993373519216682) (lf 6862891440528599253016) (lf 6862891440528599253016))) (node (node (lf 11879702699) (lf 9298086856935755857978) (lf 11879702699) (lf 11879702699)) (node (lf 16174948553) (lf 108858631045153) (lf 16174948553) (lf 16174948553)) (node (lf 139654890217658) (lf 9224317874148572020756) (lf 139654890217658) (lf 139654890217658)) (lf 7896134288639582126104))) (node (node (node (lf 7527046280383705464964) (lf 7822203200455068467230) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 67623924949035) (lf 891789700690919436) (lf 67623924949035) (lf 67623924949035)) (node (lf 50033349713947) (lf 891789696731332620) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522863) (lf 135247849357338) (lf 3522863) (lf 3522863))) (node (node (lf 7822230220957885309060) (lf 9371756731943835041836) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 466977) (lf 8657600534) (lf 466977) (lf 466977)) (node (lf 1056857) (lf 765690004797423630) (lf 1056857) (lf 1056857)) (node (lf 6420151563962208682000) (lf 137447141310500) (lf 6420151563962208682000) (lf 6420151563962208682000))) (node (node (lf 2953117733) (lf 9150485879449511854132) (lf 2953117733) (lf 2953117733)) (node (lf 121509793849485) (lf 141298653085738) (lf 121509793849485) (lf 121509793849485)) (node (lf 68727597867093) (lf 81368424038420) (lf 68727597867093) (lf 68727597867093)) (node (lf 7895918115857467949080) (lf 1071967769371164722) (lf 7895918115857467949080) (lf 7895918115857467949080))) (node (node (lf 7583703085) (lf 9371873840927309676616) (lf 7583703085) (lf 7583703085)) (node (lf 119861130453138) (lf 1126010965704917025) (lf 119861130453138) (lf 119861130453138)) (node (lf 69827243663455) (lf 4563697686) (lf 69827243663455) (lf 69827243663455)) (lf 7526983236581629083676)))) (node (node (node (node (lf 10000375941) (lf 7527082315773431414812) (lf 10000375941) (lf 10000375941)) (node (lf 33538661834789) (lf 9298140911126400680014) (lf 33538661834789) (lf 33538661834789)) (node (lf 1761367) (lf 639588116256112652) (lf 1761367) (lf 1761367)) (node (lf 1056893) (lf 108856349179926) (lf 1056893) (lf 1056893))) (node (node (lf 113811198697611) (lf 8855274911780210950174) (lf 113811198697611) (lf 113811198697611)) (node (lf 8389107765) (lf 1157518572252381198) (lf 8389107765) (lf 8389107765)) (node (lf 8389369947) (lf 8781596011980690964492) (lf 8389369947) (lf 8389369947)) (node (lf 3457357) (lf 6979878938) (lf 3457357) (lf 3457357))) (node (node (lf 31887850700827) (lf 9371756733043346669614) (lf 31887850700827) (lf 31887850700827)) (node (lf 46184589230149) (lf 8657453082) (lf 46184589230149) (lf 46184589230149)) (node (lf 66528037642313) (lf 78069889384462) (lf 66528037642313) (lf 66528037642313)) (node (lf 9150287701274697891856) (lf 945849385739501610) (lf 9150287701274697891856) (lf 9150287701274697891856))) (node (node (lf 3892690987) (lf 9298122882434240004148) (lf 3892690987) (lf 3892690987)) (node (lf 113813078204559) (lf 108862456250418) (lf 113813078204559) (lf 113813078204559)) (node (lf 140204310192311) (lf 945837291111481364) (lf 140204310192311) (lf 140204310192311)) (node (lf 8043564126041450856472) (lf 1108016358136594500) (lf 8043564126041450856472) (lf 8043564126041450856472)))) (node (node (node (lf 109961364504708) (lf 7896107269240841109532) (lf 109961364504708) (lf 109961364504708)) (node (lf 65424633258007) (lf 9372081013107238862932) (lf 65424633258007) (lf 65424633258007)) (node (lf 999917878962176198) (lf 76972793446412) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3440913) (lf 108858631045142) (lf 3440913) (lf 3440913))) (node (node (lf 11879456909) (lf 9371927861033094037534) (lf 11879456909) (lf 11879456909)) (node (lf 4228341815) (lf 88520216444942) (lf 4228341815) (lf 4228341815)) (node (lf 16980353181) (lf 666610817961197582) (lf 16980353181) (lf 16980353181)) (node (lf 3441009) (lf 130849669234714) (lf 3441009) (lf 3441009))) (node (node (lf 990879889489035404) (lf 9371873826633658515502) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 57729259987013) (lf 141303753916442) (lf 57729259987013) (lf 57729259987013)) (node (lf 16980222125) (lf 7748524301755060109326) (lf 16980222125) (lf 16980222125)) (node (lf 8043618164838932889616) (lf 9076689890457726533674) (lf 8043618164838932889616) (lf 8043618164838932889616))) (node (node (lf 11879686315) (lf 9298113876334496874550) (lf 11879686315) (lf 11879686315)) (node (lf 5436465169) (lf 141301337702468) (lf 5436465169) (lf 5436465169)) (node (lf 2056315) (lf 1125981278890770452) (lf 2056315) (lf 2056315)) (node (lf 7896044216647034552344) (lf 111058459885642) (lf 7896044216647034552344) (lf 7896044216647034552344)))) (node (node (node (lf 24191134990349) (lf 9298140883638609985564) (lf 24191134990349) (lf 24191134990349)) (node (lf 12416622761) (lf 725160913262510092) (lf 12416622761) (lf 12416622761)) (node (lf 14564384921) (lf 891789696731217932) (lf 14564384921) (lf 14564384921)) (node (lf 3490079) (lf 1126030756914511894) (lf 3490079) (lf 3490079))) (node (node (lf 117108525670547) (lf 9372062974519473537064) (lf 117108525670547) (lf 117108525670547)) (node (lf 17114325175) (lf 1157555956050935828) (lf 17114325175) (lf 17114325175)) (node (lf 17114587351) (lf 78067741704206) (lf 17114587351) (lf 17114587351)) (node (lf 3539325) (lf 111055640870948) (lf 3539325) (lf 3539325))) (node (node (lf 999903581619609742) (lf 9371765743541136310324) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 119860459298954) (lf 111061479538724) (lf 119860459298954) (lf 119860459298954)) (node (lf 131957436039342) (lf 1107963581578412046) (lf 131957436039342) (lf 131957436039342)) (node (lf 7895909108658213191704) (lf 115454224400434) (lf 7895909108658213191704) (lf 7895909108658213191704))) (node (node (lf 12819226795) (lf 9371900854828492554298) (lf 12819226795) (lf 12819226795)) (node (lf 50033618231379) (lf 141300532674630) (lf 50033618231379) (lf 50033618231379)) (node (lf 2072701) (lf 3355656214) (lf 2072701) (lf 2072701)) (lf 8043744270026546003992))) (node (node (node (lf 1171471) (lf 6862999530218191224862) (lf 1171471) (lf 1171471)) (node (lf 94905178124558541550600218) (lf 1157540562351046668) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608357357895706) (lf 1071933684510507020) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3522871) (lf 891806189405683738) (lf 3522871) (lf 3522871))) (node (node (lf 3691192343) (lf 7822320301741961707564) (lf 3691192343) (lf 3691192343)) (node (lf 1564857) (lf 111055640731670) (lf 1564857) (lf 1564857)) (node (lf 106390194915959185433296928) (lf 909805195020763150) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 7600743184681767469072) (lf 108859436351524) (lf 7600743184681767469072) (lf 7600743184681767469072))) (node (node (lf 12215238824) (lf 7896125296833490157620) (lf 12215238824) (lf 12215238824)) (node (lf 990906280989769868) (lf 891806195512819754) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 68177774944340) (lf 81371645263892) (lf 68177774944340) (lf 68177774944340)) (node (lf 9297870665461944008728) (lf 115455700910130) (lf 9297870665461944008728) (lf 9297870665461944008728))) (node (node (lf 11879702701) (lf 9150566955237920948296) (lf 11879702701) (lf 11879702701)) (node (lf 64327135158341) (lf 141301337981010) (lf 64327135158341) (lf 64327135158341)) (node (lf 115457138711704186634747966) (lf 6979616790) (lf 115457138711704186634747966) (lf 115457138711704186634747966)) (lf 8043492070646436053020)))) (node (node (node (node (lf 144040721039374) (lf 8043591149838238384156) (lf 144040721039374) (lf 144040721039374)) (node (lf 64325524299813) (lf 9372062995410194464846) (lf 64325524299813) (lf 64325524299813)) (node (lf 65426781003799) (lf 9076437672385918910476) (lf 65426781003799) (lf 65426781003799)) (node (lf 2105597) (lf 130849266090006) (lf 2105597) (lf 2105597))) (node (node (lf 927837190414786698) (lf 7600959365160463040542) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12685107381) (lf 141296774184974) (lf 12685107381) (lf 12685107381)) (node (lf 6241820701) (lf 9076870017950147264524) (lf 6241820701) (lf 6241820701)) (node (lf 3539279) (lf 909835981346619418) (lf 3539279) (lf 3539279))) (node (node (lf 15944730714125) (lf 9297996778346138517550) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630279) (lf 141300532297754) (lf 1630279) (lf 1630279)) (node (lf 65978214719560) (lf 78072305303566) (lf 65978214719560) (lf 65978214719560)) (node (lf 6420178585559972954128) (lf 1125993373518676010) (lf 6420178585559972954128) (lf 6420178585559972954128))) (node (node (lf 102816082649227) (lf 9372026952319524274228) (lf 102816082649227) (lf 102816082649227)) (node (lf 122609439662223) (lf 115459526115378) (lf 122609439662223) (lf 122609439662223)) (node (lf 1144050661371592886) (lf 765693305077186580) (lf 1144050661371592886) (lf 1144050661371592886)) (node (lf 7379508360984463310872) (lf 909835984165224518) (lf 7379508360984463310872) (lf 7379508360984463310872)))) (node (node (node (lf 9597722763) (lf 8043699236229295472668) (lf 9597722763) (lf 9597722763)) (node (lf 135252682408119) (lf 9298239996915272777818) (lf 135252682408119) (lf 135252682408119)) (node (lf 5973401685) (lf 1125976880844029964) (lf 5973401685) (lf 5973401685)) (node (lf 3375385) (lf 945866977925742614) (lf 3375385) (lf 3375385))) (node (node (lf 14094074003) (lf 7896017203845363302440) (lf 14094074003) (lf 14094074003)) (node (lf 4228309039) (lf 88520618328084) (lf 4228309039) (lf 4228309039)) (node (lf 6376087583) (lf 78067741671438) (lf 6376087583) (lf 6376087583)) (node (lf 3539313) (lf 1126035154961088538) (lf 3539313) (lf 3539313))) (node (node (lf 17044242358287) (lf 9371900848231422787630) (lf 17044242358287) (lf 17044242358287)) (node (lf 14027399367) (lf 141304022384666) (lf 14027399367) (lf 14027399367)) (node (lf 69826572574767) (lf 9224263827654508593166) (lf 69826572574767) (lf 69826572574767)) (node (lf 7896161305839299887120) (lf 8781559999676346351658) (lf 7896161305839299887120) (lf 7896161305839299887120))) (node (node (lf 12684992653) (lf 9372026953419035902006) (lf 12684992653) (lf 12684992653)) (node (lf 5436416017) (lf 10805477444) (lf 5436416017) (lf 5436416017)) (node (lf 69827243499579) (lf 8781541973183208931348) (lf 69827243499579) (lf 69827243499579)) (node (lf 9371783742546483036184) (lf 1071972167820623954) (lf 9371783742546483036184) (lf 9371783742546483036184)))) (node (node (node (lf 112710479093899) (lf 6641584558137745408030) (lf 112710479093899) (lf 112710479093899)) (node (lf 16711622809) (lf 88520081489932) (lf 16711622809) (lf 16711622809)) (node (lf 16711885001) (lf 1107962482066227212) (lf 16711885001) (lf 16711885001)) (node (lf 3506473) (lf 3355738138) (lf 3506473) (lf 3506473))) (node (node (lf 99516071190661) (lf 8855220876281263800364) (lf 99516071190661) (lf 99516071190661)) (node (lf 516157) (lf 1125988427461771284) (lf 516157) (lf 516157)) (node (lf 17114587295) (lf 891790796242763790) (lf 17114587295) (lf 17114587295)) (node (lf 3441023) (lf 135247849472036) (lf 3441023) (lf 3441023))) (node (node (lf 270365) (lf 7822257255745224917044) (lf 270365) (lf 270365)) (node (lf 51132458688581) (lf 17247830052) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129856913457) (lf 9224443971639603740686) (lf 62129856913457) (lf 62129856913457)) (node (lf 9297861658262689251352) (lf 137447141310514) (lf 9297861658262689251352) (lf 9297861658262689251352))) (node (node (lf 12819226767) (lf 9371927876426256826426) (lf 12819226767) (lf 12819226767)) (node (lf 6040502355) (lf 945866983227408458) (lf 6040502355) (lf 6040502355)) (node (lf 14020102025498824769596) (lf 115454224056342) (lf 14020102025498824769596) (lf 14020102025498824769596)) (lf 9372080980121890029592))) (node (node (node (lf 43433863553039) (lf 7822230222052832739358) (lf 43433863553039) (lf 43433863553039)) (node (lf 1126004373065261226) (lf 141296640360460) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 122610245066955) (lf 891789696731480076) (lf 122610245066955) (lf 122610245066955)) (node (lf 3375425) (lf 4563812378) (lf 3375425) (lf 3375425))) (node (node (lf 47832447049751) (lf 9371873825534146887724) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548473) (lf 141303216979990) (lf 1548473) (lf 1548473)) (node (lf 2105567) (lf 1107963581577854990) (lf 2105567) (lf 2105567)) (node (lf 9150269686876188377104) (lf 111057654333476) (lf 9150269686876188377104) (lf 9150269686876188377104))) (node (node (lf 1384489) (lf 7822347327737772490804) (lf 1384489) (lf 1384489)) (node (lf 52232104534031) (lf 1157536166317735978) (lf 52232104534031) (lf 52232104534031)) (node (lf 2023543) (lf 765693303332225044) (lf 2023543) (lf 2023543)) (node (lf 7527046284777389129752) (lf 1126015363751493682) (lf 7527046284777389129752) (lf 7527046284777389129752))) (node (node (lf 11879686313) (lf 9372081006510169096264) (lf 11879686313) (lf 11879686313)) (node (lf 51132995510293) (lf 141303216980072) (lf 51132995510293) (lf 51132995510293)) (node (lf 140204578889967) (lf 137447141048342) (lf 140204578889967) (lf 140204578889967)) (lf 9371657643955939688476)))) (node (node (node (node (lf 11342651525) (lf 7527109337371195686940) (lf 11342651525) (lf 11342651525)) (node (lf 103366442524820) (lf 9371909876321398472788) (lf 103366442524820) (lf 103366442524820)) (node (lf 119311441748167) (lf 76967558955020) (lf 119311441748167) (lf 119311441748167)) (node (lf 3449251) (lf 108856349327382) (lf 3449251) (lf 3449251))) (node (node (lf 10035389081661512728588) (lf 7896161313535881281566) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 12685058221) (lf 909815644944941070) (lf 12685058221) (lf 12685058221)) (node (lf 14832853205) (lf 666610812592488462) (lf 14832853205) (lf 14832853205)) (node (lf 3359067) (lf 1107994367903711258) (lf 3359067) (lf 3359067))) (node (node (lf 51129237069837) (lf 8855337970971087274030) (lf 51129237069837) (lf 51129237069837)) (node (lf 5839118407) (lf 141301337702426) (lf 5839118407) (lf 5839118407)) (node (lf 1974477) (lf 1125977980355887118) (lf 1974477) (lf 1974477)) (node (lf 7526983229984559317008) (lf 93465468239914) (lf 7526983229984559317008) (lf 7526983229984559317008))) (node (node (lf 102266259726474) (lf 8043618185729653817398) (lf 102266259726474) (lf 102266259726474)) (node (lf 8191291231262545068174) (lf 141303753916466) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 66528440295481) (lf 765693308298412052) (lf 66528440295481) (lf 66528440295481)) (node (lf 7896017195049270280216) (lf 9076743949046417866822) (lf 7896017195049270280216) (lf 7896017195049270280216)))) (node (node (node (lf 13624270987) (lf 7896161312436369653788) (lf 13624270987) (lf 13624270987)) (node (lf 8120639541) (lf 9372063014101892137072) (lf 8120639541) (lf 8120639541)) (node (lf 8120901717) (lf 76970377560076) (lf 8120901717) (lf 8120901717)) (node (lf 3490073) (lf 1071972167417741334) (lf 3490073) (lf 3490073))) (node (node (lf 46732801155093) (lf 8855274917277769089064) (lf 46732801155093) (lf 46732801155093)) (node (lf 8523341871) (lf 1157518572655034388) (lf 8523341871) (lf 8523341871)) (node (lf 8523604047) (lf 891790796242731022) (lf 8523604047) (lf 8523604047)) (node (lf 3473785) (lf 909820588183601188) (lf 3473785) (lf 3473785))) (node (node (lf 52228882915343) (lf 9150666020136072118318) (lf 52228882915343) (lf 52228882915343)) (node (lf 50033081294923) (lf 10804936740) (lf 50033081294923) (lf 50033081294923)) (node (lf 61580100878382) (lf 909805197839646734) (lf 61580100878382) (lf 61580100878382)) (node (lf 6198808653873847435288) (lf 8781596028473365381162) (lf 6198808653873847435288) (lf 6198808653873847435288))) (node (node (lf 61027123585067) (lf 9150485882748046737466) (lf 61027123585067) (lf 61027123585067)) (node (lf 16174948559) (lf 1157536168196784198) (lf 16174948559) (lf 16174948559)) (node (lf 140204713140411) (lf 7748542319452104507412) (lf 140204713140411) (lf 140204713140411)) (lf 9371846792941266337816))) (node (node (node (lf 112711552835717) (lf 7527046288075924013086) (lf 112711552835717) (lf 112711552835717)) (node (lf 67624059232283) (lf 88520081833996) (lf 67624059232283) (lf 67624059232283)) (node (lf 52232909905995) (lf 765688910251900940) (lf 52232909905995) (lf 52232909905995)) (node (lf 3506477) (lf 115454224138266) (lf 3506477) (lf 3506477))) (node (node (lf 7822122132367603810436) (lf 7379508371979579588652) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 499769) (lf 93461307203606) (lf 499769) (lf 499769)) (node (lf 778273) (lf 1071934784021938190) (lf 778273) (lf 778273)) (node (lf 5756068777307456864272) (lf 115454224400420) (lf 5756068777307456864272) (lf 5756068777307456864272))) (node (node (lf 1319069) (lf 9297996781644673400884) (lf 1319069) (lf 1319069)) (node (lf 12249052440094493458444) (lf 137449758998564) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 13577380161131920359472) (lf 81365605466132) (lf 13577380161131920359472) (lf 13577380161131920359472)) (node (lf 6420178589958019465240) (lf 108859436351538) (lf 6420178589958019465240) (lf 6420178589958019465240))) (node (node (lf 3288719405) (lf 9372062984415078187066) (lf 3288719405) (lf 3288719405)) (node (lf 120410953375891) (lf 1157555959674814538) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980353213) (lf 135247849275414) (lf 16980353213) (lf 16980353213)) (lf 6641539521041959993372))) (node (node (node (lf 87420906365067) (lf 9371756724247253647390) (lf 87420906365067) (lf 87420906365067)) (node (lf 137451705688234) (lf 1157562552583929868) (lf 137451705688234) (lf 137451705688234)) (node (lf 9224371956933029675210) (lf 891789699818504204) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3506497) (lf 6979731482) (lf 3506497) (lf 3506497))) (node (node (lf 10330573028833030774806) (lf 9298122878036193493036) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1515697) (lf 137449758998550) (lf 1515697) (lf 1515697)) (node (lf 2105565) (lf 7305676343195658960910) (lf 2105565) (lf 2105565)) (node (lf 6420169578360718196752) (lf 1071972167417741348) (lf 6420169578360718196752) (lf 6420169578360718196752))) (node (node (lf 10920940896786848227364) (lf 7896161325630509187124) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 100949364644900102929465414) (lf 93466273333281) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826975031351) (lf 1071938082556821524) (lf 69826975031351) (lf 69826975031351)) (node (lf 9371720692151699734552) (lf 108859436351556) (lf 9371720692151699734552) (lf 9371720692151699734552))) (node (node (lf 16174686353) (lf 9371900864724097204300) (lf 16174686353) (lf 16174686353)) (node (lf 102762974726248130400632852) (lf 141303217029230) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140204310388959) (lf 909820588183601174) (lf 140204310388959) (lf 140204310388959)) (lf 6641611578635998052380))))) (node (node (node (node (node (lf 9799024772) (lf 9371729701549977747484) (lf 9799024772) (lf 9799024772)) (node (lf 3892756531) (lf 9371900865823608832078) (lf 3892756531) (lf 3892756531)) (node (lf 118761551708308) (lf 141304022384756) (lf 118761551708308) (lf 118761551708308)) (node (lf 9445881518900173848766) (lf 1107978974740693014) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 113811198713999) (lf 7600896314765679738910) (lf 113811198713999) (lf 113811198713999)) (node (lf 8389107771) (lf 78067741761550) (lf 8389107771) (lf 8389107771)) (node (lf 1126021967331868874) (lf 909804098328018956) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3457353) (lf 108856349327386) (lf 3457353) (lf 3457353))) (node (node (lf 50029859676187) (lf 7822230230848925761582) (lf 50029859676187) (lf 50029859676187)) (node (lf 2105505) (lf 141298653020186) (lf 2105505) (lf 2105505)) (node (lf 2105553) (lf 765690009763528718) (lf 2105553) (lf 2105553)) (node (lf 7822122127965194256400) (lf 93463052173354) (lf 7822122127965194256400) (lf 7822122127965194256400))) (node (node (lf 31888924573739) (lf 9371900851529957670964) (lf 31888924573739) (lf 31888924573739)) (node (lf 114912858267791) (lf 1157562554597195818) (lf 114912858267791) (lf 114912858267791)) (node (lf 140204444672215) (lf 81368424153108) (lf 140204444672215) (lf 140204444672215)) (node (lf 7600842268271616311320) (lf 1126015363751493700) (lf 7600842268271616311320) (lf 7600842268271616311320)))) (node (node (node (lf 13490266257) (lf 9150422815860589019164) (lf 13490266257) (lf 13490266257)) (node (lf 103366442524820) (lf 9372026969911710318676) (lf 103366442524820) (lf 103366442524820)) (node (lf 135804116164807) (lf 891789696731103244) (lf 135804116164807) (lf 135804116164807)) (node (lf 3424519) (lf 137447141310486) (lf 3424519) (lf 3424519))) (node (node (lf 114908697059469) (lf 8855419026968287068190) (lf 114908697059469) (lf 114908697059469)) (node (lf 16980091037) (lf 1071934784021995534) (lf 16980091037) (lf 16980091037)) (node (lf 16980353237) (lf 7748299121773691174926) (lf 16980353237) (lf 16980353237)) (node (lf 3490145) (lf 130849266532378) (lf 3490145) (lf 3490145))) (node (node (lf 121506572181645) (lf 8855364992568851546158) (lf 121506572181645) (lf 121506572181645)) (node (lf 14362935495) (lf 10805477402) (lf 14362935495) (lf 14362935495)) (node (lf 2072781) (lf 1107963581578117134) (lf 2072781) (lf 2072781)) (node (lf 7822230214356251344912) (lf 7748524317148222898218) (lf 7822230214356251344912) (lf 7822230214356251344912))) (node (node (lf 33538124898317) (lf 9150512902146787754038) (lf 33538124898317) (lf 33538124898317)) (node (lf 1712209) (lf 141300532297796) (lf 1712209) (lf 1712209)) (node (lf 140754200477880) (lf 909808493555761172) (lf 140754200477880) (lf 140754200477880)) (node (lf 9371765728147973521432) (lf 1107994367904088134) (lf 9371765728147973521432) (lf 9371765728147973521432)))) (node (node (node (lf 42333143965709) (lf 9298122869240100470812) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416639145) (lf 17247928353) (lf 12416639145) (lf 12416639145)) (node (lf 14564384981) (lf 765688905285795852) (lf 14564384981) (lf 14564384981)) (node (lf 3490077) (lf 135247849914390) (lf 3490077) (lf 3490077))) (node (node (lf 99516071190675) (lf 9298140890235679752232) (lf 99516071190675) (lf 99516071190675)) (node (lf 17114325179) (lf 1157536164841340948) (lf 17114325179) (lf 17114325179)) (node (lf 17114587355) (lf 78073110380558) (lf 17114587355) (lf 17114587355)) (node (lf 3441021) (lf 1125993373518610468) (lf 3441021) (lf 3441021))) (node (node (lf 104464343359630) (lf 7822239241346715402292) (lf 104464343359630) (lf 104464343359630)) (node (lf 120410282221707) (lf 108862456250404) (lf 120410282221707) (lf 120410282221707)) (node (lf 140203773255855) (lf 945833994858676238) (lf 140203773255855) (lf 140203773255855)) (node (lf 7379400274593406222360) (lf 9224480015829785559082) (lf 7379400274593406222360) (lf 7379400274593406222360))) (node (node (lf 97318524510351) (lf 9371873833230728282170) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027399313) (lf 141300532576326) (lf 14027399313) (lf 14027399313)) (node (lf 1144052860663316666) (lf 81371645935636) (lf 1144052860663316666) (lf 1144052860663316666)) (lf 7896161310237346398232))) (node (node (node (lf 7527046286980976582794) (lf 8043564129339985739806) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 67623924949019) (lf 1157533965281181708) (lf 67623924949019) (lf 67623924949019)) (node (lf 67626072694811) (lf 909804095509250060) (lf 67626072694811) (lf 67626072694811)) (node (lf 3391797) (lf 137447141048346) (lf 3391797) (lf 3391797))) (node (node (lf 2080579607) (lf 7527109346167288709164) (lf 2080579607) (lf 2080579607)) (node (lf 401441) (lf 108856349040662) (lf 401441) (lf 401441)) (node (lf 729121) (lf 78068681310222) (lf 729121) (lf 729121)) (node (lf 6641512492847125954576) (lf 909835981346619428) (lf 6641512492847125954576) (lf 6641512492847125954576))) (node (node (lf 3489988645) (lf 9298059832039456702516) (lf 3489988645) (lf 3489988645)) (node (lf 13758980237) (lf 93469293445162) (lf 13758980237) (lf 13758980237)) (node (lf 68727597867061) (lf 891794094777614356) (lf 68727597867061) (lf 68727597867061)) (node (lf 8043492068447412797464) (lf 111058459639858) (lf 8043492068447412797464) (lf 8043492068447412797464))) (node (node (lf 3288670225) (lf 7896161336625625464904) (lf 3288670225) (lf 3288670225)) (node (lf 1744981) (lf 1157562556744679498) (lf 1744981) (lf 1744981)) (node (lf 69827243663423) (lf 108856349065238) (lf 69827243663423) (lf 69827243663423)) (lf 7600770212876601507868)))) (node (node (node (node (lf 188431) (lf 7600869292068403839004) (lf 188431) (lf 188431)) (node (lf 29140480991253) (lf 9371927887421373104206) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232641470535) (lf 7305550241306580729868) (lf 52232641470535) (lf 52232641470535)) (node (lf 1056889) (lf 111055640870934) (lf 1056889) (lf 1056889))) (node (node (lf 113811198828687) (lf 9150422816960100646942) (lf 113811198828687) (lf 113811198828687)) (node (lf 4094009373) (lf 88520215904270) (lf 4094009373) (lf 4094009373)) (node (lf 6241869853) (lf 9224317869750525509644) (lf 6241869853) (lf 6241869853)) (node (lf 3490125) (lf 7785185306) (lf 3490125) (lf 3490125))) (node (node (lf 49481915793435) (lf 7822257252446690033710) (lf 49481915793435) (lf 49481915793435)) (node (lf 5100863557) (lf 17247387674) (lf 5100863557) (lf 5100863557)) (node (lf 66528037642281) (lf 891790796242960398) (lf 66528037642281) (lf 66528037642281)) (node (lf 9371648630159615164432) (lf 1071950177184923690) (lf 9371648630159615164432) (lf 9371648630159615164432))) (node (node (lf 102816082665643) (lf 9371909858729212428340) (lf 102816082665643) (lf 102816082665643)) (node (lf 122609439694991) (lf 141300532297778) (lf 122609439694991) (lf 122609439694991)) (node (lf 139654621749462) (lf 1071938082556903444) (lf 139654621749462) (lf 139654621749462)) (node (lf 9297942723055982067736) (lf 1126030756914511940) (lf 9297942723055982067736) (lf 9297942723055982067736)))) (node (node (node (lf 109962438246532) (lf 9371846795140289593372) (lf 109962438246532) (lf 109962438246532)) (node (lf 11437512784544570728470) (lf 9372026971011221946454) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 1108007568621101266) (lf 1071933684510277644) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3457297) (lf 1071965570347876374) (lf 3457297) (lf 3457297))) (node (node (lf 14026940557) (lf 9372026940224896368670) (lf 14026940557) (lf 14026940557)) (node (lf 4228341807) (lf 141296774578190) (lf 4228341807) (lf 4228341807)) (node (lf 6376087639) (lf 9076464695083194810382) (lf 6376087639) (lf 6376087639)) (node (lf 3457393) (lf 1126030756914511898) (lf 3457393) (lf 3457393))) (node (node (lf 990895282853224596) (lf 7896161322331974303790) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 12101460473106039095364) (lf 137447141023770) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 138554572898476) (lf 891790798524825614) (lf 138554572898476) (lf 138554572898476)) (node (lf 9297996761853464100880) (lf 9224263843047671382058) (lf 9297996761853464100880) (lf 9297996761853464100880))) (node (node (lf 12684992683) (lf 9371900852629469298742) (lf 12684992683) (lf 12684992683)) (node (lf 5436448841) (lf 17247830084) (lf 5436448841) (lf 5436448841)) (node (lf 69827377979483) (lf 891794094777991188) (lf 69827377979483) (lf 69827377979483)) (node (lf 8043618169236979400728) (lf 9076870052035007725642) (lf 8043618169236979400728) (lf 8043618169236979400728)))) (node (node (node (lf 86321394720907) (lf 9371927859933582409756) (lf 86321394720907) (lf 86321394720907)) (node (lf 16711622837) (lf 76968028717068) (lf 16711622837) (lf 16711622837)) (node (lf 14564368585) (lf 945832893064970252) (lf 14564368585) (lf 14564368585)) (node (lf 3408169) (lf 135247850012694) (lf 3408169) (lf 3408169))) (node (node (lf 117110136283283) (lf 9372080988917983051816) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819226783) (lf 81371645354004) (lf 12819226783) (lf 12819226783)) (node (lf 14967038111) (lf 765690004797341710) (lf 14967038111) (lf 14967038111)) (node (lf 3359103) (lf 115454224252964) (lf 3359103) (lf 3359103))) (node (node (lf 999903581619609742) (lf 7379535397975390371892) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 119860593516682) (lf 141300800765988) (lf 119860593516682) (lf 119860593516682)) (node (lf 1144046262788145326) (lf 1125977980356329486) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 8043483061248158040088) (lf 130849266237490) (lf 8043483061248158040088) (lf 8043483061248158040088))) (node (node (lf 11745452175) (lf 8855419042361449857082) (lf 11745452175) (lf 11745452175)) (node (lf 49483795300435) (lf 1157560357452955718) (lf 49483795300435) (lf 49483795300435)) (node (lf 68727732084829) (lf 4563615766) (lf 68727732084829) (lf 68727732084829)) (lf 9298122867041077215256))) (node (node (node (lf 2080514063) (lf 7379508364282998194206) (lf 2080514063) (lf 2080514063)) (node (lf 138001394393259) (lf 141296640262156) (lf 138001394393259) (lf 138001394393259)) (node (lf 121510733439179) (lf 76973598982156) (lf 121510733439179) (lf 121510733439179)) (node (lf 3391803) (lf 93465468026906) (lf 3391803) (lf 3391803))) (node (node (lf 47832447000599) (lf 7822338316140471222316) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564849) (lf 141300800765974) (lf 1564849) (lf 1564849)) (node (lf 1827037) (lf 945833992576598030) (lf 1827037) (lf 1827037)) (node (lf 7822104113566684741648) (lf 1107994367903711268) (lf 7822104113566684741648) (lf 7822104113566684741648))) (node (node (lf 1425576) (lf 8043699249423435006004) (lf 1425576) (lf 1425576)) (node (lf 1695823) (lf 1157533967294447658) (lf 1695823) (lf 1695823)) (node (lf 68177774944308) (lf 1107966880112623636) (lf 68177774944308) (lf 68177774944308)) (node (lf 9371657641756916432920) (lf 1071972167417741362) (lf 9371657641756916432920) (lf 9371657641756916432920))) (node (node (lf 11879702697) (lf 9372026963314640552008) (lf 11879702697) (lf 11879702697)) (node (lf 46734814781461) (lf 1157560358258262098) (lf 46734814781461) (lf 46734814781461)) (node (lf 115457138711704186634616894) (lf 130849265975318) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 8855148809891132719132)))) (node (node (node (node (lf 10268844165) (lf 9371756723147742019612) (lf 10268844165) (lf 10268844165)) (node (lf 64324987297813) (lf 9372081009808703979598) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426780905495) (lf 9224011624975863758860) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105593) (lf 7785037846) (lf 2105593) (lf 2105593))) (node (node (lf 927837191354318991) (lf 8043681222930297585694) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12685107373) (lf 891790796242821134) (lf 12685107373) (lf 12685107373)) (node (lf 8389369933) (lf 9224443970540092112908) (lf 8389369933) (lf 8389369933)) (node (lf 3391829) (lf 945864778902454298) (lf 3391829) (lf 3391829))) (node (node (lf 33537051025429) (lf 9371783754641110941742) (lf 33537051025429) (lf 33537051025429)) (node (lf 47834058006599) (lf 111061479538714) (lf 47834058006599) (lf 47834058006599)) (node (lf 65978214719528) (lf 1071934784022134798) (lf 65978214719528) (lf 65978214719528)) (node (lf 6641539514444890226704) (lf 891806189405896746) (lf 6641539514444890226704) (lf 6641539514444890226704))) (node (node (lf 102266259734699) (lf 9372062981116543303732) (lf 102266259734699) (lf 102266259734699)) (node (lf 131405532684431) (lf 141301337702450) (lf 131405532684431) (lf 131405532684431)) (node (lf 139654554370230) (lf 7305676346494193844244) (lf 139654554370230) (lf 139654554370230)) (node (lf 7527082313574408159256) (lf 9076707920249398837318) (lf 7527082313574408159256) (lf 7527082313574408159256)))) (node (node (node (lf 11476770955) (lf 9298077833243826683932) (lf 11476770955) (lf 11476770955)) (node (lf 3825655861) (lf 9372026973210245202010) (lf 3825655861) (lf 3825655861)) (node (lf 5973401673) (lf 76968230076428) (lf 5973401673) (lf 5973401673)) (node (lf 3408153) (lf 1071967769371164694) (lf 3408153) (lf 3408153))) (node (node (lf 1220629) (lf 9371765736944066543656) (lf 1220629) (lf 1220629)) (node (lf 4228309023) (lf 88520618360852) (lf 4228309023) (lf 4228309023)) (node (lf 6376054863) (lf 765690004797308942) (lf 6376054863) (lf 6376054863)) (node (lf 3408249) (lf 93461844148260) (lf 3408249) (lf 3408249))) (node (node (lf 34636696870935) (lf 9298122879135705120814) (lf 34636696870935) (lf 34636696870935)) (node (lf 14564270279) (lf 93461307228193) (lf 14564270279) (lf 14564270279)) (node (lf 62129856700463) (lf 7748542316153569624078) (lf 62129856700463) (lf 62129856700463)) (node (lf 9372026932528314974224) (lf 909820591002435626) (lf 9372026932528314974224) (lf 9372026932528314974224))) (node (node (lf 846773498580123788) (lf 9372062982216054931510) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 7583965201) (lf 17247928388) (lf 7583965201) (lf 7583965201)) (node (lf 69277555056698) (lf 891794097865015316) (lf 69277555056698) (lf 69277555056698)) (node (lf 7822320290746845429784) (lf 9224444009022999085138) (lf 7822320290746845429784) (lf 7822320290746845429784)))) (node (node (node (lf 112711552835723) (lf 8043537107742221467678) (lf 112711552835723) (lf 112711552835723)) (node (lf 9150418326558640242840) (lf 88520081571852) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564270233) (lf 765688905822715916) (lf 14564270233) (lf 14564270233)) (node (lf 3391789) (lf 4563697690) (lf 3391789) (lf 3391789))) (node (node (lf 117108257235077) (lf 9297942734051098345516) (lf 117108257235077) (lf 117108257235077)) (node (lf 516153) (lf 10804740118) (lf 516153) (lf 516153)) (node (lf 778333) (lf 909805195020681230) (lf 778333) (lf 778333)) (node (lf 3473791) (lf 137447141163044) (lf 3473791) (lf 3473791))) (node (node (lf 270361) (lf 7896044232040197341236) (lf 270361) (lf 270361)) (node (lf 42336231399437) (lf 141303216980004) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577380161132323209296) (lf 1107963581578510350) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 9371648634557661675544) (lf 909835981346619442) (lf 9371648634557661675544) (lf 9371648634557661675544))) (node (node (lf 16040583343) (lf 9298239979323086733370) (lf 16040583343) (lf 16040583343)) (node (lf 120410953392339) (lf 1157540566511796298) (lf 120410953392339) (lf 120410953392339)) (node (lf 16980599005) (lf 6979534870) (lf 16980599005) (lf 16980599005)) (lf 6198817663272125448220))) (node (node (node (lf 5301854223) (lf 7896017198347805163550) (lf 5301854223) (lf 5301854223)) (node (lf 137451705696443) (lf 1157560353560641548) (lf 137451705696443) (lf 137451705696443)) (node (lf 138003676356819) (lf 1107962482066489356) (lf 138003676356819) (lf 138003676356819)) (node (lf 3408193) (lf 108856349179930) (lf 3408193) (lf 3408193))) (node (node (lf 5838921751) (lf 7896161321232462676012) (lf 5838921751) (lf 5838921751)) (node (lf 1548465) (lf 10805477398) (lf 1548465) (lf 1548465)) (node (lf 1826977) (lf 1125977980355772430) (lf 1826977) (lf 1826977)) (node (lf 9297843639466133225488) (lf 111058459639844) (lf 9297843639466133225488) (lf 9297843639466133225488))) (node (node (lf 57727649128485) (lf 7896134304032744914996) (lf 57727649128485) (lf 57727649128485)) (node (lf 61028197556239) (lf 1157540564364312618) (lf 61028197556239) (lf 61028197556239)) (node (lf 69827109511255) (lf 81367216111636) (lf 69827109511255) (lf 69827109511255)) (node (lf 7822194189957278826520) (lf 130849669234738) (lf 7822194189957278826520) (lf 7822194189957278826520))) (node (node (lf 11879686289) (lf 8043708269816829296716) (lf 11879686289) (lf 11879686289)) (node (lf 64327135043605) (lf 17247928424) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204578889951) (lf 93461844148246) (lf 140204578889951) (lf 140204578889951)) (lf 6862963500321660567580)))) (node (node (node (node (lf 13490135173) (lf 7600896313666168111132) (lf 13490135173) (lf 13490135173)) (node (lf 12617973941) (lf 8855419056655101018196) (lf 12617973941) (lf 12617973941)) (node (lf 135804250415315) (lf 76968230043660) (lf 135804250415315) (lf 135804250415315)) (node (lf 3482023) (lf 111055641018390) (lf 3482023) (lf 3482023))) (node (node (lf 82209907429036952849072140) (lf 9298113863140357341214) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685058205) (lf 1157536164438687758) (lf 12685058205) (lf 12685058205)) (node (lf 14832853197) (lf 666610813532012558) (lf 14832853197) (lf 14832853197)) (node (lf 3375457) (lf 1126008766681628698) (lf 3375457) (lf 3375457))) (node (node (lf 85837127663781805736280084) (lf 9371846805035894243374) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 47284235075655) (lf 10805379098) (lf 47284235075655) (lf 47284235075655)) (node (lf 1974445) (lf 891790796243107854) (lf 1974445) (lf 1974445)) (node (lf 7822131135164449013776) (lf 93466273546282) (lf 7822131135164449013776) (lf 7822131135164449013776))) (node (node (lf 1417261) (lf 9297996782744185028662) (lf 1417261) (lf 1417261)) (node (lf 8781587041621250719886) (lf 137449758998578) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 113643749955258445950812216) (lf 9076563777573532024852) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (node (lf 9150395792063801491480) (lf 9224317901636362715206) (lf 9150395792063801491480) (lf 9150395792063801491480)))) (node (node (node (lf 13624500363) (lf 8043735265026314502172) (lf 13624500363) (lf 13624500363)) (node (lf 3825541145) (lf 9372081028500401651824) (lf 3825541145) (lf 3825541145)) (node (lf 5973385241) (lf 891789696731136012) (lf 5973385241) (lf 5973385241)) (node (lf 3522841) (lf 115456506216470) (lf 3522841) (lf 3522841))) (node (node (lf 46732801187861) (lf 9150422822457658785832) (lf 46732801187861) (lf 46732801187861)) (node (lf 8523341855) (lf 81368424128532) (lf 8523341855) (lf 8523341855)) (node (lf 6375989279) (lf 909805195020648462) (lf 6375989279) (lf 6375989279)) (node (lf 3506553) (lf 945849385739436068) (lf 3506553) (lf 3506553))) (node (node (lf 52231030431771) (lf 9372026949020989390894) (lf 52231030431771) (lf 52231030431771)) (node (lf 5235114059) (lf 17247387684) (lf 5235114059) (lf 5235114059)) (node (lf 69276682272814) (lf 9076707889463073259534) (lf 69276682272814) (lf 69276682272814)) (node (lf 6346382606463792283672) (lf 945849388021465130) (lf 6346382606463792283672) (lf 6346382606463792283672))) (node (node (lf 61026049810447) (lf 9371846811632964010042) (lf 61026049810447) (lf 61026049810447)) (node (lf 14027448465) (lf 945864778902454305) (lf 14027448465) (lf 14027448465)) (node (lf 139105067032763) (lf 909808496374530068) (lf 139105067032763) (lf 139105067032763)) (lf 7822338305145354944536))) (node (node (node (lf 112711552966797) (lf 7822194193255813709854) (lf 112711552966797) (lf 112711552966797)) (node (lf 34638576050203) (lf 141296639967244) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909905947) (lf 9076563773175485513740) (lf 52232909905947) (lf 52232909905947)) (node (lf 3522861) (lf 6979616794) (lf 3522861) (lf 3522861))) (node (node (lf 7822230220957885309074) (lf 7822230229749414133804) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 499761) (lf 141298653020182) (lf 499761) (lf 499761)) (node (lf 761945) (lf 78073110413326) (lf 761945) (lf 761945)) (node (lf 5829855753602429288464) (lf 130849266237476) (lf 5829855753602429288464) (lf 5829855753602429288464))) (node (node (lf 1319065) (lf 9371783757939645825076) (lf 1319065) (lf 1319065)) (node (lf 12249052440094493409292) (lf 141304022384676) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16175194321) (lf 81366276554772) (lf 16175194321) (lf 16175194321)) (node (lf 6641539518842936737816) (lf 1107994367903711282) (lf 6641539518842936737816) (lf 6641539518842936737816))) (node (node (lf 3288719377) (lf 9372080998813587701818) (lf 3288719377) (lf 3288719377)) (node (lf 119861130461395) (lf 111058459639841) (lf 119861130461395) (lf 119861130461395)) (node (lf 1153060609606779068) (lf 137447140966422) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 6715326497336932417564))) (node (node (node (lf 96216999387275) (lf 6863008537417445982238) (lf 96216999387275) (lf 96216999387275)) (node (lf 1548349) (lf 666610812391161870) (lf 1548349) (lf 1548349)) (node (lf 999920078253867210) (lf 9076689873965052117004) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3522881) (lf 130849266090010) (lf 3522881) (lf 3522881))) (node (node (lf 10330573028833030774804) (lf 9372026947921477763116) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1515681) (lf 141304022384662) (lf 1515681) (lf 1515681)) (node (lf 1810593) (lf 7453250295785603809294) (lf 1810593) (lf 1810593)) (node (lf 6641530507245635469328) (lf 115456506216484) (lf 6641530507245635469328) (lf 6641530507245635469328))) (node (node (lf 1450153) (lf 8043735278220454035508) (lf 1450153) (lf 1450153)) (node (lf 100949364644900102929432590) (lf 93469293838378) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69277286588502) (lf 81371645296660) (lf 69277286588502) (lf 69277286588502)) (node (lf 6641611576436974796824) (lf 1126008766681628740) (lf 6641611576436974796824) (lf 6641611576436974796824))) (node (node (lf 32439284441139) (lf 9372026965513663807564) (lf 32439284441139) (lf 32439284441139)) (node (lf 102762974726248130400518164) (lf 1157560360137310318) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140204310388927) (lf 945849385739436054) (lf 140204310388927) (lf 140204310388927)) (lf 6862972507520915324956))))))
set_option maxRecDepth 524288 in
private def p24736 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd1450983ad07561cdc4f78027004a232c3e9824101fd291e309861905e613d40f08307029622bc0aa8615147e185c51e86090a060c0457c8a270aca10f400581030fa603a405d8a4695f3184c30c82f309ea0c1c0a588af0a0613f457c80d70fa640e60758a2f07ae100a57cc6130c320bcc27a8307029622bc28184fd0602040c3e980eb145e0f5c20241e18c2a184c30c8a3f0936078430d86090c2e28f4361894d20722652320c03f000d18be01d800683c3184c30c81550c2e28f431b81e10fa6111412180fc83c3140c18383010206188c57c409d813a18543098619147e185c51e9039132a159c57c409d8c2a184c30c8a3f0c2e28f481c89950ace18bc457809d0fa6090c22280430c120c0417980e9004208d42ba859f0d6e186c320866703c22142333c157093602e482741e18c26185c30c8a3d013a1f4c12184450c12185451f9039132a159c31788af01d2008418082f3046a15d42cf86b70c361b0c333828d001213f418382fb025e02dc10c81e1000e03345948a27092617442d682670ced078630a861903c1415e59085991659194e3588652a06b055c81a4a47804208d42ba90568cf30ba407e8679127f1aec31c48ff860e00d4805468389fa0c1c17d812e8cef09dc4ec466d82ae03fc051862b8c721aec31646238c2a184c30c8a3f0c2e28f42b28567144e03644ca41e78c4619b204ec0090086027400383070602140c08180b70c2a184c30c8a3f0c2e28f430484fd09ea0bcc05980c9018e03140a58a27132a214445784930aca0a34523904f1652191c0838621146e1b2c24085ad0ba1027618383010a06040c05b86150c26186427a82f3006a053c457809d10a2078602a80530a5d02760a98037008618543098619147e185c51e860905f6126c149904f0c82186c33b809d11fe079c465824103c20ba415b82b100423fa44ec41e78c261864014802313de1cdc0f19058813b18543098619147e126c0a98043209e191c31086cb0c82186c341862b052600e401a8617147a182428384f500a2015c39b872b0762028c04e81df03ce01cc49f88cb142600a41ce816b13de0c542208331201a175409e859920622cb282cc3b502aa18ac0514ff982aa041c25a8ff90241415e121859f01fe1afc82ac6a90c79414e01e8006a0a30e741cd86190c2607642a5504f8526048a826c0b307c125362b3894ca0970cb4187503b839e28065008172918b186430988c50a1a40ea462c6190c2623144f746498c921a7a824c4ed208f18e435d86a28c5f13d418382f30295187e30f862e8c931b443245025a04a1a6281ac0ff206a048a822c267040d2cfe0b28b3ea08710341e8504186360c4281fc46307a940f623383d4a077144c46548c58a1e231280fc6170c2a184c520857b1465280618082f3046918ce311863293ff04d455249e18452080a395c6150c32184c30b8a01140627fc283850309fa407c2b289fd08061cac2cc850d13c20ce47e1830d1771407e30c86130c2e280480f89fea0730c0417d821ea06f03fc81ac6410d8a18da357c61f0d5d40ce0058226a063185c3098590a05f1ac4343502d8012001a815c6850d761ab2814c037000d409e05b840aa03b02cc4dbc00d000d26d601c80068043184c30b89b70c2a26e418082fb004240745fb49af82ae03fa4d1c1eb076e15724a6c28d0ba922de35b87a78d8a1b0a395c313175d00864d786130c3226d430b89b70a1a268c28788b70c2a26e427e830706020bec10f8027004200a44a6872b0f4e159c11e815903d60edc2228b9b16b2083c56980ff016618e406d861d0c5a04c402180a2a04b1aec36349af8c2618644da8617136e14344d1850f116e18544dc86090a0613f418082fb0806087c4d78029129a159421e84930f4e0a3411e8a470baa02f436680ff0c7f188c31f502385f60c04110501f97ee143480f5021821216cc59a501f861e2eda80ec567043e253280dc00b000d406627e830705f604c280bc11f0c8e188436585d4a02b0d5c1a05013842e05a2808c19f0311403e25181308ff7403c14382830ff5403e3fb8291105140367fc8122a0170bcc27a814ca01313b47f08ff10d3d032e14f815d019604ba802c15d09464012367c6cf0da21b02803c15d05320b041845005898a142a801ca5d14be0c22800c4a506d93ffe1a2839c9ffb19dc1744ff39fe60ba27fdc6230d551ae630e86b89ff313b432086c50d41195e36286569fef0574255805f02611a5e36286968d4f188435384ec9feb13c41ce468f8d521a3a7f9c6751fe31b443674fef9e02119477d4b4196862d041844fed84ce3c1a52cc76d0ace1daa52bca5914ae0c225aecb5d16be0c22334c6bb0cd1051e0ad81469fd72d945b183089fd30b041394abd95762af41844fe782b60b140a345f38c1612e42f94fe58bea165a7f1c60b097a17ca7f0c60b0be522fe3628640917b0ba435786b10cf51a6e368869a8d271b4434948b98c32185c45f88b90a1a22f27efc36f06853f7630c86130a913f6e10881689fb30d441894fd787da0f4a7eac40d07a93f4e13182069fa32ffc1b88bce9f9f04540614fcd8196001a7e5c21104093f2610982049f8f0d441a04fc58af628527e1c6170c26109c2c74fc1806a029404a4fbf80123ef601a80069f7710b42c74fb98c32184c0e8854a8ab70ecc0f485110ab5) (q (ReplayFast.packedGroup 6 0x249c286891891a715f42dd48cf8c2a00844ce85af133d03562da85b301a9232e45e8a0f0b622832461c269031922f630a86131386271c2d789c49163235429988d28e4b239c3fb80470e4922be299893890a30d4419f40cf819e200e29c85370139033e30c80d70a66244c40185b5019d213e5928469180501d6039807510cd1f4e23483408e6f24644f2853513c51b0e27e850308160c0417d82270c2e2b1c5ec8be317522d3c5f0821707ee16644c146bf83ee02c2343c4c70c0d14ee29d850f0b0119261dc8ffe8c7b0024005812c8c730f0424f850a8c470f1c058413382ba04ca072c2930ba5037e072800301bd188612480fe8c130c2c1d7835e80f7054c1d4807b09da19240a2432f88760c2c197459582b2011c24c81228883055414780450245085630684930ad617520f4c211042e36920a7c243088a13b482380fa81ff113408140d58c26185407f87d501aa110401d830709ea0bcc0a581cf02de008c04840ff81aa110401d806d0c2a184c30b8a41013a182418384f505e6055c1218445042a03fc31e86390d521aec35f862d029e002c00380b3029622c431085750b42143428789f5119e07a40138739076e028210ac0b70c2a184c18384fd05f6085409788528883185430982fb05e609cc4ef85c507f9085630a86130a0613f42058a2d029e02ec2ca414f8c2a184c28184fd081628b430b8a4106020bec4278ad28287073c0ce40d581aa1cdc30a86130c2e29040a18fc3115d050e06a8a95155e1854309850309fa214455140d9801a40a206ac0d90e6e185430986171482027418384f505e61b0c28788cf004e00a439c87d5029e22c40388073128a285c0b5832101a905060db836d0a5d036639b83150c2a184c30b8a41013a27d41d9850d08820cc434386b10c7629143e980b701b21f5412180fe81b3184c30a81411332027430b8a4113ea14343e98a450766110439b831506621a1435d86a30c120c1c27a82f301b203440a78af3145a214c4588143092a13b20a0c09d0c2a184c30b8a4113ea14343e9800b016e29145fb8b550766110439b831506621a1c358863b0d121aa433e8609060e141c27a830505e608f42b4821501fe28b43ea80c9000e053c57986231162050405882e903d61ce23e9cbf716aa1854309830105f61f4a457caaf154a1664558485188060fb451646c38c2a184c18384f505e6053c57986c31161213e2b48221133120ae183900a8e6f185430986171482027428385030e6e143419c89f4900f02ec24a90348fa72b2c1138217133107a604e86150c2607a40f588cf004e1ce239bc6150c2613d41798307029e22c45528af30d8704d459046778d6618c635486308c8f07ac1db809e8c47185430988ff006a22c44ff8b208b2b0c1c281830102061f522b2c3e7062503564dc85950ac9031e06380d5000d188630a86130c2e290428184f506020bcc2178235146600842bd80f515f518760e780988acb1854309901f0aca28ca30dc6a90c8d15960778afa83c30784427882b02161fd20f0c1e11126041c4ea43fd87fa1594133826916c915965c38263174110f630a861309fa13d42e2848287fb2c1c59a8265161d0d6645e855c84f3027430b861313ba143c46141e18212041445640d78c26035c403411f84d2062a06bc6150c26251449d9021122d033e0848b34813b186430984fd060e0bec04e80cf02622142067c6150c26186451f849b0526047c51380cf01ae1f4c30b8a3d088a090c0f080b9132a02dc81140d7819e18543098619147e0a4c24d81550c12140c18380d6819f033c04e86190c26141c28184fd09ea0c1c18082f3029622bc0838a370c361f4c081862314ea2edc5f0836d06ae1caa08fc0cf0c2a184c30c8a3f0526126c30b8a3d0c12140c27e84f5060e0c041798565087a047c0a588af020e28dc241847f0b5a0f2c2e886c70c3a1a641fe80b7017609e208fc6130c2e186451e8615147e1594149849b02aa182428183070602047c3e98103016e405a08fc43d02aa090c05d811e84f3040c3e940cf8c32185430984f5060e0bcc0a588af019e28dc08382790b862cd213cc6150c26186451f82fb05e616b42d9867683c3055408fd037023d035e18081e0819f18543098619147e0a4c24d81550c12140c1838301019e035c3e981e1820602dc311901681af0784309861905e613d4183814b115e03ac30b8a3d088a033c22d8615147e0a4c24d81550c36289c2b280bb023e190c30e83d50d320ff2067c6130c320bcc27a81e1060e052c45782fb027204144ec80cf01ae289c31087d301760d642d68279007e291c00346218c32184c06b8a2705e613d40f08307029622bc08289d90272140c18082fb0206002c05b862106b200fc2d6827881af184c30c83070a060c0430d87d30206184c30c82f309ea0784183814b115e186c3e981350c46035c310803d155d188606780068c37184c30c82f309ea0784183814b115e140c27e9038819f184c30c82f309ea0784183814b115e04144ec81390c2a28fc149849b0c2e28f4304850305f609dc2d6847b016a02dc1ac8a27019e03244ca87d30ace08f422280eb0ba228bc361842f0c3615d435b859e86b318543098619147e0a4c24d81550c2e28f43048565087a174436186c70d96186c30e86210c6e1a8434c864709da0ffc82783590e56) (ReplayFast.packedGroup 6 0x2cc1f14b2580263792590c371067d2c560098dec961f08b44f64b07848619fa18fc371063d193632682e895ff02940174afb9d36004466f4af984522bce0ba817095e316642b84aeb9d32004466d4acb848e08d2563c465068117e62fc85488d6f1adc3d385d09567004c6f74aa3882210546f34a838d8a0c92523cdf1001e33ca522c22902e529060b78a3f82ea059251ec6bb146f0d0c51ac40d0da128c60ba816e944f116c2e44a1783b205ba50ac20f0405284e1f883d0942308a4505c173141306e40c449ff845206340dc817293db084410149eb82ca06240ba81b902dd269e1f683d080f70aec03d494d86560c92403c2290b051b461b783288d8b0dbc19f46bb88ca0f52067c45b019d1ac60aa900c829f055c0a746ab891e3fe2354c43f100d1a9601089a6865f0ebc197460989221822072c60d01c91a8e307894c8d03055482745a38c1e168a2d0c60f0b4104860aa81208247055409145ef8c1617ba2f8c60b0be117b630585ec8137056404d459f8c1e167a051c1590145027e0ac809e8aaf18442ab455d8c22157207cc15701f103ee0ab80fa81fb055c07e45d18c1a17422eac60d0ba9174e30685d28ab318442ac46738d0219ca332c6810cc9197e340865e8d131aa4344464d8d521932346c6b10d19198635886608cb71ac432d46278d76189a34cc6bb0d311a1635d86848cd71aec335468b8d8a1a2a337c6c50cdd005636880148d3b1b4434e44ed8d5613b2350c6a509d91a7e35184ec8cfb1a84276467b8d3e13b2174c67d05d1189633d82e8802b189400a46278c4e0052050c159014105160a981448c7b057431e4649898a1922343c6130d0d1afe0b086be8c47058431140ff82be03fa10ac28d0429191e0ac8646934718444d149e582ba403a1e0c3c1200104be0ae812e81630584058412d82ba04b2095c15d025504c60ae81308297056c0a545638c32158a2adc6110ab5040e0af81028b57185c2d546078c26181a2d4c6170b51169e30b85a68b4b185c2d2414982b605220a6c15b0299181630986048c07184c30146018c2618022efc6150bbd271e01b8a268c43057c31040cb8946032a4cac2a31fed24e601f834e925b00845b746518d76194233fc2e909da3fec33f46758cea0ba2469c2e90d0219fa466c035014a0192462c39706510e9610388d307a90e7e1d284f3073d187657f800f15650c1e4db82268043185c30a8613060e18745c785c504b20084215c9270b2100867dc83070856187430986150b8611ec5c7850709ea0e6c2818bcf20762a6c21880208c3b0c1c5e986170c2618745c78591045224b230ec3070c3a2a6c27a85071f720e8c5e48bd3178e140c5e785e3169623344e3803f069e116c19c88c502ea16ec0b2892b84b2067c0cd48cd978e141c281833913c910ae30b86130a0613d47dd8939060e187454d84f50a0e3ee41d18bc3171e140c5e7842b004200fc1a7845b119a0f52010c6150c262ef44e380210452081c12c892b0b8d24e6183861d153613d42838fb907462f0c27e8bd3127200fc240834e92732ef44e3889588c60d0a30ec30713de08a45c7899502850c1e44a86131f721854183850709ea0bcc49c85c308f6052c1cd89eb0076187249cc93913d7004c0088a8292730bec1798277028700ec0a148958a0613d421688950c2e184c2c749198c2e184c2c8822913d9225630a861313d6246449c89eb007e225417d82f304ee06740e78a1492333ee44f5803f14160d3c22d903b13fe28241bc8aa312322ac2504ca0b207613d4281842b142e2822505cfb909ea141c50849eb912a3ee430a86130a0e140c27a839b141640ec5098a150b86116c4f58431142f0c041798235004128560088ab293d70d0c5f1493b88ca0d0a495c45b0685008601086170c2624aa44acfb90a0e13d417d82f30b5a282c518803f04ee06740e783a309ea140c21885070672184c49d889506f22ac454a8a170bc60cb44f5493b97f22bcc2f184171275225627a82f3060e05344f285e315622cb457d8bb9026a0cb444a49e58c2e184c04e8a150a1a2792518ca0b0b5a3ee428384fd09ea0e6c518903b1426120c45e4a318b5a28be17d82f304ed289e0d8819a942f2ac420b8a829427271c1b88a9e942340ec1d14a0b9f7240ec4ff493b8c26141c2818a0b06f22a9419c893a9413004455849ff80222aa24f7c1cf02e527b610380d507a9232e30a86130b8922f645e80d50c2a184c46549e3801e2bea4d3cb6f16f20cb45b440218c2e184c4d38fc50041269e2bb857d134d277e30b861513e216bc4f649d98b32160a4eac6150c2624e623d85c2925724e450548b98c2e24ac45c49c793aa271c5e449d586ee0de45de49c786e62f72464c6170c26027451d850f119126ce27e84f50905233e46780d50c2a008446785b11365271630c8615013a28d42d889ce9373116c1ea47378c32184c39b49a58bc616ea4cfc4690685265612c8206925b411458a492b8a1e26f2466c8cd125a2f3a466c92b119924a650a89290a6a28424a2c1a5031524ee30b8613013a28c428689ea927326942bc8a08925b2f0c20a8aea9257104420b8af0919b2fbc2098afa918b185c309809d118a233428889f2924f08a4103491988220f5247fc6150c2624b449585af0685233630b8613118a2332473c5e30a7d235630c86171252))) (q (ReplayFast.packedGroup 6 0xbcc5ab8b3910062d6c5aa85990d4a24a41c68a8b037e063447382590b8a2d72401c68306020bec18282f31682185c3098fc30b1e2d4421ec40d134d064e06786830c2e184c182830105f60bcc01f81990a560d3422d8193087a2d045ac880316b63f0c2c78fd516a1200e22d803f033a096440189a516bd200e22d847b079e2d4221ec0cf007e06640cf8a408327033c01f8199033e2b4c0c943cf87da0c447ff83ce819f2b4c30c86150a0e13f44018b9d06da14bc0cf80cf032729045ab40cf8c321854401850709fa2e741b6852f033e2b4c30984f505f62cfc0c9803b0262171421e83a1019e22f453e8bbb16422f9a59fc16f02ea05cc114819d04b2081c59f4b9d836200dc0cc48038c26185440185c505f63fa40b94803973a200c5dd8b5f17ce2e1c30c861502de05d460389eb033e059c2978351067e0c4c2b486a4973b200c56986150c262f745bd8c030b8a170c12c845b2042186430a8fc70a5d2c861ab833e900705cc569880316f62f7418082f3164208d25a5cb4b0c3218541a087378e6e06225a5c0d503191cde0cf873694031e9c33e4913934619dc32348ff87ce0c42401c30105e623fc4018b750d06185c3098fc30b1e2ddc206903e900716b417d82f304ea28045a58b9d17c609944018912940315d4500491392262b325a5d03104522c848368b9296431a0c81886130c2e163c20682291f8640fc8368b969007200c5664b199ffe1462494c6a50c32185c3098928959b186430a833f06860d4406a90210a5d245e1088200922718643098913122d2a6e195830e952b00f41c68095127b009c1924923842216641f68982915f2e040df8aae81af2e1c2f18b82819f186440180cf115e035a489c533122523fe11a817291e70fb418948b18c32184c45848d991862c6246ac1a513d51cde1a8852e8e570bec17982748d4b200c30c86170c2624f429989428d07141c56984f50d060e6c281833911e61cdc3528bd9177a0cb45d446a591e6140c283833915a613d4341839b0e6e1a9430c86150e560d44297819f11b20dc446a8baf06ae23d47e0892303112356281850706722b4c27a86830736008446a8acd12452366281850706722b4c27a8683073623cc39b8bc7174e2d2c46a835706ee23d47e08a9a8e57140c283833915a613d4341839b11e61cdc35286150c261cac47f88d91f82248c533c18d04b21712491c5030a0e0ce456984f50d060e6c47987370d4a13f40df8b4b152a0cb455248d991e6141c56984f50d060e6c46c48ff97a62eec1968bfa8e57141c56984f50d060e6c479861909fa299c5908b4b11fe0ddc54d8fc106da1cac29989229697140c283833915a613d4341839b11e61cdc3528021037e2b3454d4b218a06141c19c8ad309ea1a0c1cd88f30e6e1a940108371065a23fc0df8aa5159b3f040a04a6796422e9a479cad317ea2b4c5d88bc9065a0084341814117fa0c441fb83ed159a2fa400680b300223ef455441418c32185428384fd060a0bec0a0468380422b4c30c8615060a0bec341891d036e14bc1a8907111b30bec0108305036e140c28383390c32184c39b86a511ea247c0d288b191e622c446c491f860a0c0417d82f316aa2d041968b4a91eb0c1418082fb05e629bc533832d200523ce40186190c2623cc29a88f4923b00e41b3834a8e6f1864309873710062474299891ea0e700840c48b6920cf1a94187468389ea141c56983a30042140c833833902de05d4341907314ce2d2c83a892ca0e741cc5bc8a6f20ea2d52839c30506020bec179907320ee412c8015077a0962da483ac1a502c941ce182830105f60bcc8258b408d0700f41b38682a0e32ec45e4904b17e941b61328206a0cf13d42838ad3074600f401086190c2a140c18282fb06a214bc0db83390d052b4e30c86130a951a0e00480a5005a018c00380c50d05285630c861506a214bc281830506020bec0ba816f20ce28540468087039e06dc004800700c600ac0628102942b05bc0dc81710452186430a83510a5e141c18282f320da2f841c581db03621afc838800b15a628545cd50718c2e184c18082f3005e0c842c78234a0db186430a83510a5e067c28384f506760e847dc81891701419e0ba816f0c3218541a8852f0c260c14179906d20de2f848338a75036215240ed506f8c321854297830505e63f741a5819103b541b61a8906d17c200f41a5506d89ea0bcc8338a7520d700d4834c0a50296024a833c357176d41962a3860683f3000405881f90061418e0968131053e0382830c4a9053204c282fc49d090541760ed81ef02e12a565498a950a15145e2cc8516a0b706e45224ffb837206147fd5059859208d2827c32b064d411e3d38ffca07710541e85039845205c258ecf5d04c63a6a536c3e707bd29ae5368a6b06112c6e58e8b1b061140de2cc8518a05316642b7502388a6040a810c19f0315407e0098e3ca02f384c1968e0aa01f0ef41924ff39fe617c251ec465147940362068328a017116c1e94a13882a284a800c3d11fff0cac20683269ff7249c0b94ff99dd23fde0098dea80d701ac00080669f8b0f8c1f0841d08ed3eee004803097f308b450a46d18da20d0a5e7c24b0b512f0e1148580971f17342b6456588b615941f14b6f845a081a5b2c22d1fa52d3e059840107c52a0e1958a8288ef11c423b850a966b) (q (ReplayFast.packedGroup 6 0xff2215c6170c26096421542fb85f60bcc2b68275060a0c0417d82f30e563faa2b6c0d7060a0c0417d82f311962e845c9861d1fd514561f68310868b033c0dc86190c2a1cdc19f40d581aa15b460380d50ada30241a280cf0372186430a859910562e1c0c485190a2a067c0ba852f06a20cfc1b78fdd180605c42998bc2905703542b68b5f1812166418082fb1742087c10886170c32264c309899701ae033c28384f51f72073c60183a10a6625e2395c0cf037218543098a668adb0d142b686130c2a1a962e282fb05e609ca341ca8d001e2b7a2b6c6130c2a170c22d8fc7115d0d1606b8ba901aa2f9c30a861305f60bcc2e2830f06a222bc139430da072080a06ac30d030616b406b80cf13661cac13c816b119e0d1406b80d50ada22c206ac0d70c2e185406a85af13b615b62bc861d17c50d1606b85ad061a26cc0c1872b0ada1874341859917c509e645c827901aa2322186c5ad145e035c2d689b3061a033c4e390190d4a0d1441588b902d63ee44678bff17ba15e442788b09173186430b8615117203542d789d713b6143c46048b98c2a2714458850f118e16c445d48b18c2e185451c85b113a120ae06b85e317c62cb423489c50a660d0a1a2c3450ad91a960e7882a868b184c0f0905716510c361868b83068a2e022b6c6170c2628ec06a89dc868b035c06786190c26141c27a8599068a178c5bd854906de07641ce832101ae2dd41a1845b0b5e118c2b68a6d16ed0d162cc858115f21462186c6a501ae033c30c86170c2a184c1a2830d17522f8c5ba859913e227cc2d889bd031e10f4297430d868a1a9430b8613061a2da45dc859913e6178c7dc8bb0861b0d1435285ad01ae185c30984fd09ea0c344588b82861b1a9406786190c2e1854309830105f622e42cc89f113e616c44de818f0a5e087c1a889650ad60c3245cc6190c2a0c3c1a883570a5e06c453b4345868a0c941b78acd117123ce06b814091731a942d680d70c2e184c27e84f517c622c62cc89f30906277a352c34516b222c45db4345804216b406782fb05e60d1413a83fd0c32185c30989bd137e26ec2bc88b902d6266a341c0d717c2187606781b916950d1601080d717c62e0c56680d717c61864309836f0a923f420c9c19f02d1035e1a280d7019e06e430c86150c3a14bc1a8836720ce0c3c47a8193123d187606b8021019e145c496801315bd145e0cf8a08868b035c01080cf0372186430a8b6912822d0c06b802116d2033c0dc835106ce297c0c9c1a520e5035e0c98345176218745dd80d70d062eb406781b90c2e184c35285e31772163c20685168d4b2ebc0c98bb10a7e0dbc194840d0d4a22f62cc857e8d07064c1a28bb10c3a2eec06b80cf03723f0c5dc85e3175e16644738a350afd18761a280d71686185430985c504b23f2c5c5434593c600fc4a180d70c3a278c01f8345033e14ac1a6845b079e24621a2c193019e13f428180d70c3a100c4f1803f0c321854297819b06a20d1412c880306de06e430b86130d061644114831307da2d4448b8b968d070c0417d821f0c2e290445e868317ea2fa45ff8923173122f630b8bf317f630244918ba08d07239c4798bee8c3b033c0dc8a15071a0dbc4ea8fc3032622f430e88e70d0529065ab8b5b11ce2d7a518c40b07c128564f1803f1285278e0678193060a0bcc0ed803d071a250e192834b065610f248ccb511fb62e5a0c9c6190c260e2c2a440d781ae033c48c819307162ff41b781b911ce30147e18bed12860cac193840d07aa119c5944943976e064c5ac88b18c321854458830f0a5e067c50a816483272edc0108bcd03262e024a0d0110a5d24667ee8bb7019e0c14179891903b641bc0108351125124c60ba819f02c924665db803d06960d4448c892995360c9248ccbb7179a412c5fb48bd93c62ac2341caa9001e2bd206bcc070c32184c3418b8101ae2ff42a4839107162abc0088bcc916310f45db46838042200c4578345064a0cac34148af819e186430a86130a5e063c2e248038c2a184c2e14683819e073c5db906f087b0d4418740d78a622edc067830505e6060c0ed80d7179a064e5fb832d019e06e430c86150e6e0c3a06bc03d071a0d3c194845b08f610341ea8bec819f18543098ad30d06033c0c980d717fa2e0421e8c0511620e3440188af14ce301a458c0d703262e040678b5915a62ff418282fb123a06dc4588a7490070dbc1c688af11cd10f67e18bed0c26185c2c7840d0c2a0f5422d85c3180e24645cd40d78d06035c0c986a50c2e184c4018b831f86163c21e8b769007200c52088030d06033c06b86a50c321854182830105f60bcc0cf81a50a5e0d441b3831314ee0fb47e18a6a8d4b185c30a861317723f0c2c78bad081a0f5422d85c31776145e48c8b8a81af200c0c980cf15a6186430a80d716f628c40b2819f034a14bc1b38a7081af035c352859902e605bc11481750b0214d428b46a58326033c3418b79037e2a9454a816e81af200c0678193060a0bec06b8b790d4a24740db8a6f1163069445846a58c2a184c1b788e714ce2fea06bc8030aea064c06786190c2e185430985990d4a24a44a188e7117a035c0c4819f034a14bc1b38a7c917b185430b89411006033c30c86130a0613f42e1847b068a100c2978931033e15ac0b448038d06033c0c98ad30c2a184c182830105f6) (ReplayFast.packedGroup 6 0xba431890551095053e149849b076e07ac22282430cfe13b409d81370c66191c08a814e856f056c445815d057e0adc0f08b5713390ed682a863108860ed211fc50502b608fc32b885696d3141417f86db16bf17bc2ba85a896bb141417f85870b512d6e0ad815d055a0acc4408b5703c12d6628282ff0b512d5e28282ff0b1216a21dac3b516ab26bc08a80a296a3056c0ae810b021216cc3f94b4b82c2056c38c81eb1119209e0ad815d111e041c413473782b6057439b4b4382c2056c38c83b7075a22342a08886909b056c0ae815f0e8a041c3b0484b8c8e045407d425d82c205440ae815f10462134425870b0e9e212412e82610c1a090c0f583b711a61ad42ac48a9909604144544b41820a126c455476782b605740af8767020a1d3a326c0e9047219340a24b3f82b605742da85b10c2922460ad815d0b5e1cde39b8890967313dc284803b007e0e82064c0c9020515ee10985710af6080a596ca6d06112ca6821832895f32be46c883ef1dc12be61f683f11b0d2bd60aa815902a61be401287e2809b05540ac804c95df073c0b749f19f7602c202fc05f13e1093e12785aa95bf0c9c1dd832887730d341dc834e95a7083c495c16912560812479c3b9093e0f9447983e2820304040154acd84b20812558c1b911cd2abe2fa8548955305840af800900592a961f783d2953f14140b0850902be0ce40194a9582c2056c546c38d01252a2e107820494fb02ec1884a7786ce00e429785bf069929d60c08a2b0065021e1df8086849b09341228170878f00ac01883c70d7d18ae121844501fa18ac0504a7186a60d5434f4a6f88ce0f4a536c44f088e0c9a535c5970b2210842d54a67859a13342c6860694bf00d40ea8091059605ca520c03d071a0d2a51dc9e3201e158a51cc7a70c9d07ce0f9891913c60c92517c9e30ac60f240174a29895a04ba1bcca29145e0ddc1bc8f56945f3d941b98f5a85a70b4c26a814c945709240b84a299a2e343c1b88d10810f07c404380b0944b131c2e0860294430b24160814093af0b444eb44d189a20b343014a1f93ba24e450ac325065218e626186389413175c2e149f388c60f4a4f8c4ab0265278e1e2856293bf07640b949dd807e0d2a4edc5910b2e112c2d549d789a241924eac32d0621271601d81cf1327264c0a149bf88f60f924dec19d052e066231cc4490c7126ee1bb8342936706bc4cdc26f033525060b789410339019e0d889c700ce15fc14c800d025d265e01f8141132705bc4a0c1990582091c4a04979833a25040cc49658596133c0a6494d8596134c0a6494389a613542a8494183ea0a5c13e492d87ee0c42491c16102b6247e0e7809092330ef42a281f30ac5245e0e8817291eb133c0a448f3888e23662658308919f17d42c748cd88f60d32162c2c5119713240a548c9806a0294004850700c60a8c09748c7807a0d32460c24b0b5522ee2c58bce9173112c2d448b1888e0f5c217465784a616aa2cfc2ad046e3ff2090c49b0f4e22fc32b85d3024209a40d5423d847a159c2cf41e583ca1562428c4cd10a122be04b8861899e2166165814a90a30b342c68602909f1164081483580160024099482b88b216aa414c1d11739127e24f84a507c500860108fc488ef008423b4639804218e2401c0212009142e010900686130084285427d80420c2213dc26504d235da112c27b05d609f2111c22505ea088a30ac61511551cde08388288e570afc2f846c389820afc33f46a5906a226408289c08d071f64430810910b11876052802c8c330484323861f0c89146628c8af90b05185e1a1836f1faa0ca230ac9d3020a2132309c2290b2115fe01b80648a0f0024466450388ca0f4a27ec03d013113d620a83d487fb06fc0c643458b5e224a182c03f0335050601f819c81af08a44f740d5845a160a067c5750bdd02762f1857e8043050406b80cf17ce2f6406a86170c2a184c28184fd17522f840108bd708060fb4182809d0a1a28a42d78a2a813b186430a809d0b5e2892182c14101ae2ea45f0802117ae0fb427e85030806033c27a847d17b2035430c86171442143450f4021860a008406b81411f861b0c57780b3001618bc1a240cf860a050406b80cf0c2a184c28384fd09ea22bc40183fd0b8a065423f836d203a1b0a182c0d70282185430983050d4a2f9a1a2c00f153d0c1606b814116ea033c0dc88d885e709940c6414185e618741828141072e0d14341461d9f7205021a2c2f3060a0dbc1a2430186a21b120a0c50705e60c1406b84f50742033c0e780cf05e60c1428380d709ea0e840468301000e00240a0430180060bcc06780d506560c1428380d709ea0e84043808d06de140c180802d02060504062885100c50c164a680d485e7033c27a830505e60084479861d1fba41ac0ed461d81ae141c27a90508857085c0b34279834a404a06ac0d5019e0c14179827916f210ac1b78fdd03b61cac01a861c8e57035c06781b90c32185428384fd06da250230ec4f505e641a2215c0d504f22de406b834517b10bee0d8836c84f303545d7830f01ae2f6430c861506a20d5c29781b114dd035606b80cf0c2e184c06a82fb07fa200c21589c70b2205ac13c8be7177629f42b6c357061d10ae17d80d701aa0ff44018a2e87fb00847e184fd09ea11fa17dc0d505f60ff4493903087fb0bec06a842b1196)))) (q (q (ReplayFast.packedGroup 6 0xa1427b81510a12146c40c83b7047e1a0c2968899008e126409f86b30c621a3c353809f06ba0dd4036833b1136151c1d0413f82c2056c39083b70aba143c09f423f876e01140d5865d0c62028a09fc16b10ad04ee0b0815b0ae6045c082872102ba1844306881911561484291889900d6011c521411d82c2056c2b98117020a1c8427b815d05e2078c0ef81eb0d06219c40c8523023a04de2a181218b92181208ec16102b615cc08b81050e4207ac40c815d03c61a0c2928899008e148c30a85c7068a29ec4e38b8504c62e7a03ac15b0ae6045c08282850ece05440ae82f909fe01d426c8439088a228c3998b5d047e07844698b690b5a177c59f407582b615cc08b81050ece057403a8239048622043998b5703c2046c30a8b41167e03943608ff1023a12e4451858b16b104762f7857516b1046e17c84ff0233172c2ef407582c2056c2b98117020a1c84142876702a218944698ffd05d21a3435786cd117e41541da811d023601d433f8119135d01d62b98117020a056c44b81610e420a14284830309ae04842ac88190ac604dc30a85d3068a15042a18075113504de0b0815b0ae6045c08287210ece057429185210d062264022844114fa0d7a090c4d700da056c2b98117020a058439084f702ba1424178853106f6226c1d083a306760c8445184b903c218142e485271132011c1ae411b82a2045c1428ffd023a234c36686250d5e187c0b0815b0ae6041439084f702ba0bc408d809f09ae011402386830d4a14b429286151032174c5bb85ad068a14c4302411d82c2056c2b98117020a1c84142815d07620edc35288190a42149430a8683008a048208dc6250cfe187c08e809e822f057c3d7828b0e66111430782b7022e0584396815b111615cc0a8811b139e07ac1db813f027604dc315411b82b6222c2b9815d0a120c0c08d82bf05760784488814f8a86158a08dc28b0e66183c15b824f022e0584396815102ba142418185630236234c0a786cd11d20114539806b0a42185424d85d48237057c3d7828b0e661114307824f022e0584396815b111615cc0a8815d03c6077c4748911023614942a186151382078424d85d50762130450042b782be1ebc12187330472173428288c0849f057c3d78505049e08e412185cd05272304399424f89fe057c3d78505049e02dc05d840b1395093e0b0872d049e23a40f1811702be1ebc2b981510526139426f844508821ccc30d82b705d10a4e0b0872d049e23a402281e302be1ebc14984e10cd90a4e0b0872d02be1ebc12788e9008a045c81a428b8a0a0bfc2d5424f822e0584396815f0f5e056c44585730a0a0bfc17c811b0c2a183424d814f05c607ac4e785ab0a4a1ccc4e08567088a0ec40238959044e02dc09186b10c8604e449f80fa829f046c30a849b02c21cb40ad888b09ee14240a789cf0a4a27041d88047049e187c346809f06ba01b40388073067624444e185450741093e0b0872d023618540a789cf0a4a2704023811702be1ebc17f82f90c8a165433380b7044225620a7c60d02c21cb40af87af02b6222c2b9850505fe05440a785ab0e65046e08b81610e5a057c3d785230a5a273c4e080470932046c3228123016e093c05c8958849f0bfc17c82208237058439683b703d613dc284861f0d1a1abc323835d0ab201b41bb833b0a620e844e141178ae60b7416f828f02360a2c08b829311d225644e98523139e058439683b702be1ebc282866d088a093c39948498d320ffa1acc1eb076e0d6240cc15b02ba212408288a68e6715cc39989d08c2b15cc0ad815d0c29205608288148e67056c0ae88a88b9b15cc0ad815d133a21fc08388188ae7283452a8733117a172456b85cd11e20bc417c82ff06062c6c5938b031616087c108857302ba057c1f383f113ed23c65c183e4917b283452a8733164e2cac47885cb0b92178456b83e5081a22f458f4ad782c20574002800300c214b403148f185e20be417f830316362b5c5958415164e2c4447883d096f300e41a64a0f8b321462506ca0f162e2c9c58883571419283e5938a0f069a00fc5828b0b16062d561088b35834a05a2591c5270b91283e5888351164e2836478831293ef037c55b48f185fe0be418182f107ce0fb41fb8b1b166a2ada339c6730d991cce5bc8b05170207445bc8b0509ee0bc45918605170e1ccc59c819b11e22c5c295834c91e32c8c27b82f10c0a2e1c7ef873382b62de458289c714aa2cc40b08939162e1ccc1bb8b548e6705840ae8733141e270c41d85b1008a011c50688f10a5a27da5c3cb79160a2e1c0a18a84970f2cc427b82f10c0a2c8c5bc8b0505fe0be45858b271606087c1088b87162e064c1824b8780da13dc284833b06ee0e844bd85b512a52e0e2138ad71627004c5894b8196f22c140ce803b150a003c56b4b7996622c2c1328b7896f7109c1f24b79964e2c2c7e58b0296ef07ac2ac4b07888a2c1a5bac5e30b091ce6132818a8e6300e41b3834c8e5f1cbc2d985af0e611cbe39785b50e7111b624685b308d92d56542803b012522b60e8816e868b0d142d985b111590d161a2888a90971e9c2e9472b8c7e18cc5aa439b89ee14241cd842717a91ade260872a88871adc2d1413f827e0edc0f5867f05d2046408e863120aa191c09a80fa827f07ac09f414f83d611141218293029e04fe09f813d0272) (q (ReplayFast.packedGroup 6 0x122c3f985270fc9045e366815b02a2057427685d3012e1fca07ec15d02c2056c37c815101fa13b41d883b70fca14943f740fd82b6057407e40a380ea15cc03880730212056c0af815d02161cec12181610df2183c0a880cf0d06028c07ec48d09161fcc29687e4814715cc0ae815b00e201cc085815100ea183c08481610df2057c39d8243019e1a0c05185290fe5033e14181e311a5028e03a857300e201cc084815b02be0574085873b048611140b086f90c1e054414385d311a61b2c0f581e30d4e1fbc34183b10a4a1f9204dc0750ae601c4039810902b6057c0ae810b0e76090c22281610df2183c0a885b509660acc04d87f3091a0a1c2e986cb0d9a1a9c46983b1076e078c3f287ef0a4a1a0a04dc073056601c425985b500ea15cc084815b02be0574085873b0486058437c860f0a0a0544284809b09161f94290852d0fde1a0c0f5828306b2234c28686db0fc617c42f785330aee0ce43f383210fd5026e2b9807100e604240858097056612cc2da807502b6057c0ae873b088a183c17f815105e219ec7f885ef0aea15e411a87de812f05740b0815b0df20ec41db87e50a421fba039c57300e2025c039810702ba122441081610e02026c4128075109a01bc0b0815d0e020edc0f58243088a141427f80a10c5a24fc81389ae812f05840ae80710ae601cc0838701013620941db81eb096a01d44268243088a183c0a88096813705840ae80710ae601cc0838701096a01d44268243088a183c27b815b02a20bc408b809b09da1a9c319863f0d9603f43fb81e30146207429080cf0e6e1fec2d685af0cfe078415d86050a861ffa07ec11702ba2134121844505fe0be429187370d46202411380b7135d028e0b0815d0e02078c02480a2819f045c0ae85250a421fec2e98736813701c42b98073020e05740b0870100ea2134121860f02b60ec41d6881d103e14943fb809b03c6078415f80cf01f9045e0ae848d09161cdc290881c812f025c2768633014103f60b0815d0e02054427083b1103a149429087fb0e6e234c36685d281cb143c4d1407382b6058438c857302ba142418180731696078c0ef868310c6149444283b1029e0392039c07102b605743f0848f02c21c6403a8573109a090c307815100e6078406780e507620edc1d68885111a221c292852112321a0c39b8863051e174c15e904681cb15cc038815b02ba078406784b30fc2123c03a884d088a183c0a882f909fe1a9c36580e502321cda067c2f909fe16b42ef889080e701c40ad815d0fc2123c03a8573109a090c222860f00e6056c0ae87e102c21c640a88509060603f444685631686033a07ec151076e033e39584ec80e7056c2b98071109a01d427b82f109b6118422f84b1095e221c444809b111a033c3038605073616342e48527118e01cc0b940cf82b605743f081610e32090c222853116ee1cac35a409b8a120c0c2a0856280eb15cc03880750212056c083828b111d01d603885730a0a0bfc2d5815b02ba209c08587f080e315cc0b0815d00ea208c385807103c607ac3fc851f1031025e09a813d209203f2039c4f70a120c0c178854703b60e842938b39069901c60ae816100ea1c2c0ad87ed00de01c417c84ff00e616b42ef40738a0a0bfc039809b02ba058403a870b022e056c3f6815f0e9e0bfc178862b01d208d440d407382ba058403a870b022e02843148ff10c62208c0ad87ed0562057c3a785730aea01cc399862b01d203ac09c881b108a17bc2c681e080e701c40ae80751046056c3f682b102a201cc04b82e9050614a43fc409782ba01d441185730c22146c40c407382be057403a874f0472206c5ab811a80e3045c0ae8075104615cc0ad87ed05620584385811d09ae025c03881e100e60284314813b1fe2033a09dc15d00ea208c30a82870c1a056c3f682b102be1d3c28282ff02a218c41748243013716a4399407380e2171c0ad815d0ae6047404b80750fda04d457e407182ba056c2b98615023a125c35280750fda058438584f705e201cc41d809b00e220042a38b230c09026e03a815d0c2a04740ad84d710460a1c30681170fda0ac40af874f02c21c2c0a8809a80e7057403a8615023a056c26b8823050e183408b87ed0562057c3a781610e160544039809b8c9a206c5ab87330486189430f80a0812f18540ad815d00ea1fb40b0870b104615cc27b82f10b5a09a42d885cf0136078441d860500e62ab45bf81d3012d04760ae807510461854143860d022e056c3f682b102be1d3c0b0870b0ae6054408e85b103c2026c41d8073097e1934583881b16ae1cca04dc5ad09ee0bc40ad815d0ae6185403a88230b62078430285310a0a0bfc04d85ab04b904760ae807510460a1c306815b0fda0ac40af874f0ae6141417f81510ba61b043668ff111a608e4121881b0e662d5c0f084c116bd045e0ae80751046056c3f682b102be1d3c0b0870b0ae614140a884e909c20ec41db83ad0d4a206441d85250a4218543fd809b0ba61b34469823904860a4c40d409b8ae613dc0ad815d05e216b42d881e10a82181203ac57302c2056c08b8767020a1c8408e813b00ea0b5c1308b5b0e66111409f86151682039436386c9127e187c4d780fd022a003c04d413f8ae6045c3b38105023a04ec03a8b5b0e6611140ad815d056607841578867055a220412f81610e42) (ReplayFast.packedGroup 6 0x33242f7859912b5157e31485790c36157c4a4886b01d61e422afc23505ea091c097861d0abe2154437887b0a260c5c697455f81d61d0c3cf87950abe1dc230ec96310ee262c45a855f1025186e4ab886d01d61e4a30ac82907c218ac00280030c2a045c2a8854903ae147428f8273053201a230ac5fd12fa25542f785770c3a16544a384f909e209242418235059a148a2fec4c9029116564aa85ef12fa15dc30e8632898f20a41eb84c30c5610c427c84330892112c226896113061e6c0ab860f07ae25d41d583dd0a6223d426388750b5a12fc2ca81170b7e261c2a489850d6e147436c896b092e1a9a2cac9550bde03a44a385230bf608d417a8247025e22cc408855f8a26041466d45238a92146c2e2407380ce12242e084e50abe148c1ed849d0a5a1404278844f08a611441ce858f05a6165403989c70bfa0de62f7862906f21854131861a8c5325dc43980eb0f3117f64ab895310da1e4c4a7809701d60cb465e4595919e120a0e5c56103961532291c3e10b9e001400186290c5617f431682250bea233c5578fe50b2a092c28e851f1fd2148c034462d829225f44aa85ef0c5a18742bb84f90c67074c4a345fd89e217f42cbc5971182163a316c97d0292120c2bb8119119d18ae26280a28abf019c24485c109ca0f5c2e7855f0c530e7c312c97506f21854252861b99ae33741b88cd48c2b33fc67e83711a09157e20f84c307ae028c30a82df0b9a11c411242df86d2157c2a48aaf0bfe09d40da82de8c2b107c26183d712aa185427d84a306720524408896110ea041466d832d19a9185605185cd0abe2abc24140a38a620e742af83bf1302028c39345cf9052271c1cf825912ea08141bc4067891217041b3891d0e6211ec23a846f00ce173c30d86148c3f32e42f78fca8af315e443b80e90f3918764be887512aa03d42f7461b844a0524272843107ae113443a89550f36039c2f745cf89120d9c398846f123a019c23d822508ea170427285cf0c2b0d9c398846f123a019c01c902d08f6089423a814909ca0f6c4be887512aa03cc2f7ccb9196e098c65945cf87ae107c4aa85cd077e0ef41dd872713022584489832d1a1e33f41318cd48b9b0ce455483088b8333ac4ea8cf08b5734cc6978af11a6116a64b1898b12ee025c1968d310b3234ca2cfc013194516562b085488af303d4077875e8aef1e6c07588748a5b0f8429683e48ae723d443a457186e2267a200c0b3001a100409380e28ab30e142af854c8a8f057c0ae80da8a8302cc826832915be0f942008a6d098a200c184815f01b513962728cad041e3462296c49d0815149620583e28a470a9c28585c4898f120c27884c314610e8e0da81b304f9019e262882900ce0efc1d144898912131c1d88d4719b2344c286cfcb04b2098c4e38d0089d3067c12c830485170a2c1b381f30a5d13961088217193d1386108848e898f131c69684df80263302263c4c720161cc226ccd3109af004c66344c7896a34ac1e9846519a912d600989d5198512c60b383110a2615c2252c2630409123e0b3830d82ea0c32245caf302cd122624383b119dd121e1308cea890b0cd4192446199e60fb4677445f80724072222c49d094a0d32190c3e7155a0fdc190444187160ca2204c2111a1d101e0598c98876f003407043b5865a40da1d8d04306bd0eb650a834e873711ec46688f3069d0dee24e830886eb0844688435fa09e0c421aec40909f2101a1acc0b301b10d1611482008643057c0ae80df15010b8e1318fca85bf0a6c29742dd882640f216cc48100e10aee1338204856f0e2c149c32506520d2c31c834e851f329c1fb8d4680eb00e41a5807500d50a2e1c5891c84c3004c65a425f87da0fbc656425d88f61cc212ac3d30626116c1a8834c81870fdc10b831306a2030c8098113033e01a2127c60b0d85090e140859e80cf00dc03341eb928205ca051c1eb014508fe0e6816e844f265c0b941e180121872064c4530191077e01e8a8c83a70924081414f938a277a09fc4c3116104f601d8922827700ec48f413983a2154209bc49b0d0101ce163807280bf0a8c02f4135807a2a52090c4550cad047612a882a8237112c45d411984aa213a08bc2c7144903f6128810281cb0efc05840cf807e0d32051c3b7013e19dc5bb409b890e13bc24240979a5e35241b88d3880eb0efc81680b080e71704263860480e313dc0ad815d05e215cc03880730212042c04d81e10146025c26b84db09621f9c03a87f3050e174c36486af024205740b0815b0df214c42a08b770fdd01d60ad815d0ae601c4039810b0212028c04b846109b6135c03a815f0e76090c0b086f90c1e054429387e50a521a0c035804914d20d74182869114b6097c06740a385f213fc2d685df16a1025e0ad815d0ae6026c0f0807500e201cc084815f02161cec22281610df2183c27b815105e2028c16a82af0fb6046404b87f30ba61b2c35383b7026e1fba04bc0750c1e15cc03880730212042c0ad815f02ba1cec22280a305aa0ab43ef82af0fb6046408b865f04be0b640b086f902a2025c35086af01fa1f9408d86830a4603943f7411b809206aa07ec15b02ba148407e87ee8233056c0ae811881fb05740b0815b0df20396072816b0fad028e0ad815d0ae601d403880730212057c085873b088a183c05180fd0d060a0c08b8119891a))) (q (q (ReplayFast.packedGroup 6 0x10541938d570216341c127c263048303dc103410b83620de403484551005028e1f6850d19b1019e033810b00ae0aa41f380a307c20f8c2bb840d084e116c12082c3155632b469e8d4b1a0e0fd41f989eb034606841a1834106de0c2c1a983250a320cd42ce80211ab209a42dd824f02210b0e1fb8ca9194a038e1a0830b141d028e02b82a907ce139407182c31a7a331c1af83df084e028c120435f88b60f7436842c380ae038c1f383f7080e329416183df084e2c3c12042c387ba0c9c1948adf066e0dbc23b899f19610aa601c891d0e6211bc1c08389205a0c241ee857284af0aa412b80d9090e13641618cd51a1e0b8c67e42c38026187a158c46506860c741ea425784ae135c12b801307ee3262154c2a901660a3a154c05704ae0aa41fb84d68553004c203428f8516135c1f684de851734c41f68d2c850b249c505425f9a260fb468c42579a620fdc65142419aae0fdc657410b99360fdc66f410985a21642083c2c104f9038e68c83f7193d019e67983f71939015e12f828e80a312240338051001a02cc20085410a8e0364291842306120da41dc805705860aa4092809f815e01aa02bc0b3001a151c20085230a82108c1848427081a027c05980d900ae355c68d8d0905c6338202bc36901660364204831106560c941df805700d6067c0b281750a26201c0b84057801a034c02b409f8166148c0068541084e16942a3840108460c241d388f5000e00e407183e300a6013c22d809713061c9c4aa887511be183c0ac81e3013e0a0c158863105d209040b34097866a0c941b7834306ea34f202bc3350059014603384890abe0ee404b85230a5a0144213805505520bd40da829b046a05cc82e831106260cac1a883250a8a14ba02ac2c104ad014624480670516157c1dc80970a4613941af852d081a109c47a85a500a201541eb84a900ae33446598cdf19b63384082c59901a9015e02b81050fba042443c41058216205202bc80912b2041c436405587c625544c188750946015a028c52d084e169447a842308160f8c4aa898310ea120c028805500af20440828cdf19b61664670405580aa04bc17582f50bb208d42e2852f02e6150c343405180ae147c029805112d626044088727050a1264082861886bf1224033855f077240b404bc4e5000a000c04b835f07b20b0c1128fe710ea0aa414c83db0af310742b9c337064d0f6e034806110220da40b0810708ee25fa1ecc3db0ae50d7e1ec835e8ae725541ef897f021615ca04bc0971935157e01b88290362271c5ce81f30abe15de01b902c893b16fc24e455f80063f64229c52f00d20a6c514428b80ce122401c83670e622334237828b044a40b41ed84e508a5148e20e8a6d07c10f6e2fe83dd07b60c9c4be859512aa115c2bb85ee88a7114c213835e851706c44e38b9d0516127614d85de88a733cc64e8ce7196a33d4227c213014708b410140678912028c03344099a96340c68a82e319b50ee6673839f99ca0d3e666819384c605264ff820681470d6424383110292004c6878cd519fa028c2524149997a0cb466140c384c6043a051c4091a6101ce1a783b911b1019e24485c100ce01cc05180c307ca0f7c002800303260b0c0a4840b06d612a40344149858610c40a484e50a0a113c2298451073e164c1bc85231fd10de62c98233173a07141bc439f873e16a430a862b0af2080a1bcc5930b1e08c430289b304f90b0e0da81b105533fa41398257858605ca0c9c43102920e7c27289c70326102c227845306f212720c9c4e506d612a40c980688187139406183d9088e095c205849f0952129c1548563032614ba154c1b3015a01aa061c39f0b9e1892051c07300ce12242e084e51052028c1f283df000a000c12b8431073a030c26382a904e606d4291c2991fb201a2154c431029220a4154840b089e114c228855e898f075c0b982cd0aa10aa61b584a9094e01a42e4851f039715342a481d70c05030e12b8431073a20a406182250bea0b7a061c25708620e740a4882909ca01c40e5840b089e114c228849d0b26233c2f782290c52148c061831710de03ac3ca40c389ca21dc06189888397072c25484a7098e0aa42ff8424886313bc278840a84af13ec280840a814720a403980670b8213940518447081613bc27d84ff0952129c218839d04ae08942bdc5f50b85095e0e584c70b1a17fc2c382a904fa095c128817084af187412b42a9836a0aa2263c1cb0aa215240eb851f0552109613e8231022f06040b840a3891220a403980670b8213941f1897f000a000c47a8875018625541128117014625d416f84cd0bf616f42188273130a10cc224827f053218344b0881107561aaa16fc5490a36170a051c4cb0145045e112841f084a028c16f85cd0bea2822061c5ef0216167c04bc0c319bd01ce03384890b8213940398117073e025c26383db0a5a113c22885a90c2a18ac0098d31194615ec699462b998e32642bd8cc88c2b343c2d5c0131971131e1cf84e512fa25d418e85aa812f0e7c27283d7098625d421885ab012e11241968960822f1394263861507b614b428084f1089e114c22881168a47343c67e906d1a6912764ab8953129e186c18b8cbc822f0e740e5849d1052139482f85fd0a46045c2a8854903ae147428f8273053201ac4f8861d82ea059a291c5230bf6157e2af8cc71986) (ReplayFast.packedGroup 6 0x2dd235ac44516591016002844514da10121d6ca41071a0eb2333cf4d0166368a2e7c943029503f6009866701fa385c7098e0b0b9e1aca333c01301fa382c07e86668c4b189472946b39c2202cc6b146b19cf61abe0598d768d57064c75f462d86a2141a07ec62d01fa2c92316c62d01fa004c6e78e2505c637e2316c0fd0c591a966ff80b31ac117fe20986ba81fb03f42ff832d00261a9449685bd0bdd1a9600980fd1be117fe07e8b148b3b38fc0598d6c874f0cb4180c3ef062103f62ce83a7062a17fc05b820f00261a9435582e302d2067c0d28c310022331c07e83010a0d1aae2ff8013041e376c1fb84b11bad1a966e982631f9638e22ffc5ff0b3a004c34882630d4a02cc7e58e3e8d4b1a441318fcb1ad91a466ae80b31ba919ce6b480b31c6917fe2ce83a7002617fc339868f87da19de10884b08ce738e41588dda8bff391410884a51bad17f618e86ba8bdf357c0598dea8b9f0cb4496459d8026167419685cf125a17ba2cecb150b9e1a941fb850d0b3909b6339826c8b9f173c2fe85cf0026004434886768bfb02cc2ff45cf8b9e004c2fe8e048b9f173c00985bd0bdd173e00980110b9d140e1f685028d0f362c0598ef28913004c6fe43a7874e122430cc0131bc50e9e1d380b30912004400986191abe37246f082631f9237c21d3c01309120e9c6f545ff80261a1a2cacebf09be33ba244c489002617fc2ca8c230d1e02cc6e68d63042e3f3c1fb8e0a8d1f0e9c0098e110b2b17fc00985950912084459a82e3183919361fb84b08bff004c70b80130b2a0e9c32681a51c7e02cc2ff81688c9b004c2448c308c57004c61545958026193434780130d4a0044348862b04220fdc06185948d4b004c2f7c0110bdd1a460598d6109be101a343c6871bfd1a3e00983a71bfe004c1d386878022137c6604683985602cc60c433988ae0ce2340c4d3029519de6cd84df194d19b66a384df1e7d0e9e009866d074e382a315c62b1bf119b61d380130ccf405c188865f87da385a32ecf1109be3462326c0111bee137c65c46479b26137c64f45fb98ae137c60645ef8bf638121d3c3a70bde2c921d3c5ef002637b419683a7062119160098c1e8c87084c31cc115102118ce09582990546066a316c0130c57137c0088cba8c53004c6f0462589be333230fc4df1939186626f8cb48b230fbc2c8461589be33ca301cc4709be302a2f7c5ef0026180c0d28fdb090e376a301c4890c0630942de8c308c1f18fc366430d841e0c342a04603802630b22ffc20f1ad917be2f780131c0a37e42fec5bd1c0117ee26f8cc68bdf004400985cf09be331c2de8cba8b9f137c66145cd8422083c6ce45c189be32b22dec3ed13a916a611489168b4b0044659459f8026372a2cec0130b2b2754700459187da36722c6c0131c2101a648e87310362271c5ce84c5123201a453b848088a7000c0028367123a06c44e38b9d1232114a2c3c00f1c41157e0098df88a8b003c7054541841e059a296c0131bed14660098e088a1b083c0614069800600141b28b79094601a226fc005081113667918e9304c63d5226bc173048e05ba25ac5e10a7d122618a8011013d121e131818a88bf08c40b94409827a0fd60e7899313dd0fce0e78b9c874f0fb46f84307953600b2061c0051255027e0018005013e02cc18380a506ce2de428380630186116c0cf80c5005605d41d38ee91f363f6c7ac43a782ca044e7768fd71db1030e05280b3000600145bc850700c6116c0cf8113018a00ac0ba81b1074e059406143db802637fa061cecf1cba030c75f43a782ca0e9a1dcc0131c150e9e1d380131be10e9e1d383ed16490d7e1f78312813f010c04f8367014a000c0028b79077223220f0c0131bd103f61af84f309e20ce4052800303c203f401743d9821600aa1ebc0131c810ee62518062876f0fdc189435f800a0d7a1d3d00b16f10de61f683ef1b6d0d7e0528fc101260c86167814a860f010c04fc09f1a3e095e0098cba8217040c22b802e819713bc27c842c80eb018403284ab025d01460288209013e093403a806706f2032c213821f05d608d40b8817502ce0ee2065c32707c20cac47f40a386d60c2203ac10b00ea028c08582090762351c2588d4280eb093401c80cb00ea0c1a065c73106ce00e400180cb01c606d4034410b849a042c10482568217042c4e3429d95060c3a147c00501c60a7414a819a84af339466684a519cd027e0288209090e027c0b3817502e22784687409f851e095c03383e707c20f8c190835f049a088c00684c304120e9c10f82f9053e06d406e83b708ee0da404f43b78906127c0358023002605c44f08cb8874f0034226844901ba013c016432184460034190828e86f30364111437582ba0584030435f851e019c4db822280eb0d9c17b829f036a01d2190c03900ce001a147c28f04af082425a8ceb1a6212c4697410b852a087a071c24d043d025e14e82950609019e059822280a301441f3832104ae019c08580b30802413422f852307c60edc20684270846116c18480e3012e059c0ba817102de092482c40e399e633c467680e319e9042e190825700ce1184085835f08c20fb466c850d04bd028e12f80a306bf351c69e8cdf08ca28dc35d8d4685870da405780648217003401c82b706ce247439883810712116c12f80a31a8e337c66383d5081a)) (q (ReplayFast.packedGroup 6 0x27e04f82631f9202d404fc11d09c2027a08ec0611c0a143404fc061013e0fdc1098fcf1bc2307c56689c6813f01846f84069824a01a41f6870100d201846f480c3042212946fe4069832604941e58061013e38e47028069000a35b457b8a1f056e0dbc1c48381051e07ac35a81b9039a071404387911c9600140d789b30336394430282590532239c06f82071c9e04743094125813e01842ce84e10bdd027e04f82631f92027c05ac26300c22a2c6f8409f813e02dc1e580b4813f018404f8e0507ee084c6f084b11c01027e092828504260fdc05b80050a1a114c1118633013e101431c8c4e850b01842868df0824b01846fe850d1bd1048671e80b31ad5027e189831106a20cac15480ce80c3027c0308125016604846c18ec31d6e0fdc0604121824a02cc030861f00c2048426f87668243027c0308121001e1892090c09f00c204841fb82131f9e003c30184df00a10486030800f0c29027e04f8061024a02cc6b981931b09027e03080fd013e39640c98eca813f01840908e630326027a090c09f024a018410982050406098c114822d02e2399421383270242164a04fc09f024a01843b3806101662cf414e835106ae31243368284813f04940598061013e03f4002800f05862ae46c48c9d075a1a1a161c00f00c203f400282c306720d3c1b4ce5904c63f24776434f800a1cb41a743399d961cb467342c380c2396c0c98ecc85530f741934293808e2042126c00f19f90496092818300c2027c76786ab1cb9072610989e0824b018404f800f0b2904060078d2c81470da40514067842e1092030c00f0202018405986b10cba0934033821707ee3f3c09281c90d8a085c1fb8fcf05261e646354293816619b450583b7043b067c31641c98006001467c8b630bf619b4052817114be0edc0c0835107460192092c4df0d89019e033800f02020184059865d0c8e327c09284cf183504963368a0b033e1702033c00f0202018405986b10cba09340338125042e0fdc0e48d111e163f3c633866d1416067c316831283931dc45478fcf05523032092cc9f0ee2369a033c00f0202093403080670166197400281830c8e085c1fb81251a222e441fa4125800a1dc4547821d05260e241c086b510ea03c407980e7128e25f4310879a8203093432e80fd00c202cc6d283f703d21ac40078d0f1f9e31940528003000a404c215819f02ea0b0c01783390055018604f865d172a03f47ac80b5001e344c3b88f6300c2133c6344061800600140528a5f02020e541d181c900c2049413e46b1813e19741268e7d0d621e661fb8677842e12c232ec4e1049910961fb8fce84bf0fdc6cd424d884a093412f800f1a3203f47ae87711ece3c44059865d141619b42678c6e8cdb000c0528a5f072a05ac017802b066e074a32ec19f034a31bc2e0c5070a4f0d4414e4395814a00147e08091072a052a267c3570539097e0c1824d001e1972126c30d04be109412680b303263672214c26315150936212800f01660c342e0421d82b6051c0e681ea812f025c126821c884b027c7b8825f013e003c0c9866c870f0e541c3830886d710a41ca832884bf097c0078e8119be137c2938e7084bf097c75087710517003c66f425f81fa3a6a120c4cf0125027e120809f001e097c1f683cb016a140c07e8b03199a39641e88573081a0d5c1938adf065230dc19b83950515097e00782410c2a398c76181931da50906120809f0a060f2c05a824104be0dac2708b29013e003c5858cd1070e0e542b9903b06ae3a0c61d842105170a2c184436b813e090428180fd1d3239dc120825f0ced0a16052850702e2297c0c083a28483003c142825f013e2ca41b784250f32090449d8e80850b027c07e8e9b08ca003c69884df1e560d041a8835718fa141c7ae8b1d033e0a12145c003000a0294093836b00c5097e14583ed013e003c2128799048234647408ac706a20d5c12f8c6e84830904293ccdf13d63fec0cf81a5031a310412c82650a0e3acc1a88527144e0d023ccca3d1ce1109626f8cdf158e0d5c16fc05118250a2e1f6809f01fa3a6c7ae800f05163cac120c26304821aea12fc507033e27aa07bc263040e03dc1e8424f8bea0b7c2e18393070a175c18440ed838a109204fc09f001e097c0768ced1dee0fb476684df1d7a0f441278e5a81db027c007825f01da0ec41f68f371ece064c75043a589c234f2076c4df1a2234f4061c2110185030610980c101da080a12fc3a50e021dc41e583ed04be341c0c987988f23040413e43a58e020fb43cc83e70ee20f2c00280b500d2097c3c88a1f056e0e2411381cd038a021c080827d035e26cc0cd8d590c0a096423383a5040e355c1148a6a8203000c0c081008f331dc466f479182be0be40ae82ff043e037a04fc00f0f2203f404f8ee71eae03f47ca83ed0cee3e4a04fc70101fa0fb474d8f5d1e563bb4131809f18fa1e4e0d282848f23003c3c8870105170f2c07e84df05151e4607e84df1a5510960e684248ee300143964767801e339a3a1c00f1a211cde0078cd08d8b01446064397918a0e5c0ec89df142e24f4457457387a210343628328884310842b944158b32105406a4733801e34ba396c13507591cae1c68135143d0c061f790010601187e007861e8e03001412a46d1801e33b2366c00f1a551b0e1338f2e8d6b001435a46b7845a) (ReplayFast.packedGroup 6 0x5640a983c90c5e1c4c0aa86f901a21c5c12487dd032e0a64285813103f60476255811c8fbb054c0ac82a08f2305640a987130e2e00ec0b582a18e2206460b1866081db00ec01b81510c5e09240aa8153004600940fe823502de07140c880ed01620f0c15087910fb21e7e153852e8f2305540a9852f0f220a9c3f1479b9492003c527479182aa054c29782a70fae1fbc3ee851102c62d4a150c2a10a5d198656c800f150d07de0fb830583e20662063c19d033607c4151827c81371ad40a883c90c5e002c124815502b2054c1148007018e02cc06282350df2008c0b780ed0f2206bc0aa81530fae1f743ec83051336058c330809b0fd91e460aa81530fae1f7412c82970fb2058c1038b3a8c5f0b2c0a3803b0596052c0e78aef09a6008c04a43c98792074c278885887930924811862e83fb0f240fe4767862e2f12317c62f00121a3c3aac249025a1d0e27c81028c5f18843a1862f07c21d5401b815502a61d9c27d812d0f221fa23b3c7670f231e445d58ac907ee2faa3c8c791157e0fc45d9479187da0fbc567476782aa05640a9871f0fd202c417b812a8eab001c3a1c6210492040c22b83270e6703f40308ba28e031af4329817a83eb0a8c13e81f50e011cb614c8fe88e0307dc01546b596c21ad459b821116f91ad6114820316c11ac60ab815314b21d7a347c15702aa05640a9873b002e1be2340c15702aa1d3c3aa85af0ead041e12281068cef036c07084a9026119b6336867708ca119c7c146779f0e11a47c0466d9d263a2c2318e888cc319847338e5d08c6396a330cfef08d2119c77944459546104c7774073888a01ca32fc03f0331185604885f98d0202522e7c4ad0261079e0f386da896312b44e3813088c312ac098441581a204ba1c6c6650db507f60fe80b086d70e4c2fc4073888e01ca0bbc17702cd097e1f6825e84ab00fc72940518086014203dc4bf00f503de0048afe818324c428340578026015c0608a3d01ee064c75e84e11e6d061e0c98cfe81ef003c0f58d3d09c233b2060c0f704aa030412c826306d6003c0c3436b8c2a3cb212ac0f700ae3e5c0078d2b0cc22d9479240f7801e03dc12a80c104c63aec06082631e521a3c795425581ee015c0efc1931e4903de02b80f7018209640c3c14308ca0d044e38357181d03de69580f380761ad2060c465022203cc1ea40578182077c007818700ae1aac07b8255082a33ca12acb651a0503de02b86ab1a12355c1f680f6830f1aac02b84e1030d015e395805709c2018401f80070e561c0439684b083bf003c0ef80c100c2095433b905284ab34cc69784151a61077e0ef80c104aa1a3c3368fa684ab3e8c5878fa083bf030432f87428183095400780c106d60f2c03081df19ca118407b40c180c20dac0ef8057807e0f2c1c68057193a0304679438d80c2406a1b5c00f071a138403081df030f0184683826306d600e460981a504c61ac482d818686d70dac102438d80c2077c007838c8963406c656438d807e0184258836ba03613920efd053071a0dac0ea83250296006c0ef42558b9e09540078cea86f3002c6c4425580c2414c01e876704aa0fb41bc45cf8b9e1ccc347800f1a61173e3b387910d1e1e6a04cc03d03b20e442e780988f371d9c030905306f33cac005837901ed1e4679482631f963e823b3c767001e00fc35a8cea8ecf00fc35a8743807e018400780070012002c607872d19451ad60e7813d08be1ad2396c3ef041e3f3a380cc13001a33cc27284b08daf33d4362c4e11aad07ae0e7813d007607aa33bc00b0cee362235acaef039e07544bc46b1801e080c103821104c6341a355c03d0e590c7e1b883d1063e0c2c19f414f827a053a343c1931c0919de7778a131dd919b65b782631e5519860a1825916dd155e1f7862483ab08cc0ea817287670ecc198902b0aad192e22d87308bab192c3d385d48b5316a4103465f93de2bbc5108aca81af035c103465d9a1e003c706464d99d6191e0078de68c73003c7184625a0820f4230fc0131c1d179e1b8893a8bcb119c7cc4555882240f225ac33d096a172a2a9c5530aaa179c2f2867e8c2b119427a4613841e12c2303c4631549180e10884b081e3081c07881108bf70fb41d845ef84ca2a2a2e0c69b083516762318a37207d0b6617884ff05f209dc16c4595832637822c9c4631fad143613281488a071d0c70744e999f2137e0078df680d301a46ff40b587de0f4c05a8312896305a4274820488a70e34806903c884b119c202c26913490fd681e80f302210f3e1c68328876f037c55a43ad86de2ac20e0c6d70cc207021cac00f1bdd02d622d80b4869f003c6f0433983a207aa163cdcb20da377a161c2c70c0d0aa66f5800f19dd0a3e1328eb2850b08b483640c384c6099c7634069801e3402030c0fd00c201a406182851ba238c41f687010a0638a2142ce2b0166359a092c2131dd9030e034806101fa38b405b806900c203f46f38e3103d21932034c06100d23734034806101861acc32f81250e02383a092c06900c2030c35985031c2d0476256852e818701a40308e171c260fdc33b806100d2378a04fc1bf118501a60308069013e13846ed40b586a2033a04fc06900c23722034c069016a027c23283ce813f047405a809f00c20b8c06186a4823b02d40348503013e01842f740b5813e01a451e80610b39))))) (q (q (q (ReplayFast.packedGroup 6 0x294095800b1f99026e14f80d1082a04ac255850681230134027815702b2054c04d8009014a1b7c0488007049203140b5810a81370134056809b0c7a063c096409b815a013407080c50252031c04d40e189f2074c05640c7802e001a056c15302ae006c0c1872d0ec206143ae875f02d604743ac404d809e006c0ab815102b2054c0028035009a031c36f80a900fe1d740c287610532041c05640c7809e031c03f80d3804605ba063c15302b2013c026803501360a641538723053e1d540a9815900361c640c287150e2e0b9417080b701a605ac38f87110ad608540b186c70cd2086a04dc4e709c60b94170815902a604ac09880b701a2034c25584ad0e2e1c7c38e87230ad6085436386690d32086c1ff816306161c44014871a809b013c01a801b02ae05640a9804d0dbe1c4c151899502661c72026c04f006a006c0c180a9009a020615181b6809b013c04080ab007a00d40ab81530eb60094026805389560db2026c153009e00f401a885d009a293c576835715c10136009804d064a2982027c01b02a6038402980c7004a040c069812f009e064442d885f013621741858a91001e2b8204dc3c301360bdc05841918cc206943cd412f81c2031c00b818f0205049e1248743025d040e07080c7002e040c02780250c420c9c3998006820704ac09682f709f602c2063c0e1018e1d540ac815300a61c4c070824900360344081816b0e2a061438c817f0a15031e0ac81530036060c063872d0e31040e0a981590e2e0a8438940c780a600240ac81530e26038400d81850e2a05ac388802f08ae074c06881910e2d014e0708249003605640a982a3132a031c38e81330012014c0cc84f9024e040a0ccc12f031f03140034133830605640a9812b13ca04c405b80d101a61c8425687170e3e1c8c0998fe90e3104ce2b584e709c60b9417084dd0b66174436086c70d3a19a434c821907fe098c1858a530ada11b2070c15702b2054c36f80e1018f0a8c02c80c709f604c2070c15902a6055c36f801b030613ac17382e505b613740a8875b01c21d840c2875d02d60b240f881db0eb214c4099827d053e1d7c0b181790ca22c0436a86ad04d217c40f2876f0a861da2099c15302ae1d6c00d82450ebe04760b18b0104c62cea070c01b03061cb2063c0590d7d02b609590610016038204dc05b08c1006e35a809b003600dc01d80ad018e054c0ab81590dbe07f4000811d03f213ec1e1813105461e7a08ec15302ae056436f81fd004e188c1e382f7023a04c2063c0ad0d6a006c01d8037007e0014000809b02ae056416582d3029a13bc27984c909a6418c098906105ee0a9c05886f70b8e00b437886ed0dd216cc1e08be5067a1baa056c6b5003600ec01b803f0136055c0aa815902a61cec36e82cb05a605340fe875709de13cc26484d30ea202c43a7874b0a6607c42a78bdb067a0db43a4405f8596232a00dc01b0596026c35a8151015a271c0ce819b03da06bc13e824b048a091c063818f00be002c015405f93ca055c0ac86f10dea1b9c02f81330dd6033c27784a9029a1bbc04785690dda0cf45ef418f81061afc072c4f30299031e0f6815702aa056436e80830c46031a056c6b50036026c0ab815502b202b40d781b1031e039436e418f859604c4277814a81cb006c16586b5015a06bc0c7809b05ce0b6c26e815702aa1d040be806d010a1d2c0a5827709aa16b43ab8539038217c2063c15502ae1d4c39e87470a262594072874d0e960c8c3b340ad8d6a006c1658199015a031c041817d8596051a063c09b0d6a138c17382e505c2055c0aa815102b21b7437182990a16041c12582470dce1bd437081630352196432d86510d9205f4351850f0dee1bcc2568521106a15fc09840ad838e051a00dc09b0d6a055c0ac81530dbe006c0fb80ad02ae026c0aa81530e760a640ac86df02a2142c083824b048e1dac3ac80c70a26143c3b187690c46285c4f140c782ae054c3b5875f09ce138c17280c70eda1ac435188b70b45031e0ab815502a6173c39d40ad82ae026c0aa81530e760a640ac86df05ce0b941708151008602b402c850b020e1d6c123875f03561d6432c81630ca205e200dc2cd02b2026c0a981570dbe054435a81550e7603b40ce81f109ce138c17282e1138e066c063824b048a091c3b58759047a16b40d6876d0d62110c289850f0ec61da400d8543145d08f60a981570ebe1dac0aa873b09ce138c17282ef0eda1ac435186c70d72168c11e850f0aea1da42a1860085df0a8c25842cd82b2026c0a981570dbe054435a81550e7603b40ce81f10ec21dbc4e3819b018e0a8c16682ef095a177a177c15302ae091c3ac824b0ed609140ac86df09ce138c17282e10eda1ac42d884430a261d8c2048622859b055c0aa81530e760a8c0d689e50b8d06b60ab815502a61cec15185ce81db0b24160819c81371ad41e4862f01360bac1778a2105920b04166819d09ce05540a98037007603b401181fd01ca02c42a784fb02622bd43eb87ef0fce1f6c3fa85110a6a2f6c5538373076503b605b84e709c60b840aa815902a61be406880d313ca04c438b871f0e4212ac256872f0e3a1c8c2e38be50ad629e41ab83ff204a174204dc1510d6a18bc124815502b2054c04d80ed0df21e4415181ad04f91e461e481590c5e054c0aa80ed0df2034401d80370f22) (q (ReplayFast.packedGroup 6 0x1ea2057c0a9015e0132081c06105f20bfc04180b304420bc413a807107ba02a40ad815f17122ed45b38ac1015a084c30d40e584ca03861fb821312a9037e0098ba481a7004c5e040d1801e2a4a066c00f01510326054800f1495031e035819f090d031601c8026815f003c547813500262e32056c26304ca2cc2055c1a50311009e004802681532bdc05482ff05f2087a04dc50502ba13fc0af809b01bd02a6282815d09fe057c56d80af0152294406280ad0a0a057427f8ab50816085c14980aa815303141a8816102ba02a40358ab5033e404c56d40c5815a0c4c57140af81be100c059800b0a8d02b6571815d02be0f9c1fb83b6815705840ae815f0e4e1c1c05c86ee815314140ae84ff02be037c006809b880602cc2a3402782c205741ba802700c502460d2811e811f05840ae805d00d5022e17c82f108f600a2044c21f0a8d020e27b82d881030ddc0df88e680bb14ac18182f9036e05840ae805d033e0c0c17c81b7000200d4040816102be28fc01540819512003c56d407d82c2057402ec00900c5013627b84ff0906013202cca99001e2ba2029c50909fe0bea027c16102be00b2026c07105f20bc413a402780ba0d44013402984e601c2013c16102be0c1a012c45107c1008e0b881ef02e5007e13482651ca9007622384a70611006e00d8e950bca3e4200dc01b1f3e11a474b401b88ca118c74f401780360134012802300360134124815902aa0b9417384e7004e0b2c11a8575002e009400e800701921c1c00f810b02de02cc047886102961c14194870909921c2c1e6831d177d007e02682cb004a00740b585f8803b006c02682cb004a01b401384eb05ce0b6c26e815502b20224045807d0dfa05bc382886102961c2401484d50e061c3c18b853906fe070c3328694802f002c00e801f002e046437d87030e1a144c38085a08047008c04d404d804a006c124802702aa05640a986f90d1e2bd401180a5015202ac02782c9010e01fc3f38007142e08d40aa81530fae01342b187ee809b15d40aa815309ce0b9c1728511009a05ec35686530ab61af429985a10fea16243f8404f82a60554013801b02b2034c37c404d8d0a13ac27380610665009600d802709d60b9c0aa815902a600940be86f915ea008c0fe87d70fde144402686510d5a1572026c2e705ca05ea012c025129a006c013815502b2054c37c8af500461f5c02685130fe21164460404d82aa009c0a9801b02b21be40118af5009a05540a987d709d6139c17382e502f61954344831b06610136012801b0492009c27584e705ce0b940aa815102b2054c0298023015e05f457a87d70fd6016422684cb061205ec32a868906620c541ce842d08de0d945bc40258036009c0aa815902a6013c029817d004a2bd4192804d02aa054c013817d06321f9a02cc5130fe2162c45c40538df22594384404f881a0ca400d802702aa054c0be8af50fce0c5c026ca97001e2b9a00dc02702ae05540a9873b0596051c0aa8157004e056436e81530e76020c3a0801b009a1cfc0c28745059602a40a8804f04fa0a6c16281830296089426a85c2809f05540ab802702b21b740a9873b01061d0400d804d0e7e06143a2818305ea3fa2026c15502ae056401386dd014a006c0c1804d05ea0242026c15502ae009c0a9873b0596056436e80a902a209f414b82a5029605540ab81530e76056436e80850e96020c3a084c909aa172c3ab86810aa214e4600402782ae0134165808100a6013c002800300be052c430814709de13542698131025a0a8c14c82a7016603342e38059004e1dec3b987790eee1df41e685b517e10166015816b0129009e00d8081009a0b2c0a584ef0262134c430832900be135414c82a70b8e0bdc279814700a6055c041816f0aa2009c2b18059030a1e343c187870f1e1e2c18b85b317a101662e381570f021ebc3d587b30f621ed429b85af1801013e040804d059605440278245053e09f402c80a9029a13bc098405980b2014c026829f02ae056400d81830e5a0b2c0a8824504fa031c0fa80ac80b30a7c1229032809f014c02684e305ce0b94170815702b201640628299054e034402786e70dc61ba437086f702c6017c0bc86f10c9e16cc425404f81a2013c04d804c81a3013c062829900b2014c026801b02ae05640b580ad00fa0064003404f818a0a9c14c82f700b2014c040804d0596006c0ab8159009e05ac05680e50161013e02680530102138c17382e505c2055c0ac805f01a21b9c37186e90de21b8437b81630b66013a062c05301020312068c1fd01620f0c29740c783de00aa062c12b001619da056c6e50dc60614374405982a2006c0c1804d05960204151805901230bf40db4059854609f40bf805880a701341658091028e052c277863d00a602240034053809a0b2c040814b09de04c415382a305ee134c26a84f3028e02b404a803d00a614bc2a88562815b0b2c01181470137020c0b74081809a020404882cb1f7e051a048c2cb018a074c278814a8103002402682cb01020294015814b09a605ac7e0408182fa013202cc1ed02dd013e0bc8a390ba501360ac8153009e013404880590102026c05287130546049a04dc04d00b21d54040c00b031d0166048804f0036060c0ab815902a61b7c3ad805901520202048c04d009e055c0ac8153033e024414f809b0dbe) (ReplayFast.packedGroup 6 0xae411c80ef02c6079c11741638afa058a0e3c0eb01de053444141ad84fe00cc16081ad038e0a2414088ea838f06b4471828312b906b6148828d050e236a0d5c1ab11f20a244c241ab85220a3446f4181943623dc4be8a1d0f8e24bc50c829102ae08ec15e81dd096616bc0c0419d8c1623e43e4893304760af40ee867881cb0c5c1d5837c817f26144b5887512c2261c24b84c1075e061205dc3e7033a005c07280bf017605ec3ce40e587ce06740d580e5097206a47f086d5127e06b41d7880d017a1d220e0c60b035240242598988836f02a43078214835b1d1c054880a82f71e5c3ca817b0f4503964098833108e1d34072882c835720e43ab882f102e214c072c30b01c906661d78198835312e40c2419d833a06a42498495106d06a60ce8831093627ea0cec491092e1264420419b8f820ebc3dd419986160d6a0c8c5890a8605ca0c7cd15001e384a0c2c60b201102a621f80a88303182c7f9417f892210ec350868d0c11031e108856e818b031c0628f3e82fb36a46d583ed1b4505ee30584b9075e40220bccd8d1b8608446d44163857217ca0b0c4630b75046e1d786a6804b233c7f2811b004a23020afc03d00b905760098adc819b0e4c066415b801e387a0acc0130b49055667d800f1bf1054e0078d1e82a314047fa414b83da24740db4147800604f6213802c82770a040ff82430cde09aa047c157011d020e14a8082826b0f8c1f0846f083e0112099c377164104c601f805c825f3ba41088f9a81bb418c06e402d805a0f92095c47b07c504a60fd82470065049e2fa854a823b3f841c681c282170bac17b81da820f13141d0409b9872026c622410387160d241b183610a3a0ca4192836b08920112073c4bd07561a9a031c009006a141c151806281cb085405e84930ad6212436340a9847602a2070c5bb031a17840dc855081bf36bc6d98d671b4a015c6bd40d384c6099475a40d18026381a066c3850089032657c8edd1dfe0fdc6c640c784be3c6c1f88d94818b164478f40b19afe083c74040ad9b7e083c7b340a9817a26ba051c09b18e6098c622409b84d2099461d408f887219f2045c17f030200ca044cea504ca39ea013c3bb078a2aba00ec027003901ce01380728107009c083407d804e028a038c027067101ae013838680cf009c127405d804e0e6a02cc027056d014e01383a2809f009c50f404d804e089a010c0270041011e0138476808b009c1844033804e09f2016c0270652131456f83e10a460dea014c0b10d7e0c12013c0290656013c014832b015205840af8033001605d4007802d004e04d45408a890a822a3a013c083168e00b40138367008a05d454f404594c6011483a8b6c808b05840ad813b00b100b627f8509004e0db40b0800902be00b41958029805210f40134029804e011452e80cd152600d4026802900120dd2022c4ff0a12009c021804d06d900a6029805c804f009c054816102ba057c0668a93027a0174035802914ba039c0228067008e012c371406782c205740af80450e7e012436e4029804e05840ae806b00ce2972013c0a9001e00a40548027150a04d458940278112009c01480a900e200f4045807d154101c60548027005223340388aa1026a034a038c0290152015c03880a900ae023c2098b8c811f00a44dc834c8113009c01480a9019e04f423d80cd15422a1403ec057151d00a6054816102ba00a403e8a5500d6031402e407d805201f41ab8b1680fb02a403e813d00ba0114073806780ce031a022c15d02be01143a4407d815200a4056404582c2057c3ba80450dd5019e0b0815b02ba019c3f280450e39019e0b0815b02ba012c02486f88053019c09e802902c2057402e806b0152057c5b88a69169a069406380e7011100a60b08067027a056c17c82f100fa024c1b7834308b600a203ec00100ce04f40b0815f005600b40ba832b060600040b0815d00ba01ac17f82f905e215b452b8a730856059c52682090135019e054800f02c2057c54e8067000200b4195807d0ada292a03ec037011d019e054800f00fa292c54482f9155a019c540800b01c6026a044c0890dc5031e0b0815b02ba21743ec80470e2502260ae815f0e7e011c3ba4083802602a2026c0a901a202a409a80de804f0134054816102b6009c007813b1525009e02680a902c2056c013800f02762a3a038c135151d009e17882f904ee013427b84ff00e2120c041803f027a009c0644083815205840ad8083001e04ec556408381520bc417c827709ee13fc038848301060224062c13d015b003c54240898152003c04480ad016602be01f901a815b05840ad813b1501022628282ff02ba0be427f80b7022a084c1fb822108162042026c50505fe057417c84ff06060bc413a80af01120884205804d018a02b45c28b05157a2dfc13380c6815b05740af80ad01c22c9c568811510421d1405e880881c302b407280e1156d03960ae810b15aa031e08a83f7104103160ae8bb516ce2c445608213015a0454404404d815e05840ae804d14ba2d9c0638b10809b013428284ff0112102c17c82ff044202bc17882750206031401e802701ca29ca081c16102ba2adc5268ad5157601ac0cf811e818b013406280c881cb29ec0728a5a8113040c0444119834a121a044c2ff05f2002c044410b815201c422d815f023e043c08880e70096))) (q (ReplayFast.packedGroup 6 0x2cc030818583d6064c78d418181663a2a0bfc06119d20184692817b89c205420b5c0b302d30c340a2415180c205442a28d0c82bb09e47a8415180c239d403080fd1e921dc47a5815d01fa01840a8415d80c207ac7838ec90cce05740dc81690156318a0b4c06101fa3d2476480a5026e0dbc03080fd1e921dc47a58f51042e05a410e833e82bb01840ae8c6302c7016c0528a5e82bb05bc0ba806103d63c1c83a8ec882af029409b4151947a3d22029c0530a0d05160308d6500c205446ca81eb028905460308151032635e20a8c0611b4505160078ca08277003c6914137800a0ca41208048824b11bc02240a38b322c644ec409b8146026c62b826718c1048e60881a519dd04762d9826d0ba503a615f80e88237128424e40fb82ba2daa07cc1f302dd03be002807081d70ef42a840e989820512073ce4b1d5a3e2c02b8fb481cb015c6b540bf82fa0fc41fb8f4c817b02a47ae81e91d9502ee2ec85c481730ab409d40a98152083c1088db6815304946c440a18b8219ea017c3bf005d024e26682c2811f131423983810089021611982310065017e01e805880b700d4052861480970184003404981260c8404a40178a36094c0fd85630a3e169c0c8801702d6276a00bc05f04a6169c02d80490972182c0c885750cae115422c8451089610cc278853103f605cc0d682330066147400b80850926023c05080a9057a0acc4688903120a24041d7817f0532012c3fe40a98926005c25c8fe1030a1b4c36a87a7117e24fc2e985af0b6202a44a8896f05320b1405d887101d603e2054c3af129e237414c880b0176012c09b40a18efe0af40bd408f8926182c0db82150d821b2c7f886a71fc20af43c183af0f09021625c860b010a1e2448d8907124208ec24b83af09da023c0d4863f0f4e0afc15989af0ba6219448780b90b5e0b1414c883e810b182c15e8fe10db21b6c05081dd11a60474036814d010a08ec05f40858f7e02143db40a191de23b4042c4970235017e32b844b08aa0c9c12985a700b6012425c81910aea1164228843309e214c40fd80850aa205cc0d682330a3a005c072806d0152017c47c80a1126502a6471890b01430af40ee811c80bf14c432b843308a2116422a82530b4e15d402d804909e202140b9851d002e028405e805f0151039621980a1097213c40a8814d0676039c0728fe1057e0af443440e7930a0674075889e81cb1b5449f86d30d1602a44b3897109220662050c7c90f821e3c0cd8491057a06a2042c4b90a6224640b581d703b2021415c816301de1b543d0866b046e08bc07a814d0ed902164d687a5129626a44d081c7047602f418b80fb08361a6c31a405f84a607ec2d385750a62012402d84b90c6a3fc47f082ab00660acc15e82d50c6e22fc46b89150532201428e84950246012c492404984a6169c02d81910cae115422c8451086601243ea89f5133228b40ab80bd0a3a280c1d7830b015218dc31d893f0d2e40bc197849107f6104c2078ae50d3d012612985a700b6064432b845908a201243e587a3092615ac10a86c70d0a1a6412985a70322195c22c84550f7a11443e584330a3a1f0c185832f07f2104c71240498c1a094c2d3805b0322195c22a8451086607ec02481ab11f627a44c3808502e624d40ee851d13fa08cc24b83af0066028425784bb1446017c45040a18476055c276867f0c7e0abc4d789cd01720a6442140858cae1154228819113d215d421984f109f214c448c8a07010a288c05084970a3a27f2050c3ab062e12dc0ab860d011e19ec3d386930d36174c07284190b5a0cec1e5847c810b0eac18b84b702ae1834246808f0cf61e9c349869b0ba6039423184188093055c30682530b4e06442ba865708aa10cc27884f90a62124c0db88e512d20a44024891912f612dc18b83ab011e19ec3d386930d36174c07284190b5a0cec1e583cd08fa2642024c2530b4e06440fd81b711ca0a4432b845512d213c429881750aa224340ee81730a3a25cc11983af0066039c43e814d0142021416b82af0e52257c02482990d52205a073c30b01d6059c6f240a1829a01b404281c30e52198c31880a080b7064432b845908a2112c02d81d31439016e2ba865708aa1164228844b086613c429880e700b6286c4c680e905720af40e040e991fa14c40748181114903a611d8289017a055c30584c11fc21b5436d893f11a603ec0ee80e9038324dc0b589b08303182c0c08321126d060611d88fd0512055c0ed405b8a62195c219844b08a2116422a80e702ae182c2f0857503ca016c0dc81c1035623dc4be818103ba08ec33a8ff11fc217b426085b1113a0b144e441c18cae112c22881e502ae15d42198531092606dc470829103c6136c26081c110ee079c2e986cf0bd9079e2d882c512ad078e32b84550896258c0ab860b0aea10cc2989009075e14744b6405b82ae182c298805b092606dc4b18909123225dc25e83ab2011016e0ab860b0a6206ac47b897d13ce24bc11d8919140a12f41d58fe3030a1b6c24b849b11a627e441e81e30e6a016c0ec81fc83cb0ae415e81e5036e26ac0b5892e83cb25240b5890881cf182c3e3879d0f721f3c10a84930d821b2c7f881e505b60af4073878b12321f120f2c5751fc217b426084b30b621d943e682c50f59076e0ee82e920aa02a20e9ca33131e06dc3e840ef8afa) (q (ReplayFast.packedGroup 6 0x22b202ac1d100a901f60f5814500fa086c0ed80510313004411e407d828a00b429184230436023441481b1173a271c06c807d03e614bc2eb811b0a4901260248e5701ab3a3c2708e74817305140168dcf081a041473a40498092066c05c84e1046102e61248e9a809308640a2802d081a035413f8049072e01540dc81450b5a086c0c6808d031201440d081ff045202e424541ff801e09ea02ac145005a108c29181730ab2135c1098047046a175c1284049828a00b4211840d00aa06e40f98049014f3a9c6ec8e7f020a3ab2024c1450a46086c0c6829d011a09640c48351033e14bc2eb80450092116c25a4049868626ec1b78051006a029c02440b983fe2c3458480b880ab0514016840d02e6135c1148a67046a09f402a85cb0436116c04689bb05033efc028427f9cde39c46e581051cd109f675389d91d5909ee6eb89d91bb5035672f8e631b92166406a8e5484eb3a1c139c0131b9d09b61328345091509ae0c682651d662c3c6ef421f84e609b410f826b161e0a3c5b7426b84e60a741aa8e851d0209ac10b840d02ea00b421586ae84e709b446a822902e205cc0ba81b902ce063404d81ff1d0a094c0e58035203909b67398e711cd2085c108861c84d72dd42c18eb3165e2ccc739859b0b0a0a742f585e906a61a9c33d86710d3a11ac1a18539031a06240d1826a84bf37641428e7e8103377c0408cb284a73a140408cd083e3372c0f8822d1cd1094602a85c8849f0ddc473813303722e7461b419b83363962122c24519c5092e0098e868493004c6ed42459f7e3112060ce9b19aa0fb428a831306560d441ab8c3f018203da033c4211f7a2b7c19480670b2e17dc1d0424387da398a120c51b077a011c2e1423d801e374211dc371112908e62cf8e6c846f086c7df8c428467004c34842319cee08be0098dcc844f32cc7df8c1c84430d5c825421f9bbe41b46e641f19cd207c4101421b86ae15941a041978a52065a035c06b064d086673c8e5b09c23a82084c085006604240b9421782de05c40dc822911ce28d45ba421582ea05bc0b881b9045214ea035c06b0649084e02280cd090907f6666800f1b9107e62fa88cf08a2165a00bc3bd002d07de0098db083eb0dc4590406b883a01aa0f8c2111ce107be1338cce839709a413d82171d0101ce1f1807307c906a615385ce82cb24642974135826a11d41f14125870606a2067c0cf1e121b0c73640cf824a033c1348f60824b39dc1328e9e819f099c1318f2e8127172404985c2811f277404780ce80bf27740678381024901661338da0804f059402c802700be110420681cb03cb373c0078cd2839740f4694800f1c4d059602c8441081a05941ea41c38516376a0b2c38b08b60d241a8838b125104ee0078dea80b30e2c02c832506920cac1a8830f0275052e6898089801e384202cc1cb00b200e401384410986120425084a307160d1c01f805f02ca0aa40348225011a02240a581c2811314bc0fe808882cb009c02c81cb0882130c240838b064a00e42518347007e017c17b862302ca023411282a900d202260f281a50e4a09a404441658396009c220838b00be067c28f854910a205c40ba8165055104ee0e5813a83db108c20e81e8824b11d4092413b9c42017c09d81cb804e0e2c19284410892109c21181e9069211bc0e5804483d30d8c1b0804483970f140e5410389b2040c13482651ce9040e7f68e6a804f0e2c19284410892040c23d847908e60114013842e83cf0cd402241e5808623546474063814a018a073c0e71eed06b67668e5b1de6015c6f4408d835a0234624407f811a01fa0eecc53011b06b4637808d03b606b40188c690bf6318a046c1ad18e2077463781db03ca31a40a2802d081a318c507808d0f32306a046c1ad03b607746378c7103ca31a46118145005a103480d832b064a003c606808d02e608a44ec41e598c617ec63740a38452028a0f1c145005907760d68c6a83b706b463281d78026308a0d6c1ad1862003c60981eb18ba064c62041ad835a27b40d6821103a708a424541ad8c8a312c6298145189a06b401685fb189d01fe0f5807e835b10340d681d3189501fe03f8c0a83a7313462985fb183e313c018810518a901fe0078c1e8063051409e402b82ea05bc0008031005601fc0f88622838f214426883288387147c2a641c187da18920d6c1ab09c231420d5c1ad0356352a0d6c1ad1f5a3e240a28fbf19220d5c2678fa1061e0c6419f41b7801226d20d6c1ab1a961aac7d080131c8906ae0078e4483530e3c022419b8026372207fc0ff033309445154191801e383a0c0ce3f001e351a0bfccfd02f7003c6fd416b801e388a0a2c16b028a05fc030800f1c4905ae0bd814502fe01840078de482a311944dd414583d605140308eb91cae064c0a8414582a2018407e816b033205ac0a2819b00c207ac51e8e6a82d70c340c8806102d60844747416b80c2373c0cd814501fa3a1c19d83cb0c2e19b422d8b350406081461e8229045a096405281711d22172409b8a5f011610842ed806a828b01840a28169830205a20a2c16b085205120b5c06102d607ac78d419b82a2066c3b8806103523a220cdc06101fa3a1c0cd8150832301840c8819b0ee206a60f5819d83263c620cdc06101fa064c0ccc1eb1e2d064603080fd032207ac78b82e31ef9064651e8145828a) (ReplayFast.packedGroup 6 0x26d404980db182a3424071c1a50e710376114906c81b708b428681ef040d024e6ad8d0b16ca338a017c09300a200ba049c0510126140c05980510796036c186867281b7003c1868ca48127014400385030012024c02880c789c238e2049c13d00a2003c6a08d3f0103099c5b7402f8da237a2015cc6711aa3c2a00ec50d19fd001e0a2800708f604ac4df8b7b0846024c00e808107020d22003c145018e0144016800701b63444676802f01fe3294015854081b701440638009001e30a47078e1f1bd200bc6b48041841e3f3c1fb8e38805f00b4211841d027a01f4022802f01ba04fc04981a90bb2038c06d402f83320cd41928041005d041620584a70125031e0a28007006e09740048051018e003c0c38d10818f383c0c98dfc817700dc0244041a036010406381cd032a275c05d808a818f05cc11a8a6704e2065c2e240b99e3a3c7c0828f2080f3051405c405584222bc2028c03100f2031c02a81071a1a34646738799193e02cc028821b1819041e02a833b0272041c206800f1c2e38647058e150b3226ec14e845b141e0c2c5c78092827301540f185790846003c70b8de31c161e64109807d1ac5015602a81f103c6103409c81051a4e01442678c1482730514692821b05bd015602a833b001e01fc00440ab837e02aa03fc68709c2165202ac055001e07e40a281ed09c237bc099807e818f063c0638cf109c2352a083c32915be00b41d08107016610c41ef40c78356003c2708dec80f300c403c409d801e386a03cc079038607cc68d8d1d1a32027468b813919f20cec0048469133e09a4063409d8b32178c04e8215081a413c81b41f383e633dc2708d5883e71b5c19d81f116de099c00441f1996a1384663407983e2003c70d8e0b001e0cec14e835718460024234899f03e601e441488c31bed07c60f8800f03f338942708de483e3003c0fc81f10a1a38142708de083e307c40fcce5109c237d20f8c13903da13846f78377133e37220f6cdf11c960c340998d6d06b230c209cc33b02720dbc0ff41cb83f205141f041778ba605dc82340b980fa02e480d41c786de267a05cc0050171070e0e1818f0432109c0e5840d038e330c7218e4703da0ddc82d88e6838f003c6a686b71a91070e0e18219084e07c409c836f0412072a09cc917038e04e210cc1cb06520dbc104c33b03ff267c00441f3937638520f8cd03001e38020f6ce4316ea391a0f2c4690809072e724800f1a9d070e0c781e50386003c0e541e599e2003c6f641dd84ca0ff20e5c50d1a9d070e724826d042239120e0cce7001e378a0cdc263001101d605283d905da0bd430a851700e905f67df8c6482d341d4632415987a61194004411d82fa02fc1f78f7082173efc63441099f7e315a076cfbf18b503ae7df8c7a81c33efc61040d58bea03ac09340b98a4600b4211821281633aec0138ec0811f07a404740a78e620d9c48e89c7173a06c42df8164814700344da4083871211e449c408183da26fa033caef13de00ec12380ed046901260a2902c80470c346ba401789c202c424740098012005c0f581e4802f002413a80a3001239d472b81450102108474782111cd62cd41018c3d04523efc0b881730046045c0858657021100260418219002e0124004815900ce277c114822f00260b1a041c0a3001203cc0ac40178012028c0248159062a0f2c0ea80a70bea277c0ec8a170aa2152c1cc8561025217642e2857b010611fc00b80cb119d029e10c8067818207047564035806a26da004c00900ce07ac05384e10385019e02480090336018408e806709c2376c14588d51f7e0772033c5fb1d01002602482191cb2002473385931cc5002605180490486018410c857306ae30dc00483d107a6103422d806681470124051827301723aa42de8eb081830dc418f8625079a0d0a05cc411134e0922051c0490172028c0608e86818f0dbc07040c18432374400780c08147035402480c70145047673484e11ce1031e10c85fb053a0d5c0308e811882123c058800d1f7a031c6ed40b98092395c72c82430761012605c8049023a373c73a81cb02d2395a0e5c13d0495047610c811d0396051410d808d00220a020e5c031033739dc2708e9a823b00c40cd4049809202e672e8ea309c239ea024c0491cca028e741848f04223ac2040c39703c9012602482190146020473a8e8f161e373a040c2190092028c04080b9043204740e584e103d62bea0e5ce77209600441ab8cd107e630ea08ec1eb15d502e605c8231091e047410782328173086405c8231023a412c009801106ae089a08ecdd1019e2dba05cce7d1d5639bc1328b6f1bad0206040814501720862063cb0f051502e610d807f8aee01fa040c1450101029e39b8dcc8103086402480a3017200b410d840d08461074053808104fe023402881ff045205c40b981750372059c135818d0412072c2008212810307c412f82530d6e0202053c02d081a08641cb821f014d02e66ef8e7311aa003c12240a39cae397c733819b0172394c0f58ccd049e398445689171cc605d405140b99caa007c5b78dc8809308640248e91028a02e474e8011046e338205cc1451bba0a741ab800f18863efc670407d88e22d3a024c2190092060c0f5807d1cea395c7468e8f19a6166410880b91f96080c57880c71d0e0ab4249828706e604741a141db8c3a)))) (q (q (ReplayFast.packedGroup 6 0x35a05dc07f1b123bc47748e5900be3b6205cc4510b1d01fe03f81eb00ee018459240a59dba3b9477184251cad01de55980770c51026e20b86b680ef01fc03b8fbf164a004c1b88b21183d01de0f0807f01361864286815f00ed026e5598ff701360304592409b964a06b403f803d2036004c2ab8d5e80ff0044130407d8aaa394a03cc9c7123a0d9c5ce87310362046c0b24077802637d203ac03d024a07a41a5406f89c2351a035c1930011019646a8c6680b328444f6400589c23492001c009000601647a580050bf63d9a02fc3ef14dd016602c8003000e06b476d4059800a000c02f800300b2067202fc057018d01660f5815b1a41001600180071ec6064c79881eb000900c62708fa8800b34dc0078e34800728f4003805f00063c340f580588007017c0038ecf0062017c02c800713d6067c0d2810b18d2001400180a50a4e0192018c05f000e00c202fca3d00b2017c0f580610326001c26780ec80bf0164003818480b3001c02c8a3d0295016651e8059000e0aa202cc00709c20602018ca3d1e99001e0188006804302140458170800f001c033802080a3099405d402d8b02159c100402b84360382010c0070d56001c1cb802100563d947a78021000e051410d8fbf18d900ae0038397004200ac70181931bb100ae010802b000e0e5c004826316de3ebc7c68f0302320a74243821d192900ae00383971e86138476040218042001c3558008804300ac010802d0326382c7098e171bc6001c1e588d50f32308c3598fbe805b00ac010807f1bed00ae355800680430084003802d0166014401581931ed23d4c7bd8469202a31c405281c7026d00ae0038021005a02cc0288b6500ee0084003802d016601445b2805904d207940c6802b0372058a02ccf6b00de02cc0018005000e029409b8a5f06de0cfc1a8807500c6022a028c0511d8a3c4c1868d9e80a3014402c8f0b1e2a11a41a0834306ae0dbc0ab8c5680b301640618b6e80b32dbc1868058805b0084003802d00be064c7b48f531ef611a480a8fbf18e1017e0168021000e017c03540779dae0794766406b9f7e01ac0f2806f80ee3b5a035c02b1d99017e5b2802d8042001c0168f471e423ce423490151f7e317a016c02100a2001c0168f0b02123c5402ec3570fa500b601080071f7e08b4028802d081a2dbc5ba809b04363cea028c10316de3c1a010c14500ba001c016840d1f7e01442988007005a107402f806b09f611c4082802080bf0cac19a831107ce0082028c05100be3b8c7a9811918ed017e0468b651d923d4413c8da280bb001c059807d005a01ac20e842303cd014605c8f0680830c346b4401d8b9a123a003c051000e009c00e8d11004e064200ec007004e00240288007004e0104676805d1a82099c2d4801c80bb009c0288cbf0af200c402e891703a222b426b8175046a15042638ca500fa033202ec051004e00c469f8b6519fd0106003802700a2003c6f48007004e00240208267001e16a4286802700a237f2020c00f000e014402e8041004e0024131805100be009c5458d6880bf009c02880791c7501764568175004e150402e80791ad101760138e3a8083009c6fe4007800e000400181470082017c6738d1700a2344402e8d1d1a36085c0c3817519f241d40db8c0c80bf01040078e1500be003c020800700de051c70c8dcd030e027c6fb406f8006000402e8e1a80bf003c02080511c1d0106020806f198a001c0a3804100de000c00080511a7601746a9822d1aaa017c8368d0480bf014402f8d3a80df01041ca80070082003c06d80ff000600046ec8267001606dc6b58c2f041e04540718e03009a013c04b8633021a021c03786fe81ff000c000805d1c99036e0288e368083001c02080db196a051c67a800300020144676805d19ee2dbc1338ccc81b7010400380db01fe04ac0a38cc8825704ac10b817502ce0844663412b8006000402e8cca81ff014465f40db8256010400380db028e1b1206dc22d027e000c000805d00be036c00680fe825701040038051028e34fc5878d3c8083001c020800f025605cc0a38df282e705cc0ee81871bc105ce001800100ba37d2095c00f00a237a2020c00700060004020805d001e051c0b9812b00be0774703412b8256061e02683ad009d04ae112812a82e7001c02080030002017400781730006017e02783810712017a0b9ce09037e063405dc2631bbd0106007800700a205cc00180011c3e002480d80bb1ad20104614417380a237f418688d51ad20034614405f805a107402f849f008904fe0018b75081a00b2017c20f0575001e01780070382051432089b5027a303446a8cf8827b003c09ccdf701272354611407791aa31ca003c09300ee32d403b8093005e001c09c830d080d04e632089b501b6143465b40db9a16235460b40778126036c6f7814501b6024c0178007027a190411281391b92099c1fe80771d8904e67338ec701860ff206dc093005e001c06d81450c8239342868e0281b7024c0178007028a04f432089b5044a036c0958ddd04ce381c103822914160694619412b80ee07746e540778bc6099c103822902e606e482e88e7059e0b4403b889281b7036c739810791aa311206dce0904c60ff2049c02f000e003c0498cf7028a04f432080db19e9024e007802f000e051404940ff861a32c2049c13d0c82) (q (ReplayFast.packedGroup 6 0x216200dc01f0036008c061800900b6053c06c89ef0452024402e90451eb10176822805c81233e7c7db8fab191e07d47c3405b8036030c004805b0046024401a8a1702ea277c11480a5014e411478640a7845209a483a820718d102967a09075191d024601a813701223c9c79e85711e6102460488f59023231ea048c091190615c4646405d9ede15c47b1405b9ff2006e00d801f8186000a00dc0c3003e008c02e814f13be002411480a500b6006c067803501ea029c1038f08814f04940a38c6480b70294061805d0012285c0ba89df0452053c0ec8023014e02fc0ea805b0026411409c40bf806a04ac05f85551e7102fe2aa90751911029e00f80c300120ac47b580571c75029602e89df0452053c0528ef1027e3aea052c0c300ba277c1148009029e045c053811a80bb008c05280c3003e008c05f80c10036002407a803502863c9402e8c58828704940c98c64824b038c80a8f5681eb3d8402b8e32818302fc06180230182002407a812502563cd2092c013047637f207ac03501ea02441588c8481eb08ec28680648183007c0618009024a03d406081931ed503d61588fb08187414c0058022817f01fc7658e590133064c75d407d817e3dfa00fc0d7004601f404c801f029e00240618f4f1e9608ec7a4401f8132008c00f807d006a03d44ef80090452050c82281518a5a3c220a1c07d0012285c0ba89df0452051c0a18168828f09a410340f58046007c03e8035013203d400481471e1e3c2411d8f0a828f099c233814702560fd46fd414789123c9207ac00904d203d40a1894518c9050e04881d681eb40f407a82b1023231d207ac46704d2044407a8945185102660118099014b00ec80d40998132146479740998046007c03e80350132277c00482291fa6028204cc0090142098c3c98c971916179c640407d8016414a00fc01f00060f3c2068e57207a3b9200fc0a51dca007c0ea807d13be02641148009014e046c75d40a7801204fc81e84130a1a378a052c14f00fb01fc76c401f9dca007c762807d1d75007e772801f014a029c4ef8009045204fc2aa906d1da904fe8368eca814f01fc76580a71dd502968298019014a3b7a09bc3d71f3d043603f8ee882173c2476588d518c904160098138814f14c403f80a681ff3cac46a8c7c81e716347ac4067821a36e2011c02301e6019a074cf5f00263862033c067004502860748f6080c7187c7ab40238046000c355802381fe04dc07f802300c60284797810b1b2d028601180ff020a018c2ba80090036033c0a1813f1b7636945628ac30d76043c088899f0fa627cc24c84bf075210d405080f581ea41b209fc147005e04fa0a3c4291ec1050e7cc8db1005e3d5a09fc6071e91018e7788ebb00c63b2c06ec0dd13bd041607f8105026f3ba47cf8f271b6617bc7ac410581fe041479780231b2e3aec085cf09005e0022082c0ff0046002408589df045204147e98da48217008c07f810b020a36d46dc8da51b62178c1328160820b042c01180ff020a17bc7ab8f5f08c613d4706410b804603fc0828dbb061a3d82082ceef1de23b9c551903e81ff03fc1ed802301fe00247fb810513be08a41eb82690216081c6d44105820a042c6de85711b81042e048802f021504166e2830d1ee903fe011800901fe046c0928105025717f44cf412585623cea08dcec705ba378207fc0230012046c15880fe8237002403f89df0452045c009906d1bc5045e77d85ff1be904360098d6e82130ac400441059b320c3478540ff8c3e004c02040f9802638ea074c0131c3502fe0098e26815313847cd40238046033c829801900c602a46cb8a8b1e1102a601190530032018c0548f611cee02440be40a98046033c0a440238046414c00c807f017602a2011d053003201fc05f80f90046031453740bfa0a6006403f806d01fe1434082846704d229bc08f85bb021e04442dc8013017e068c07484950ba9041673e8d77074e39d207fc0ff1b5a155c7aa40ff861a064c6c04023804639a207ccda1061a3c5207bc64b1349018e0318eea803300f41c881d90031032663488d51e1902ee1868179091d02a67b68f4d023a275204acdf91c4e41b47054019812a00640b7408b8a62018e031800700fe193403f8063000e3b2c05d80a90286073c12c826f04e2022c493816c8153018c003807f1b123b2c1b48eba814f3bbc5b78de6812f05140af40638176018c05480030d560aa400180970d56070435580a7019235cc02b8d5e819301340e281cd007e26cc01981170392291a053c03f1b0e029c0648c4b0c660d7477086431cad02a603180030d560aa40548ec901db17ec76940a9815203241d840a99d72064c72b406380fe02a46c48ee91db201fc07683ef00fe2d245a2806d06220f4c1e8832b086e11741898a7106a20d5c3138c4d088a03dc03181d5011502a66c48ee91db20fbc0308ecb1dce06dc6268e5901523f3a076cceb02a2396206dcce90bf633ca066c0f903f628ea05dc0bb019a01fc003864c819b01fc05d80071d9639640c98ebb00fe001c76580c31de102ee06680bb0006036c39581c081b7033476b8e551d9e02ec75b80db013e339a06dc4530005033606d80ff01da0aa4066800f1bca017c6af40ff81b63c0477280571be903b606b80ba81b702ec0fe80d78d56000a066cce9018f015c65a40c384ce) (ReplayFast.packedGroup 6 0x4c402184e1017a088c6db8f7d1f2a34c47e7811506ae0f9c1f18471025a2034324880f03b60ddc7d2400b8016055400f800b00d2138470280571ce1002e015800b005f02bc001400b805e002c32086cc805f002c3208e2880570cec001801f0056054c19d800900ae0402015ce1d0676002471584651fae38c2012c1310011007e00f800702fe001c0988d2b001e38a200fc01f000e00bc012802b000e076c1088e30805f33f4003817a8057001c0128cbd1c5e04cc70e4025800e086c0a9401f803e001c6fd800701b2309a00fc007003e003c607401f81b2001c126401981fa007c00c801303d637da00fc01f00323efc0098092803f186400cc145002e005400c8025002607ac00f80971bfa3efc02040258032005c04b806a803f076409385f501fa1544012841f048100660a2802f0032007c0a7801701ba1224009802b1bf100be00c8fbf13be08a400f814f002638ec61a8e490442025200cc01300623efc00c802f0a1a00ec0f580419bf2380c0fa8c20807737f401d901b008100c67df802f01f2004c61a8e4d03ea389a017c015002e075401e807308de11d403a86050a02107c05c8134803301fc0a789df0452004c6f0906d1be900560a281eb0032005c0038015005e05f410d8f48805f00647df802f002b00c400c833b002e001c00a89df142e08a40ba80090132059c1088fd31e550056018801700320cec003806d1f7e0024028801518b2086c78b40159f7e001c0368263031a081c15a82050316251410681a114ca298463f822d0456005433a4051800e3aec7778b49168a3bac626826316ca06341038487002a06f40dd822b034e19d2018c017003200c44ef82291f7e014419d80091fa6080c1088f1f04363172028c33b0012064c314403180323efc018833b001201dc02d82e304c62514649403186760024009819301c207d46fc402f8026382c7098221184500b610882bb0011006600b8007005a018c0f58031002e00b400c8009016600bc79c8f371b32113c6fe402f84c602cc7e580ad0409006600b802d005e00c400480070b5a006479c8b7301f63ccc79b821113da01547e59029055a08ac249825b02ed00661318fcb040a083c00c80351b7d00be0168017000e018c0168017005e002401881eb0166001c1e5805104c6081410781f70ce5014679d8f39010237f2018c017005a001c0298a1702ea0142017c02d005e3b3401881eb1e1500c67df8064805f00b400b8031029e277c50b822902ea01442a0820304223cdc6df8035005d01460038ef71dce3be477a9037065a3b6a018c1eb005a005c00380311e4a3cec79c80851e6900c67df802d002e001c029803101c630a46428c7901363222018c0f91f3100be7d980e3190d00b600b8097005a00f400b8031005e1384016402f805a00f400b802f006300c40e781410cbe26f40cf8277147e08fa018c007003e03a40038151000e02840188f5b019e26944a2845b0e623192018c007046209a408f8945033e004c61183670a0d00be00b802f005a007c0f580b3000e00c402e80d3040a083c0334031806202cc00383cb00a209944a28b6f040a083c09080f70d0501460288b6f040a083c6b8402f805a07ac0178e811ef23c441348945036e31ba017c1eb005a00f403d8f451ce200bc80d8d9c80f7064c1868d7f11aa00d4620402d803e005c003807f014a3bac777808b0166057c778807b005a07ac75d402d8bc6099417985b7037229140164085813637f203dc07f1dd9014e03f8ee6806302cc00383cb006208e4017826716de1a92018cda117f2382200dc8d518dd005e06b81eb028a01ec018801b1eb2005c50b81751ee63d347b883b51ed9006e03d809100a600c450b8175025e059a00bc031002e029c00d405380f63fe2018c07b002e043405b80311e1a3dbc7ac8f6311aa31a404283710c5a0cfa018c07b021a02a403d810d002e00c479e8f311e3607d41868c5b006a366a018c0b700f6043400b8053006102160cf81b3036a02145054053818202fc80f81d506e20cfc1a880c308be014a061c1b90336063205fc0bf191a2d547da40c19f0a0b8c00440bf83ea18aa018c01700f600c408640b780f603cc03d810d01223e747cd8b0f1c55024603d809107b5029e50b89df03b2075409385f5025215442ec83990b8611fc27c80cb0b2d01ee03d8017014e02dc7ae8f4907da056205bc0170212029e03d801700c5029603f8eca80f7005c00480a708ca029405b807b1e563f5c78b407b88ca098c0878ac712761aec1e98495086a098c08882e3031a2f2c078807a816f119408940a7802e00240ef80a5802e042400b84890123005c03540199f9625146434017a0a60064048810d002e06dc06440178122005c793812f20a600640868b3501d5024604880a5014e3c2446a817c814f414c053800d017a123a053c4e101fd02960db80170122414c00580a5018a189478340a5814a368c0ae8c62814b04743124017802e0244829800b0326007200bc091002e06dc08240178122414c00580168123414c00c807f20a60064775808b016e0de203ec08b1df9008e0458ede8037006c00186ab003707ac00d806100463c5c030855e8047006c03080230a1a01f2028c0cf0026014203ec3b91e9101760688f2c80b7004c70140238036018403e401f83b2277c1c884fd1286))) (q (q (ReplayFast.packedGroup 5 0x99c0078fcb1c610086005800d0042143401440318166406a014c00f1c650086006817b007e2b4c0078e1d00c2406c6b3401f81de1902006c00d0052002c010801f1a3a3444003859d1a25007e0038d130062007c68680a3193e0fbc00383b11a2500c646a8c0c805300c4014800280630034010818302790086010800d19f2000c68680070072344a010c00d0062000c01080070111008601084df0073018401780b50bf636aa010c027019a3c1c7a7804d009e061c0e681c507020e247a98421004201140d781e90bba14ba018c00b013a0036006850d00620034005819319c500c6001800d001600c401c850d000e009c7db8eaf00ae393201cc50d004e3e3a018c1dd006201840db8193020d00c60c1810302910036005800d0062000a019c2111a7900c60038027000a01840188d051a8a0c040178caa8063001401884e11a0d00c6003806f009e0dbc02681b900c200c40178301195229fc01c4031860201840178cb0801b000c00684e1001e3812006c00d006201840178007017500c60038586801b003403c808c801b002c0138031001a0c04030802f01ca35f2018c043009e0e241b7804d039a06e401f803106020184301804b005e00cc0a686330d1e371c01cc48f0762082c10683eb07d214f429f86110aa500ce1808d8100ae35c2018c613001e359400dc145005d0036013816a801700340058ecb1d92001c0768ece8017002c006865c8017003400580070295002e00580270005002e006800b1a3217ec686400b8006002c006803100c206dc2fd801a80633d3c0558c63005300e4024400d801a01ac005400d801a00a4675802b89c234c2014c00d005200ac0308ed880530034323800d001606dc0c9802880570034005818905c618e2014cc3f16aa3a6a006c145000600a4005802b000e33bc6a38031136a00341868ca68063001c677812300b100ae01480db0052002c01589b5001a1394247402b89c2235460940298016000c003802b005204ea015c0290056064c2fd8e568057064c731402980521384013800701cd00a627081bf031a06dc13180ab1881002e0a2800a803f0184686400b8016197400584e90006013c1c0803f036e007a005c1450015007e014802a8017002c00f8ebb00063ae475d80071d7e02c4045901b04aa015c6f0401f8c9a007c0038cef19d2031c666401f800602bc0458027072900760458d8e8017007c005801c804b0c346cb401f803e0094027804d036e021c015c04d038a073401f8083136600cc53a8337011d0096001801f8016138400f857718f9007e00f80250c26037a012c01f09c236dc7be8f951f360d5c1af401f804a) (ReplayFast.packedGroup 4 0x1c78b8011000e004c00c8c5900363c9200cc0170001004e0038011000200f400c80248007004c00780070796000c0008021002e309a010c007002223546fd401f828a00d200ec14502f9006e0a2821a8033051480d4017828a3efa001c00f0005005620f8046802307ac000400f80320002006c0150001002e00b8000800737ac0038de68003002c000826100050016093851b0af50006001800b0b56002c006800100220022000c00d000a002c001800f001200042708d511a7a15c46ac400f9a5200b4692400d8016006c0058005001e00fc018830d193632c427282ba800b007c005800d00120044001800d0016001407e800f0aee002c046821b07490036001800b001e003400d400f8016000c00785aa8003076c1088071006e000400e8c130442352a007c00b0006003c004806f09c20ac469e400f8016006c01f802100160184309901b001e326a010c0030016095a00fc00b0b56000a00ec01f0066076a00dc4e119be004627081931a0d003e64c8ca700ae3282006c0fd0261002e0088003801a1934001800b001a003c76b8ce7004e3b440458ec91caa0184017809f1d6d003e006801d00360e7c1a7800f0326372200ec00d0016000c0458027003a001c03e8f050046017c730400d801a1974006802b001a008400580090052)) (q (ReplayFast.packedGroup 2 0x7640e580d5002a001200cc0130012001c00080970036014a009c009000e004475d850d0012001c778400980262354009802104ca098c00c820f0002007c04b8008803f001c640801f1b7500860a480128033004c0038019034a1294505822913da3a6a00cc0070002006400b8c7c8033074c4f640138022) (ReplayFast.packedGroup 1 0x16003c003800300020014021801c800b004400780070216000e00180050012001c00080171899001600480071db2004c00c8001001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24736 : (runProg 6 (evenMask 217) (s24736,get4 s24736 0) p24736).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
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
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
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
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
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
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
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
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 10] [15] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 60] [15] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [15] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 57] [15] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [63] 0 0 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 57] [63] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 60] [15] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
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
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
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
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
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
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h51 h53 h57 h68 h75 h77 h83 h89 h114 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u4 := (R u68 Z141 68)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u116 := (R u118 (R u114 (R u113 Z2549 113) 114) 118)
  have u122 := (R u118 (R u114 (R u113 Z2553 113) 114) 118)
  have u98 := (R u118 (R u114 (R u113 Z2554 113) 114) 118)
  have u82 := (R u118 (R u114 (R u113 Z2555 113) 114) 118)
  have u54 := (R u118 Z2734 118)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s24736 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z5110,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z1275 u9 9) u17 17) u153 153),Z5815,(R (R (R Z1275 u9 9) u17 17) u153 153),(R (R (R Z1275 u9 9) u17 17) u153 153)⟩,⟨Z2169,Z6697,Z2169,Z2169⟩,⟨Z3259,(R (R Z7337 u75 75) u116 116),Z3259,Z3259⟩⟩,⟨⟨Z330,Z5253,Z330,Z330⟩,⟨(R u32 Z1520 32),Z6102,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2344 u77 77),Z7008,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3620,(R (R (R Z7441 u77 77) u89 89) u122 122),Z3620,Z3620⟩⟩,⟨⟨(R u68 Z605 68),Z5510,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u96 Z1654 96),(R (R Z6293 u77 77) u82 82),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2481 112),Z7111,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z4757,(R Z7551 u82 82),Z4757,Z4757⟩⟩,⟨⟨(R u83 (R u68 Z1023 68) 83),Z5634,(R u83 (R u68 Z1023 68) 83),(R u83 (R u68 Z1023 68) 83)⟩,⟨Z2004,(R Z6484 u122 122),Z2004,Z2004⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z7201 u77 77),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩,⟨Z4968,(R Z7741 u98 98),Z4968,Z4968⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),Z5141,(R u68 Z183 68),(R u68 Z183 68)⟩,⟨(R (R Z1356 u89 89) u122 122),Z5844,(R (R Z1356 u89 89) u122 122),(R (R Z1356 u89 89) u122 122)⟩,⟨Z2223,(R Z6920 u75 75),Z2223,Z2223⟩,⟨Z3337,(R (R Z7355 u75 75) u98 98),Z3337,Z3337⟩⟩,⟨⟨(R Z378 u4 4),Z5297,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨(R u96 Z1558 96),Z6142,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2377 112),(R Z7043 u98 98),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3759,(R (R Z7465 u77 77) u122 122),Z3759,Z3759⟩⟩,⟨⟨Z695,Z5552,Z695,Z695⟩,⟨Z1796,(R (R Z6328 u77 77) u116 116),Z1796,Z1796⟩,⟨(R u118 Z2774 118),(R Z7129 u98 98),(R u118 Z2774 118),(R u118 Z2774 118)⟩,⟨Z4779,(R Z7650 u98 98),Z4779,Z4779⟩⟩,⟨⟨Z1096,Z5670,Z1096,Z1096⟩,⟨Z2027,(R Z6532 u89 89),Z2027,Z2027⟩,⟨Z3077,Z7237,Z3077,Z3077⟩,⟨Z4989,(R (R Z7784 u116 116) u122 122),Z4989,Z4989⟩⟩⟩,⟨⟨⟨(R Z244 u77 77),Z5176,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u32 Z1431 32),Z5872,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2259 48),(R (R Z6943 u77 77) u122 122),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3452,(R Z7382 u75 75),Z3452,Z3452⟩⟩,⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5371,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1599 96),(R Z6194 u98 98),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2411 48),(R Z7061 u75 75),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3873,(R Z7508 u82 82),Z3873,Z3873⟩⟩,⟨⟨Z741,Z5584,Z741,Z741⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R Z6362 u82 82) u98 98),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2821,Z7151,Z2821,Z2821⟩,⟨Z4907,Z7672,Z4907,Z4907⟩⟩,⟨⟨Z1172,Z5720,Z1172,Z1172⟩,⟨(R u112 Z2067 112),Z6574,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3147,Z7274,Z3147,Z3147⟩,Z5027⟩⟩,⟨⟨⟨Z294,Z5217,Z294,Z294⟩,⟨Z1482,Z6065,Z1482,Z1482⟩,⟨Z2310,Z6981,Z2310,Z2310⟩,⟨Z3540,(R (R Z7407 u77 77) u82 82),Z3540,Z3540⟩⟩,⟨⟨Z509,Z5437,Z509,Z509⟩,⟨(R u32 Z1634 32),(R (R Z6253 u75 75) u98 98),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2462 48),(R Z7080 u77 77),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z4735,(R (R (R Z7528 u82 82) u98 98) u122 122),Z4735,Z4735⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5610,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u118 Z1953 118),(R Z6449 u89 89),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 Z2870 118),(R Z7176 u75 75),(R u118 Z2870 118),(R u118 Z2870 118)⟩,⟨Z4926,(R Z7704 u89 89),Z4926,Z4926⟩⟩,⟨⟨(R u32 Z1212 32),Z5760,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z6620 u122 122),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨Z3211,(R (R Z7308 u75 75) u82 82),Z3211,Z3211⟩,Z5062⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z5116,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1307,Z5825,Z1307,Z1307⟩,⟨(R (R Z2187 u98 98) u122 122),Z6712,(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,⟨Z3264,(R Z7342 u75 75),Z3264,Z3264⟩⟩,⟨⟨Z340,Z5262,Z340,Z340⟩,⟨(R u32 Z1530 32),(R Z6114 u82 82),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2349 48),Z7014,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3658,(R (R Z7445 u77 77) u98 98),Z3658,Z3658⟩⟩,⟨⟨Z628,Z5515,Z628,Z628⟩,⟨(R u96 Z1658 96),(R (R Z6305 u77 77) u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2485 112),Z7116,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z4762,(R Z7634 u89 89),Z4762,Z4762⟩⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),Z5638,(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z2014,(R (R Z6494 u89 89) u98 98),Z2014,Z2014⟩,⟨Z3032,(R Z7206 u82 82),Z3032,Z3032⟩,⟨Z4972,(R (R (R Z7756 u98 98) u116 116) u122 122),Z4972,Z4972⟩⟩⟩,⟨⟨⟨(R u68 Z187 68),Z5146,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1360,Z5850,Z1360,Z1360⟩,⟨Z2232,(R Z6924 u75 75),Z2232,Z2232⟩,⟨Z3392,(R Z7362 u75 75),Z3392,Z3392⟩⟩,⟨⟨(R u68 Z385 68),Z5304,(R u68 Z385 68),(R u68 Z385 68)⟩,⟨Z1570,Z6156,Z1570,Z1570⟩,⟨(R u112 Z2387 112),(R Z7047 u116 116),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3763,(R (R Z7477 u77 77) u116 116),Z3763,Z3763⟩⟩,⟨⟨Z716,Z5563,Z716,Z716⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z6340 u77 77) u122 122),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u118 (R u114 Z2778 114) 118),(R Z7136 u98 98),(R u118 (R u114 Z2778 114) 118),(R u118 (R u114 Z2778 114) 118)⟩,⟨Z4837,(R Z7654 u116 116),Z4837,Z4837⟩⟩,⟨⟨(R Z1117 u54 54),Z5685,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨(R u48 Z2032 48),(R Z6540 u98 98),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3101 u122 122),(R Z7241 u89 89),(R Z3101 u122 122),(R Z3101 u122 122)⟩,⟨Z5003,(R Z7800 u122 122),Z5003,Z5003⟩⟩⟩,⟨⟨⟨Z263,Z5183,Z263,Z263⟩,⟨(R u96 Z1445 96),Z6029,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2273 112),(R (R Z6948 u82 82) u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3460,(R (R Z7387 u75 75) u116 116),Z3460,Z3460⟩⟩,⟨⟨Z489,Z5411,Z489,Z489⟩,⟨(R u96 Z1603 96),Z6205,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2431 112),(R Z7066 u75 75),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3877,(R (R (R Z7512 u82 82) u89 89) u98 98),Z3877,Z3877⟩⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z5592,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨(R (R Z1918 u97 97) u117 117),(R Z6367 u82 82),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z7159 u116 116),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩,⟨Z4912,(R (R Z7688 u89 89) u98 98),Z4912,Z4912⟩⟩,⟨⟨(R u83 Z1180 83),Z5732,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨(R u112 Z2076 112),Z6588,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R (R Z7293 u75 75) u77 77) u82 82),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩,Z5040⟩⟩,⟨⟨⟨Z298,Z5233,Z298,Z298⟩,⟨Z1486,Z6070,Z1486,Z1486⟩,⟨Z2315,(R Z6985 u89 89),Z2315,Z2315⟩,⟨Z3566,(R (R Z7423 u77 77) u89 89),Z3566,Z3566⟩⟩,⟨⟨Z518,Z5459,Z518,Z518⟩,⟨(R u32 Z1642 32),(R Z6258 u75 75),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2468 48),(R (R Z7085 u82 82) u98 98),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z4740,(R Z7532 u82 82),Z4740,Z4740⟩⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z5616,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u118 Z1966 118),(R Z6456 u98 98),(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2962,(R Z7180 u75 75),Z2962,Z2962⟩,⟨Z4933,(R Z7710 u89 89),Z4933,Z4933⟩⟩,⟨⟨(R u32 Z1219 32),Z5773,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2138,Z6640,Z2138,Z2138⟩,⟨Z3228,(R (R Z7312 u75 75) u82 82),Z3228,Z3228⟩,Z5066⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5120,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨Z1316,Z5832,Z1316,Z1316⟩,⟨Z2203,Z6894,Z2203,Z2203⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7346 u75 75) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z347 u67 67),Z5266,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1534 32),(R Z6129 u98 98),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2359 48),(R (R Z7024 u116 116) u122 122),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3679,(R (R Z7451 u77 77) u98 98),Z3679,Z3679⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5537,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R Z6310 u77 77) u98 98),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2647,(R Z7120 u89 89),Z2647,Z2647⟩,⟨Z4768,(R (R Z7640 u89 89) u122 122),Z4768,Z4768⟩⟩,⟨⟨Z1071,Z5646,Z1071,Z1071⟩,⟨Z2019,(R Z6502 u89 89),Z2019,Z2019⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R Z7212 u82 82) u122 122),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩,⟨Z4979,Z7769,Z4979,Z4979⟩⟩⟩,⟨⟨⟨(R u68 (R Z191 u67 67) 68),Z5158,(R u68 (R Z191 u67 67) 68),(R u68 (R Z191 u67 67) 68)⟩,⟨(R u83 Z1395 83),Z5861,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨(R Z2240 u75 75),(R (R Z6929 u75 75) u122 122),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3397,(R (R Z7367 u75 75) u122 122),Z3397,Z3397⟩⟩,⟨⟨Z403,Z5312,Z403,Z403⟩,⟨(R u32 Z1575 32),Z6164,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2403 48),Z7052,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3830,(R (R Z7486 u77 77) u122 122),Z3830,Z3830⟩⟩,⟨⟨(R Z721 u77 77),Z5569,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R Z1843 u4 4),(R Z6346 u77 77),(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨Z2787,(R Z7142 u122 122),Z2787,Z2787⟩,⟨Z4858,Z7660,Z4858,Z4858⟩⟩,⟨⟨(R u118 Z1131 118),Z5696,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u48 Z2045 48),(R Z6556 u98 98),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3109,Z7257,Z3109,Z3109⟩,⟨Z5008,Z7814,Z5008,Z5008⟩⟩⟩,⟨⟨⟨Z276,Z5189,Z276,Z276⟩,⟨(R u96 Z1456 96),(R Z6038 u75 75),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2280 112),(R (R Z6953 u82 82) u116 116),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3510,(R (R Z7396 u75 75) u122 122),Z3510,Z3510⟩⟩,⟨⟨Z497,Z5418,Z497,Z497⟩,⟨(R u96 Z1607 96),(R Z6222 u122 122),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2435 112),(R (R Z7071 u77 77) u89 89),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3881,(R (R Z7518 u82 82) u89 89),Z3881,Z3881⟩⟩,⟨⟨Z777,Z5599,Z777,Z777⟩,⟨Z1924,(R Z6376 u82 82),Z1924,Z1924⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z7167 u122 122),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩,⟨Z4917,(R (R (R Z7694 u89 89) u98 98) u122 122),Z4917,Z4917⟩⟩,⟨⟨(R u83 Z1187 83),Z5744,(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),Z6597,(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨Z3181,(R (R Z7298 u75 75) u77 77),Z3181,Z3181⟩,Z5046⟩⟩,⟨⟨⟨Z308,Z5238,Z308,Z308⟩,⟨Z1507,Z6088,Z1507,Z1507⟩,⟨Z2327,(R Z6990 u89 89),Z2327,Z2327⟩,⟨Z3595,(R (R Z7431 u77 77) u122 122),Z3595,Z3595⟩⟩,⟨⟨(R u3 Z529 3),Z5483,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨(R u96 Z1646 96),(R Z6268 u75 75),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2473 112),(R (R Z7089 u82 82) u116 116),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z4746,(R Z7538 u82 82),Z4746,Z4746⟩⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5623,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨Z1989,Z6462,Z1989,Z1989⟩,⟨(R (R (R Z2970 u50 50) u57 57) u186 186),(R Z7187 u75 75),(R (R (R Z2970 u50 50) u57 57) u186 186),(R (R (R Z2970 u50 50) u57 57) u186 186)⟩,⟨Z4939,(R (R Z7715 u89 89) u122 122),Z4939,Z4939⟩⟩,⟨⟨(R u96 Z1235 96),Z5786,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2146,Z6649,Z2146,Z2146⟩,⟨Z3235,(R (R (R Z7317 u75 75) u82 82) u122 122),Z3235,Z3235⟩,Z5070⟩⟩⟩,⟨⟨⟨⟨(R u68 Z179 68),Z5127,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨Z1330,Z5838,Z1330,Z1330⟩,⟨Z2210,(R Z6901 u75 75),Z2210,Z2210⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7351 u75 75) u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z352 u67 67),Z5280,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1548 96),Z6134,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2363 48),(R Z7037 u75 75),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3710,(R (R Z7455 u77 77) u116 116),Z3710,Z3710⟩⟩,⟨⟨Z678,Z5543,Z678,Z678⟩,⟨(R u3 Z1772 3),(R Z6320 u77 77),(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R Z7125 u89 89) u122 122),(R (R (R Z2652 u50 50) u51 51) u180 180),(R (R (R Z2652 u50 50) u51 51) u180 180)⟩,⟨Z4773,(R Z7644 u98 98),Z4773,Z4773⟩⟩,⟨⟨(R (R Z1091 u81 81) u117 117),Z5652,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z2023,(R Z6520 u89 89),Z2023,Z2023⟩,⟨Z3054,Z7230,Z3054,Z3054⟩,⟨Z4983,Z7775,Z4983,Z4983⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5164,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1419 32),Z5866,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2249 48),(R Z6934 u77 77),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3434,(R (R Z7374 u75 75) u122 122),Z3434,Z3434⟩⟩,⟨⟨Z471,Z5363,Z471,Z471⟩,⟨(R u32 Z1579 32),(R Z6178 u82 82),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2407 48),(R (R Z7057 u75 75) u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3860,(R (R Z7502 u82 82) u98 98),Z3860,Z3860⟩⟩,⟨⟨Z737,Z5577,Z737,Z737⟩,⟨(R (R Z1865 u98 98) u116 116),(R Z6356 u82 82),(R (R Z1865 u98 98) u116 116),(R (R Z1865 u98 98) u116 116)⟩,⟨Z2807,(R Z7146 u116 116),Z2807,Z2807⟩,⟨Z4903,Z7665,Z4903,Z4903⟩⟩,⟨⟨Z1148,Z5707,Z1148,Z1148⟩,⟨(R u112 Z2058 112),(R Z6564 u98 98),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z7263,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩,Z5015⟩⟩,⟨⟨⟨Z287,Z5211,Z287,Z287⟩,⟨Z1466,(R Z6048 u82 82),Z1466,Z1466⟩,⟨(R u112 Z2287 112),Z6973,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3530,(R (R Z7402 u77 77) u82 82),Z3530,Z3530⟩⟩,⟨⟨Z501,Z5430,Z501,Z501⟩,⟨(R u32 Z1629 32),(R (R Z6237 u75 75) u82 82),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2457 48),(R Z7075 u77 77),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3885,(R (R Z7522 u82 82) u98 98),Z3885,Z3885⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5603,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1937,(R (R Z6392 u82 82) u122 122),Z1937,Z1937⟩,⟨(R Z2864 u54 54),(R Z7171 u122 122),(R Z2864 u54 54),(R Z2864 u54 54)⟩,⟨Z4921,(R Z7698 u89 89),Z4921,Z4921⟩⟩,⟨⟨(R u83 Z1193 83),Z5749,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨Z2113,(R Z6608 u116 116),Z2113,Z2113⟩,⟨(R u118 Z3193 118),(R (R Z7303 u75 75) u77 77),(R u118 Z3193 118),(R u118 Z3193 118)⟩,Z5058⟩⟩,⟨⟨⟨(R u3 Z319 3),Z5242,(R u3 Z319 3),(R u3 Z319 3)⟩,⟨(R Z1516 u77 77),Z6097,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨Z2335,Z7001,Z2335,Z2335⟩,⟨Z3616,(R (R Z7436 u77 77) u89 89),Z3616,Z3616⟩⟩,⟨⟨(R Z587 u4 4),Z5492,(R Z587 u4 4),(R Z587 u4 4)⟩,⟨(R u96 Z1650 96),(R (R Z6284 u75 75) u122 122),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2477 112),(R Z7107 u89 89),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z4751,(R Z7544 u82 82),Z4751,Z4751⟩⟩,⟨⟨(R (R Z1010 u4 4) u19 19),Z5629,(R (R Z1010 u4 4) u19 19),(R (R Z1010 u4 4) u19 19)⟩,⟨Z1996,(R Z6472 u116 116),Z1996,Z1996⟩,⟨Z3006,(R (R Z7192 u77 77) u98 98),Z3006,Z3006⟩,⟨Z4960,(R (R Z7731 u89 89) u122 122),Z4960,Z4960⟩⟩,⟨⟨(R u96 Z1244 96),Z5796,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2157,(R Z6668 u116 116),Z2157,Z2157⟩,⟨Z3251,(R (R Z7333 u75 75) u98 98),Z3251,Z3251⟩,Z5097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5111,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z5816,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R (R Z2183 u98 98) u122 122),Z6700,(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,⟨Z3260,(R Z7339 u75 75),Z3260,Z3260⟩⟩,⟨⟨Z334,Z5256,Z334,Z334⟩,⟨(R u32 Z1521 32),(R Z6108 u75 75),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R Z2345 u77 77),Z7009,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3653,(R (R Z7442 u77 77) u89 89),Z3653,Z3653⟩⟩,⟨⟨(R Z614 u75 75),Z5511,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1655 96),(R (R Z6294 u77 77) u82 82),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2482 112),(R Z7112 u116 116),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z4758,(R Z7562 u82 82),Z4758,Z4758⟩⟩,⟨⟨Z1042,Z5635,Z1042,Z1042⟩,⟨Z2007,Z6488,Z2007,Z2007⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),(R Z7203 u82 82),(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,⟨Z4969,(R Z7747 u98 98),Z4969,Z4969⟩⟩⟩,⟨⟨⟨(R u68 Z184 68),Z5143,(R u68 Z184 68),(R u68 Z184 68)⟩,⟨(R (R (R Z1357 u82 82) u89 89) u122 122),Z5846,(R (R (R Z1357 u82 82) u89 89) u122 122),(R (R (R Z1357 u82 82) u89 89) u122 122)⟩,⟨Z2226,(R (R Z6921 u75 75) u89 89),Z2226,Z2226⟩,⟨Z3339,(R (R Z7358 u75 75) u98 98),Z3339,Z3339⟩⟩,⟨⟨(R Z379 u4 4),Z5298,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨(R u96 Z1559 96),Z6144,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2378 112),Z7044,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3760,(R (R Z7471 u77 77) u122 122),Z3760,Z3760⟩⟩,⟨⟨Z697,Z5555,Z697,Z697⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6334 u77 77),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u118 Z2775 118),(R Z7130 u98 98),(R u118 Z2775 118),(R u118 Z2775 118)⟩,⟨Z4782,(R Z7651 u98 98),Z4782,Z4782⟩⟩,⟨⟨Z1100,Z5671,Z1100,Z1100⟩,⟨Z2028,(R Z6533 u98 98),Z2028,Z2028⟩,⟨Z3078,(R (R Z7238 u89 89) u98 98),Z3078,Z3078⟩,⟨Z4990,(R Z7785 u116 116),Z4990,Z4990⟩⟩⟩,⟨⟨⟨Z247,Z5177,Z247,Z247⟩,⟨(R u32 Z1432 32),Z5879,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2260 48),(R Z6944 u77 77),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3454,(R (R Z7384 u75 75) u116 116),Z3454,Z3454⟩⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5372,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1600 96),Z6197,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2428 112),(R (R Z7062 u75 75) u116 116),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3874,(R (R Z7509 u82 82) u122 122),Z3874,Z3874⟩⟩,⟨⟨Z742,Z5585,Z742,Z742⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R Z6364 u82 82) u98 98),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨Z2822,(R Z7152 u116 116),Z2822,Z2822⟩,⟨Z4908,(R Z7682 u122 122),Z4908,Z4908⟩⟩,⟨⟨(R Z1173 u19 19),Z5727,(R Z1173 u19 19),(R Z1173 u19 19)⟩,⟨(R u112 Z2071 112),Z6576,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z7275 u122 122),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩,Z5028⟩⟩,⟨⟨⟨Z295,Z5224,Z295,Z295⟩,⟨Z1483,Z6066,Z1483,Z1483⟩,⟨Z2312,(R (R Z6982 u89 89) u98 98),Z2312,Z2312⟩,⟨Z3542,(R (R (R Z7408 u77 77) u82 82) u122 122),Z3542,Z3542⟩⟩,⟨⟨Z510,Z5441,Z510,Z510⟩,⟨(R u32 Z1636 32),(R (R Z6254 u75 75) u98 98),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2464 48),(R Z7081 u77 77),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z4736,(R (R Z7529 u82 82) u98 98),Z4736,Z4736⟩⟩,⟨⟨Z894,Z5611,Z894,Z894⟩,⟨(R u118 Z1958 118),(R Z6450 u89 89),(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R Z2891 u116 116),(R (R Z7177 u75 75) u89 89),(R Z2891 u116 116),(R Z2891 u116 116)⟩,⟨Z4927,(R Z7705 u89 89),Z4927,Z4927⟩⟩,⟨⟨(R u32 Z1215 32),Z5764,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2134 u97 97) u121 121),Z6624,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨Z3222,(R (R (R Z7309 u75 75) u82 82) u89 89),Z3222,Z3222⟩,Z5063⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z5117,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1309,Z5827,Z1309,Z1309⟩,⟨(R (R Z2188 u98 98) u122 122),(R Z6887 u82 82),(R (R Z2188 u98 98) u122 122),(R (R Z2188 u98 98) u122 122)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7343 u75 75) u89 89) u98 98),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z341,Z5263,Z341,Z341⟩,⟨(R u32 Z1531 32),(R Z6116 u82 82),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2350 48),Z7015,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3672,(R (R Z7446 u77 77) u98 98),Z3672,Z3672⟩⟩,⟨⟨Z634,Z5519,Z634,Z634⟩,⟨Z1723,(R (R Z6306 u77 77) u89 89),Z1723,Z1723⟩,⟨(R u112 Z2487 112),Z7117,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z4763,(R Z7635 u89 89),Z4763,Z4763⟩⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),Z5640,(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z2015,(R (R Z6496 u89 89) u98 98),Z2015,Z2015⟩,⟨Z3035,(R Z7207 u82 82),Z3035,Z3035⟩,⟨Z4973,(R (R Z7763 u98 98) u122 122),Z4973,Z4973⟩⟩⟩,⟨⟨⟨(R u68 (R Z188 u67 67) 68),Z5147,(R u68 (R Z188 u67 67) 68),(R u68 (R Z188 u67 67) 68)⟩,⟨Z1364,Z5851,Z1364,Z1364⟩,⟨Z2236,(R Z6925 u75 75),Z2236,Z2236⟩,⟨Z3393,(R Z7363 u75 75),Z3393,Z3393⟩⟩,⟨⟨(R u68 Z386 68),Z5305,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1572,(R Z6157 u122 122),Z1572,Z1572⟩,⟨(R u112 Z2389 112),Z7049,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3764,(R (R Z7478 u77 77) u116 116),Z3764,Z3764⟩⟩,⟨⟨(R Z718 u77 77),Z5564,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨Z1818,(R Z6342 u77 77),Z1818,Z1818⟩,⟨(R u118 (R u114 Z2779 114) 118),Z7137,(R u118 (R u114 Z2779 114) 118),(R u118 (R u114 Z2779 114) 118)⟩,⟨Z4848,(R Z7657 u122 122),Z4848,Z4848⟩⟩,⟨⟨(R Z1119 u54 54),Z5687,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u48 Z2035 48),(R Z6541 u98 98),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z3104 u116 116) u122 122),(R (R Z7245 u89 89) u122 122),(R (R Z3104 u116 116) u122 122),(R (R Z3104 u116 116) u122 122)⟩,⟨Z5004,Z7802,Z5004,Z5004⟩⟩⟩,⟨⟨⟨Z267,Z5184,Z267,Z267⟩,⟨(R u96 Z1446 96),Z6030,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2274 112),(R (R Z6949 u82 82) u98 98),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3462,(R (R Z7392 u75 75) u122 122),Z3462,Z3462⟩⟩,⟨⟨Z491,Z5414,Z491,Z491⟩,⟨(R u96 Z1604 96),(R Z6212 u116 116),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2432 112),(R Z7067 u75 75),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3878,(R (R Z7513 u82 82) u89 89),Z3878,Z3878⟩⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z5596,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z6368 u82 82),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R (R Z2835 u115 115) u117 117),(R (R Z7160 u116 116) u122 122),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩,⟨Z4913,(R (R Z7689 u89 89) u98 98),Z4913,Z4913⟩⟩,⟨⟨(R u83 Z1181 83),Z5733,(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨Z2083,(R Z6591 u122 122),Z2083,Z2083⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R Z7295 u75 75) u77 77),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩,Z5041⟩⟩,⟨⟨⟨Z299,Z5235,Z299,Z299⟩,⟨Z1489,Z6074,Z1489,Z1489⟩,⟨Z2318,(R (R Z6986 u89 89) u116 116),Z2318,Z2318⟩,⟨Z3575,(R (R Z7424 u77 77) u98 98),Z3575,Z3575⟩⟩,⟨⟨Z519,Z5462,Z519,Z519⟩,⟨(R u96 Z1643 96),(R Z6260 u75 75),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2469 48),(R Z7086 u82 82),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z4742,(R Z7535 u82 82),Z4742,Z4742⟩⟩,⟨⟨(R u83 Z967 83),Z5618,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R u118 Z1970 118),Z6457,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2965,(R Z7184 u75 75),Z2965,Z2965⟩,⟨Z4934,(R Z7711 u89 89),Z4934,Z4934⟩⟩,⟨⟨(R u32 Z1221 32),Z5778,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2141,(R Z6641 u122 122),Z2141,Z2141⟩,⟨Z3229,(R (R Z7313 u75 75) u82 82),Z3229,Z3229⟩,Z5067⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z5121,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨Z1317,Z5834,Z1317,Z1317⟩,⟨Z2204,(R Z6898 u122 122),Z2204,Z2204⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7347 u75 75) u89 89) u116 116),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z348 u67 67),Z5267,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1535 32),(R Z6130 u98 98),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2360 48),(R Z7031 u122 122),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3680,(R (R Z7452 u77 77) u98 98),Z3680,Z3680⟩⟩,⟨⟨Z671,Z5538,Z671,Z671⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R Z6314 u77 77),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2648,(R Z7121 u89 89),Z2648,Z2648⟩,⟨Z4769,(R Z7641 u89 89),Z4769,Z4769⟩⟩,⟨⟨Z1076,Z5647,Z1076,Z1076⟩,⟨Z2020,(R Z6504 u89 89),Z2020,Z2020⟩,⟨(R (R Z3049 u115 115) u121 121),(R Z7227 u89 89),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩,⟨Z4980,(R Z7770 u116 116),Z4980,Z4980⟩⟩⟩,⟨⟨⟨(R u68 (R Z192 u67 67) 68),Z5159,(R u68 (R Z192 u67 67) 68),(R u68 (R Z192 u67 67) 68)⟩,⟨(R u83 Z1404 83),Z5862,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2242,(R Z6930 u75 75),Z2242,Z2242⟩,⟨Z3399,(R Z7369 u75 75),Z3399,Z3399⟩⟩,⟨⟨(R u65 Z441 65),Z5345,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1576 32),Z6168,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2404 48),(R (R Z7053 u75 75) u77 77),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3831,(R (R Z7487 u77 77) u122 122),Z3831,Z3831⟩⟩,⟨⟨Z723,Z5570,Z723,Z723⟩,⟨(R Z1844 u4 4),(R Z6347 u77 77),(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨Z2795,Z7143,Z2795,Z2795⟩,⟨Z4878,(R Z7661 u116 116),Z4878,Z4878⟩⟩,⟨⟨(R u118 Z1137 118),Z5700,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u48 Z2047 48),(R (R Z6557 u98 98) u122 122),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3115,Z7258,Z3115,Z3115⟩,⟨Z5010,(R Z7816 u122 122),Z5010,Z5010⟩⟩⟩,⟨⟨⟨Z281,Z5192,Z281,Z281⟩,⟨(R u96 Z1457 96),(R Z6041 u77 77),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2281 112),(R (R Z6956 u82 82) u122 122),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3512,(R (R Z7399 u77 77) u82 82),Z3512,Z3512⟩⟩,⟨⟨Z498,Z5423,Z498,Z498⟩,⟨(R u96 Z1608 96),(R Z6224 u122 122),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2436 112),(R (R Z7072 u77 77) u98 98),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3882,(R (R (R Z7519 u82 82) u89 89) u122 122),Z3882,Z3882⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5600,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1925,(R (R Z6377 u82 82) u116 116),Z1925,Z1925⟩,⟨Z2846,Z7168,Z2846,Z2846⟩,⟨Z4918,(R (R Z7695 u89 89) u98 98),Z4918,Z4918⟩⟩,⟨⟨Z1190,Z5745,Z1190,Z1190⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),Z6600,(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R Z3182 u54 54),(R (R Z7299 u75 75) u77 77),(R Z3182 u54 54),(R Z3182 u54 54)⟩,Z5053⟩⟩,⟨⟨⟨Z309,Z5239,Z309,Z309⟩,⟨(R (R Z1513 u77 77) u89 89),(R Z6090 u122 122),(R (R Z1513 u77 77) u89 89),(R (R Z1513 u77 77) u89 89)⟩,⟨Z2329,(R Z6991 u89 89),Z2329,Z2329⟩,⟨Z3596,(R Z7433 u77 77),Z3596,Z3596⟩⟩,⟨⟨(R u3 Z530 3),Z5484,(R u3 Z530 3),(R u3 Z530 3)⟩,⟨(R u96 Z1647 96),(R (R Z6272 u75 75) u116 116),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2474 112),(R (R Z7092 u82 82) u122 122),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z4747,(R Z7539 u82 82),Z4747,Z4747⟩⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5624,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1990,Z6463,Z1990,Z1990⟩,⟨(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R Z7188 u77 77) u82 82),(R (R (R Z2971 u50 50) u57 57) u186 186),(R (R (R Z2971 u50 50) u57 57) u186 186)⟩,⟨Z4955,(R Z7716 u89 89),Z4955,Z4955⟩⟩,⟨⟨(R u96 Z1236 96),Z5787,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2151,Z6652,Z2151,Z2151⟩,⟨Z3236,(R (R Z7318 u75 75) u82 82),Z3236,Z3236⟩,Z5071⟩⟩⟩,⟨⟨⟨⟨(R u68 Z180 68),Z5133,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨Z1333,Z5841,Z1333,Z1333⟩,⟨Z2214,(R Z6906 u89 89),Z2214,Z2214⟩,⟨Z3331,(R (R Z7352 u75 75) u89 89),Z3331,Z3331⟩⟩,⟨⟨(R Z374 u4 4),Z5287,(R Z374 u4 4),(R Z374 u4 4)⟩,⟨(R u96 Z1549 96),Z6136,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2364 48),(R Z7038 u77 77),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3716,(R (R Z7458 u77 77) u122 122),Z3716,Z3716⟩⟩,⟨⟨Z679,Z5544,Z679,Z679⟩,⟨(R u3 Z1774 3),(R Z6322 u77 77),(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u118 (R u114 Z2771 114) 118),(R Z7126 u89 89),(R u118 (R u114 Z2771 114) 118),(R u118 (R u114 Z2771 114) 118)⟩,⟨Z4774,(R Z7645 u98 98),Z4774,Z4774⟩⟩,⟨⟨(R (R Z1093 u81 81) u117 117),Z5653,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z2024,(R (R Z6524 u89 89) u122 122),Z2024,Z2024⟩,⟨Z3055,Z7231,Z3055,Z3055⟩,⟨Z4984,(R Z7779 u122 122),Z4984,Z4984⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5167,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u32 Z1425 32),Z5867,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2253 48),(R (R Z6935 u77 77) u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3436,(R Z7376 u75 75),Z3436,Z3436⟩⟩,⟨⟨Z472,Z5368,Z472,Z472⟩,⟨(R u32 Z1580 32),Z6186,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2408 48),(R (R Z7058 u75 75) u98 98),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3861,(R Z7503 u82 82),Z3861,Z3861⟩⟩,⟨⟨Z738,Z5580,Z738,Z738⟩,⟨Z1871,(R (R Z6357 u82 82) u89 89),Z1871,Z1871⟩,⟨(R (R (R Z2809 u51 51) u53 53) u183 183),Z7148,(R (R (R Z2809 u51 51) u53 53) u183 183),(R (R (R Z2809 u51 51) u53 53) u183 183)⟩,⟨Z4904,Z7666,Z4904,Z4904⟩⟩,⟨⟨Z1152,Z5713,Z1152,Z1152⟩,⟨(R u112 Z2061 112),(R Z6568 u98 98),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z7264,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩,Z5019⟩⟩,⟨⟨⟨Z288,Z5212,Z288,Z288⟩,⟨Z1472,Z6054,Z1472,Z1472⟩,⟨Z2295,Z6975,Z2295,Z2295⟩,⟨Z3531,(R (R Z7403 u77 77) u82 82),Z3531,Z3531⟩⟩,⟨⟨Z506,Z5432,Z506,Z506⟩,⟨(R u32 Z1630 32),(R (R Z6238 u75 75) u82 82),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2458 48),(R (R Z7076 u77 77) u116 116),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3886,(R (R Z7523 u82 82) u98 98),Z3886,Z3886⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5605,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R Z1945 u54 54),(R Z6396 u82 82),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2865,Z7172,Z2865,Z2865⟩,⟨Z4922,(R Z7701 u89 89),Z4922,Z4922⟩⟩,⟨⟨Z1198,Z5750,Z1198,Z1198⟩,⟨Z2116,Z6613,Z2116,Z2116⟩,⟨Z3194,(R (R (R Z7304 u75 75) u77 77) u122 122),Z3194,Z3194⟩,Z5059⟩⟩,⟨⟨⟨Z320,Z5244,Z320,Z320⟩,⟨(R (R Z1517 u77 77) u89 89),Z6098,(R (R Z1517 u77 77) u89 89),(R (R Z1517 u77 77) u89 89)⟩,⟨Z2338,Z7002,Z2338,Z2338⟩,⟨Z3617,(R (R Z7437 u77 77) u89 89),Z3617,Z3617⟩⟩,⟨⟨Z588,Z5493,Z588,Z588⟩,⟨(R u96 Z1651 96),(R Z6288 u75 75),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2478 112),(R Z7108 u98 98),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z4752,(R Z7545 u82 82),Z4752,Z4752⟩⟩,⟨⟨(R (R Z1014 u4 4) u19 19),Z5631,(R (R Z1014 u4 4) u19 19),(R (R Z1014 u4 4) u19 19)⟩,⟨Z1997,Z6480,Z1997,Z1997⟩,⟨Z3009,(R Z7193 u77 77),Z3009,Z3009⟩,⟨Z4961,(R Z7732 u89 89),Z4961,Z4961⟩⟩,⟨⟨(R u96 Z1245 96),Z5800,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2158,(R Z6672 u116 116),Z2158,Z2158⟩,⟨Z3252,(R Z7334 u75 75),Z3252,Z3252⟩,Z5100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z5113,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z5817,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R Z2184 u98 98),(R Z6704 u122 122),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z3261,(R (R Z7340 u75 75) u122 122),Z3261,Z3261⟩⟩,⟨⟨Z335,Z5259,Z335,Z335⟩,⟨(R u32 Z1522 32),(R Z6110 u77 77),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2346 u77 77),Z7012,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3654,(R (R Z7443 u77 77) u89 89),Z3654,Z3654⟩⟩,⟨⟨Z621,Z5512,Z621,Z621⟩,⟨(R u96 Z1656 96),(R Z6302 u77 77),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2483 112),Z7114,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z4760,(R Z7563 u82 82),Z4760,Z4760⟩⟩,⟨⟨Z1044,Z5636,Z1044,Z1044⟩,⟨Z2009,Z6490,Z2009,Z2009⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R Z7204 u82 82) u89 89),(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩,⟨Z4970,(R (R Z7751 u98 98) u122 122),Z4970,Z4970⟩⟩⟩,⟨⟨⟨(R u68 Z185 68),Z5144,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R (R (R Z1358 u82 82) u89 89) u122 122),Z5848,(R (R (R Z1358 u82 82) u89 89) u122 122),(R (R (R Z1358 u82 82) u89 89) u122 122)⟩,⟨Z2227,(R (R Z6922 u75 75) u98 98),Z2227,Z2227⟩,⟨Z3340,(R (R (R Z7359 u75 75) u98 98) u122 122),Z3340,Z3340⟩⟩,⟨⟨(R u68 Z380 68),Z5301,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨(R u96 Z1560 96),(R Z6148 u116 116),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2385 112),Z7045,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3761,(R Z7473 u77 77),Z3761,Z3761⟩⟩,⟨⟨Z714,Z5557,Z714,Z714⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z6336 u77 77),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u118 Z2776 118),(R (R Z7134 u98 98) u122 122),(R u118 Z2776 118),(R u118 Z2776 118)⟩,⟨Z4802,Z7652,Z4802,Z4802⟩⟩,⟨⟨Z1101,Z5681,Z1101,Z1101⟩,⟨Z2029,(R Z6534 u98 98),Z2029,Z2029⟩,⟨(R (R Z3099 u116 116) u122 122),(R Z7239 u89 89),(R (R Z3099 u116 116) u122 122),(R (R Z3099 u116 116) u122 122)⟩,⟨Z5000,(R Z7791 u122 122),Z5000,Z5000⟩⟩⟩,⟨⟨⟨Z261,Z5178,Z261,Z261⟩,⟨(R u96 Z1440 96),(R Z5930 u116 116),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2261 48),(R Z6945 u77 77),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3455,(R (R (R Z7385 u75 75) u116 116) u122 122),Z3455,Z3455⟩⟩,⟨⟨Z486,Z5381,Z486,Z486⟩,⟨(R u96 Z1601 96),Z6199,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2429 112),(R Z7064 u75 75),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3875,(R Z7510 u82 82),Z3875,Z3875⟩⟩,⟨⟨Z749,Z5586,Z749,Z749⟩,⟨Z1899,(R Z6365 u82 82),Z1899,Z1899⟩,⟨Z2823,Z7154,Z2823,Z2823⟩,⟨Z4910,(R Z7686 u122 122),Z4910,Z4910⟩⟩,⟨⟨(R u83 Z1175 83),Z5730,(R u83 Z1175 83),(R u83 Z1175 83)⟩,⟨(R u112 Z2073 112),(R Z6577 u116 116),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R (R Z3153 u117 117) u121 121),Z7277,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩,Z5030⟩⟩,⟨⟨⟨Z296,Z5228,Z296,Z296⟩,⟨Z1484,Z6067,Z1484,Z1484⟩,⟨Z2313,(R Z6983 u89 89),Z2313,Z2313⟩,⟨Z3543,(R (R Z7409 u77 77) u82 82),Z3543,Z3543⟩⟩,⟨⟨Z511,Z5442,Z511,Z511⟩,⟨(R u32 Z1637 32),(R (R Z6255 u75 75) u98 98),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2466 48),(R Z7083 u82 82),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z4737,(R (R Z7530 u82 82) u98 98),Z4737,Z4737⟩⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z5614,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1959,(R Z6452 u89 89),Z1959,Z1959⟩,⟨Z2958,(R (R Z7178 u75 75) u98 98),Z2958,Z2958⟩,⟨Z4931,(R Z7708 u89 89),Z4931,Z4931⟩⟩,⟨⟨(R u32 Z1216 32),Z5767,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2135 u97 97) u121 121),Z6625,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3225,(R (R (R Z7310 u75 75) u82 82) u98 98),Z3225,Z3225⟩,Z5064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z5118,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1312,Z5830,Z1312,Z1312⟩,⟨Z2189,(R Z6890 u89 89),Z2189,Z2189⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7344 u75 75) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z342,Z5264,Z342,Z342⟩,⟨(R u32 Z1532 32),Z6124,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2351 48),Z7018,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3675,(R (R (R Z7447 u77 77) u98 98) u116 116),Z3675,Z3675⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5520,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R Z6307 u77 77) u89 89),(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,⟨Z2645,(R (R Z7118 u89 89) u98 98),Z2645,Z2645⟩,⟨Z4765,(R Z7636 u89 89),Z4765,Z4765⟩⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),Z5641,(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z2016,(R Z6498 u89 89),Z2016,Z2016⟩,⟨Z3044,(R Z7208 u82 82),Z3044,Z3044⟩,⟨Z4974,(R Z7764 u98 98),Z4974,Z4974⟩⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),Z5151,(R u68 (R Z189 u67 67) 68),(R u68 (R Z189 u67 67) 68)⟩,⟨Z1376,Z5852,Z1376,Z1376⟩,⟨(R Z2237 u75 75),(R (R Z6926 u75 75) u116 116),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3394,(R (R Z7364 u75 75) u116 116),Z3394,Z3394⟩⟩,⟨⟨(R u68 Z391 68),Z5306,(R u68 Z391 68),(R u68 Z391 68)⟩,⟨(R u32 Z1573 32),(R Z6158 u122 122),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2390 112),(R Z7050 u122 122),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3828,(R (R Z7483 u77 77) u122 122),Z3828,Z3828⟩⟩,⟨⟨(R Z719 u77 77),Z5565,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨Z1821,(R Z6344 u77 77),Z1821,Z1821⟩,⟨(R u118 Z2780 118),Z7138,(R u118 Z2780 118),(R u118 Z2780 118)⟩,⟨Z4854,Z7658,Z4854,Z4854⟩⟩,⟨⟨(R u118 Z1125 118),Z5691,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R u48 Z2039 48),(R Z6544 u98 98),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3105,(R Z7247 u89 89),Z3105,Z3105⟩,⟨Z5006,(R (R Z7805 u116 116) u122 122),Z5006,Z5006⟩⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z5185,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1450 96),Z6034,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2275 112),(R Z6950 u82 82),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3465,(R Z7394 u75 75),Z3465,Z3465⟩⟩,⟨⟨Z492,Z5416,Z492,Z492⟩,⟨(R u96 Z1605 96),Z6220,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2433 112),(R (R Z7068 u77 77) u82 82),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3879,(R (R Z7514 u82 82) u89 89),Z3879,Z3879⟩⟩,⟨⟨(R Z774 u77 77),Z5597,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z6370 u82 82),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z7161 u116 116),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩,⟨Z4915,(R (R Z7690 u89 89) u98 98),Z4915,Z4915⟩⟩,⟨⟨(R u83 Z1185 83),Z5737,(R u83 Z1185 83),(R u83 Z1185 83)⟩,⟨Z2084,(R Z6592 u122 122),Z2084,Z2084⟩,⟨Z3158,(R (R (R Z7296 u75 75) u77 77) u89 89),Z3158,Z3158⟩,Z5042⟩⟩,⟨⟨⟨Z300,Z5236,Z300,Z300⟩,⟨Z1490,Z6076,Z1490,Z1490⟩,⟨Z2319,(R Z6988 u89 89),Z2319,Z2319⟩,⟨Z3579,(R Z7425 u77 77),Z3579,Z3579⟩⟩,⟨⟨(R u3 Z520 3),Z5466,(R u3 Z520 3),(R u3 Z520 3)⟩,⟨(R u96 Z1644 96),(R Z6261 u75 75),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2471 48),(R Z7087 u82 82),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z4743,(R (R Z7536 u82 82) u122 122),Z4743,Z4743⟩⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z5619,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨(R Z1972 u98 98),Z6458,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R Z7185 u75 75) u122 122),(R (R (R Z2967 u50 50) u57 57) u186 186),(R (R (R Z2967 u50 50) u57 57) u186 186)⟩,⟨Z4935,(R (R Z7712 u89 89) u116 116),Z4935,Z4935⟩⟩,⟨⟨(R u96 Z1229 96),Z5780,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2144,(R Z6644 u122 122),Z2144,Z2144⟩,⟨Z3233,(R (R (R Z7314 u75 75) u82 82) u116 116),Z3233,Z3233⟩,Z5068⟩⟩⟩,⟨⟨⟨⟨(R (R (R u3 Z113 3) u4 4) u19 19),Z5122,(R (R (R u3 Z113 3) u4 4) u19 19),(R (R (R u3 Z113 3) u4 4) u19 19)⟩,⟨Z1325,Z5836,Z1325,Z1325⟩,⟨Z2205,Z6899,Z2205,Z2205⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7349 u75 75) u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z349 u67 67),Z5269,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1546 96),(R Z6132 u98 98),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2361 48),Z7032,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3688,(R Z7453 u77 77),Z3688,Z3688⟩⟩,⟨⟨Z676,Z5540,Z676,Z676⟩,⟨Z1765,(R Z6316 u77 77),Z1765,Z1765⟩,⟨(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R Z7122 u89 89) u116 116),(R (R (R Z2649 u50 50) u51 51) u180 180),(R (R (R Z2649 u50 50) u51 51) u180 180)⟩,⟨Z4770,(R Z7642 u89 89),Z4770,Z4770⟩⟩,⟨⟨Z1082,Z5649,Z1082,Z1082⟩,⟨Z2021,(R Z6506 u89 89),Z2021,Z2021⟩,⟨(R Z3050 u115 115),(R Z7228 u98 98),(R Z3050 u115 115),(R Z3050 u115 115)⟩,⟨Z4981,(R Z7773 u122 122),Z4981,Z4981⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5160,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1409 u75 75) u89 89),Z5864,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u48 Z2243 48),(R Z6931 u75 75),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3432,(R Z7370 u75 75),Z3432,Z3432⟩⟩,⟨⟨(R (R (R Z455 u75 75) u77 77) u89 89),Z5346,(R (R (R Z455 u75 75) u77 77) u89 89),(R (R (R Z455 u75 75) u77 77) u89 89)⟩,⟨(R u32 Z1577 32),(R Z6170 u75 75),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2405 48),(R (R Z7054 u75 75) u82 82),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3832,(R Z7488 u77 77),Z3832,Z3832⟩⟩,⟨⟨Z735,Z5571,Z735,Z735⟩,⟨(R u68 Z1851 68),(R Z6348 u77 77),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2796,Z7144,Z2796,Z2796⟩,⟨Z4883,Z7663,Z4883,Z4883⟩⟩,⟨⟨(R u118 Z1141 118),Z5704,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u48 Z2048 48),(R (R Z6558 u98 98) u122 122),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3121,Z7261,Z3121,Z3121⟩,⟨Z5011,(R Z7827 u122 122),Z5011,Z5011⟩⟩⟩,⟨⟨⟨Z282,Z5195,Z282,Z282⟩,⟨(R u96 Z1458 96),(R Z6042 u77 77),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2285 112),(R Z6957 u82 82),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3514,(R (R (R Z7400 u77 77) u82 82) u89 89),Z3514,Z3514⟩⟩,⟨⟨Z499,Z5427,Z499,Z499⟩,⟨(R u32 Z1627 32),Z6230,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2437 112),(R Z7073 u77 77),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3883,(R (R Z7520 u82 82) u89 89),Z3883,Z3883⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5601,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1929,(R (R Z6380 u82 82) u116 116),Z1929,Z1929⟩,⟨Z2847,Z7169,Z2847,Z2847⟩,⟨Z4919,(R (R Z7696 u89 89) u98 98),Z4919,Z4919⟩⟩,⟨⟨(R u83 Z1191 83),Z5746,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),Z6602,(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R Z3184 u54 54),(R (R Z7300 u75 75) u77 77),(R Z3184 u54 54),(R Z3184 u54 54)⟩,Z5056⟩⟩,⟨⟨⟨Z310,Z5240,Z310,Z310⟩,⟨(R Z1514 u89 89),(R Z6092 u122 122),(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨Z2332,(R Z6992 u98 98),Z2332,Z2332⟩,⟨Z3614,(R (R (R Z7434 u77 77) u89 89) u98 98),Z3614,Z3614⟩⟩,⟨⟨Z531,Z5487,Z531,Z531⟩,⟨(R u96 Z1648 96),(R Z6280 u75 75),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2475 112),(R Z7093 u82 82),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z4748,(R (R Z7540 u82 82) u116 116),Z4748,Z4748⟩⟩,⟨⟨Z989,Z5625,Z989,Z989⟩,⟨Z1992,Z6464,Z1992,Z1992⟩,⟨Z2999,(R Z7190 u77 77),Z2999,Z2999⟩,⟨Z4957,(R Z7717 u89 89),Z4957,Z4957⟩⟩,⟨⟨(R u96 Z1238 96),Z5788,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2154,(R Z6660 u116 116),Z2154,Z2154⟩,⟨Z3248,(R (R Z7319 u75 75) u82 82),Z3248,Z3248⟩,Z5072⟩⟩⟩,⟨⟨⟨⟨(R u68 Z181 68),Z5139,(R u68 Z181 68),(R u68 Z181 68)⟩,⟨(R (R Z1354 u82 82) u89 89),Z5842,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2217,(R (R Z6917 u75 75) u77 77),Z2217,Z2217⟩,⟨Z3333,(R (R Z7353 u75 75) u98 98),Z3333,Z3333⟩⟩,⟨⟨(R Z375 u4 4),Z5292,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R u96 Z1556 96),Z6138,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2375 112),(R Z7039 u82 82),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3733,(R Z7459 u77 77),Z3733,Z3733⟩⟩,⟨⟨Z680,Z5547,Z680,Z680⟩,⟨(R u3 Z1783 3),(R Z6324 u77 77),(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u118 (R u114 Z2772 114) 118),(R Z7127 u89 89),(R u118 (R u114 Z2772 114) 118),(R u118 (R u114 Z2772 114) 118)⟩,⟨Z4775,(R (R Z7646 u98 98) u116 116),Z4775,Z4775⟩⟩,⟨⟨(R (R Z1094 u81 81) u117 117),Z5658,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z2025,(R Z6528 u89 89),Z2025,Z2025⟩,⟨Z3061,(R Z7235 u122 122),Z3061,Z3061⟩,⟨Z4985,Z7780,Z4985,Z4985⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5172,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1426 32),Z5870,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2254 48),(R (R Z6936 u77 77) u98 98),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3437,(R Z7379 u75 75),Z3437,Z3437⟩⟩,⟨⟨Z475,Z5369,Z475,Z475⟩,⟨(R u32 Z1581 32),Z6188,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2409 48),(R Z7059 u75 75),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3862,(R Z7504 u82 82),Z3862,Z3862⟩⟩,⟨⟨Z739,Z5581,Z739,Z739⟩,⟨Z1873,(R (R Z6358 u82 82) u89 89),Z1873,Z1873⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z7149 u122 122),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,⟨Z4905,Z7669,Z4905,Z4905⟩⟩,⟨⟨Z1163,Z5714,Z1163,Z1163⟩,⟨(R u112 Z2064 112),Z6572,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3135,Z7265,Z3135,Z3135⟩,Z5020⟩⟩,⟨⟨⟨Z292,Z5213,Z292,Z292⟩,⟨Z1476,(R Z6062 u98 98),Z1476,Z1476⟩,⟨Z2306,(R Z6979 u122 122),Z2306,Z2306⟩,⟨Z3533,(R (R Z7404 u77 77) u82 82),Z3533,Z3533⟩⟩,⟨⟨Z507,Z5433,Z507,Z507⟩,⟨(R u32 Z1632 32),(R Z6245 u75 75),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2460 48),(R Z7078 u77 77),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z4733,(R (R Z7524 u82 82) u98 98),Z4733,Z4733⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5606,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1948 u54 54),(R Z6398 u82 82),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R Z2866 u54 54),(R (R Z7173 u75 75) u77 77),(R Z2866 u54 54),(R Z2866 u54 54)⟩,⟨Z4923,(R (R Z7702 u89 89) u122 122),Z4923,Z4923⟩⟩,⟨⟨(R u32 Z1203 32),Z5751,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2122,Z6616,Z2122,Z2122⟩,⟨(R u118 Z3204 118),(R (R Z7305 u75 75) u77 77),(R u118 Z3204 118),(R u118 Z3204 118)⟩,Z5060⟩⟩,⟨⟨⟨Z328,Z5246,Z328,Z328⟩,⟨(R (R Z1518 u77 77) u89 89),Z6100,(R (R Z1518 u77 77) u89 89),(R (R Z1518 u77 77) u89 89)⟩,⟨Z2342,(R Z7006 u122 122),Z2342,Z2342⟩,⟨Z3618,(R (R (R Z7438 u77 77) u89 89) u116 116),Z3618,Z3618⟩⟩,⟨⟨(R Z590 u4 4),Z5497,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u96 Z1652 96),(R Z6290 u75 75),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2479 112),Z7109,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z4754,(R Z7548 u82 82),Z4754,Z4754⟩⟩,⟨⟨(R Z1015 u4 4),Z5632,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨Z1998,(R Z6481 u122 122),Z1998,Z1998⟩,⟨Z3018,(R Z7198 u77 77),Z3018,Z3018⟩,⟨Z4965,(R (R Z7738 u98 98) u122 122),Z4965,Z4965⟩⟩,⟨⟨(R u96 Z1247 96),Z5801,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2159,(R Z6692 u122 122),Z2159,Z2159⟩,⟨Z3254,(R Z7335 u75 75),Z3254,Z3254⟩,Z5102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z5114,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),Z5822,(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R (R Z2186 u98 98) u122 122),(R Z6708 u122 122),(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,⟨Z3262,(R Z7341 u75 75),Z3262,Z3262⟩⟩,⟨⟨Z336,Z5260,Z336,Z336⟩,⟨(R u32 Z1523 32),(R Z6113 u82 82),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2347 u77 77),(R Z7013 u122 122),(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3656,(R (R Z7444 u77 77) u98 98),Z3656,Z3656⟩⟩,⟨⟨Z622,Z5514,Z622,Z622⟩,⟨(R u96 Z1657 96),(R Z6304 u77 77),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2484 112),(R Z7115 u122 122),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z4761,(R (R Z7633 u89 89) u98 98),Z4761,Z4761⟩⟩,⟨⟨(R (R (R Z1063 u5 5) u17 17) u149 149),Z5637,(R (R (R Z1063 u5 5) u17 17) u149 149),(R (R (R Z1063 u5 5) u17 17) u149 149)⟩,⟨Z2010,Z6492,Z2010,Z2010⟩,⟨Z3031,(R (R Z7205 u82 82) u98 98),Z3031,Z3031⟩,⟨Z4971,(R Z7753 u98 98),Z4971,Z4971⟩⟩⟩,⟨⟨⟨(R u68 Z186 68),Z5145,(R u68 Z186 68),(R u68 Z186 68)⟩,⟨(R (R Z1359 u82 82) u122 122),Z5849,(R (R Z1359 u82 82) u122 122),(R (R Z1359 u82 82) u122 122)⟩,⟨Z2229,(R Z6923 u75 75),Z2229,Z2229⟩,⟨Z3343,(R (R Z7361 u75 75) u98 98),Z3343,Z3343⟩⟩,⟨⟨Z383,Z5303,Z383,Z383⟩,⟨(R u96 Z1561 96),Z6153,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2386 112),Z7046,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3762,(R (R Z7475 u77 77) u116 116),Z3762,Z3762⟩⟩,⟨⟨Z715,Z5562,Z715,Z715⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z6338 u77 77) u122 122),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u118 (R u114 Z2777 114) 118),(R Z7135 u98 98),(R u118 (R u114 Z2777 114) 118),(R u118 (R u114 Z2777 114) 118)⟩,⟨Z4831,Z7653,Z4831,Z4831⟩⟩,⟨⟨Z1103,Z5684,Z1103,Z1103⟩,⟨Z2030,(R Z6536 u98 98),Z2030,Z2030⟩,⟨(R (R Z3100 u116 116) u122 122),(R Z7240 u89 89),(R (R Z3100 u116 116) u122 122),(R (R Z3100 u116 116) u122 122)⟩,⟨Z5001,(R Z7794 u122 122),Z5001,Z5001⟩⟩⟩,⟨⟨⟨Z262,Z5181,Z262,Z262⟩,⟨(R u96 Z1444 96),(R Z5942 u122 122),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2269 112),(R Z6947 u82 82),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3456,(R (R Z7386 u75 75) u116 116),Z3456,Z3456⟩⟩,⟨⟨Z488,Z5410,Z488,Z488⟩,⟨(R u96 Z1602 96),Z6204,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2430 112),(R (R Z7065 u75 75) u122 122),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3876,(R Z7511 u82 82),Z3876,Z3876⟩⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z5591,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨Z1906,(R Z6366 u82 82),Z1906,Z1906⟩,⟨Z2833,(R Z7155 u122 122),Z2833,Z2833⟩,⟨Z4911,Z7687,Z4911,Z4911⟩⟩,⟨⟨Z1177,Z5731,Z1177,Z1177⟩,⟨(R u112 Z2074 112),(R Z6580 u116 116),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3155 u117 117),(R (R Z7280 u116 116) u122 122),(R Z3155 u117 117),(R Z3155 u117 117)⟩,Z5036⟩⟩,⟨⟨⟨Z297,Z5230,Z297,Z297⟩,⟨Z1485,Z6068,Z1485,Z1485⟩,⟨Z2314,(R Z6984 u89 89),Z2314,Z2314⟩,⟨Z3564,(R (R Z7410 u77 77) u82 82),Z3564,Z3564⟩⟩,⟨⟨(R u3 Z517 3),Z5455,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨(R u32 Z1639 32),(R Z6257 u75 75),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2467 48),(R (R Z7084 u82 82) u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z4738,(R Z7531 u82 82),Z4738,Z4738⟩⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z5615,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨(R u118 Z1960 118),(R Z6454 u98 98),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2959,(R Z7179 u75 75),Z2959,Z2959⟩,⟨Z4932,(R (R Z7709 u89 89) u122 122),Z4932,Z4932⟩⟩,⟨⟨(R u32 Z1218 32),Z5768,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2136,Z6628,Z2136,Z2136⟩,⟨Z3226,(R (R Z7311 u75 75) u82 82),Z3226,Z3226⟩,Z5065⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z5119,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨Z1315,Z5831,Z1315,Z1315⟩,⟨Z2200,Z6892,Z2200,Z2200⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7345 u75 75) u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z346,Z5265,Z346,Z346⟩,⟨(R u32 Z1533 32),(R Z6126 u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2352 48),Z7021,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3677,(R (R (R Z7450 u77 77) u98 98) u122 122),Z3677,Z3677⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5535,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R Z6308 u77 77) u89 89),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,⟨Z2646,(R Z7119 u89 89),Z2646,Z2646⟩,⟨Z4767,(R Z7639 u89 89),Z4767,Z4767⟩⟩,⟨⟨Z1070,Z5642,Z1070,Z1070⟩,⟨Z2018,(R Z6500 u89 89),Z2018,Z2018⟩,⟨(R (R Z3046 u115 115) u121 121),(R Z7211 u82 82),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩,⟨Z4977,(R Z7765 u98 98),Z4977,Z4977⟩⟩⟩,⟨⟨⟨(R u68 (R Z190 u67 67) 68),Z5156,(R u68 (R Z190 u67 67) 68),(R u68 (R Z190 u67 67) 68)⟩,⟨(R Z1385 u19 19),Z5859,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨(R Z2238 u75 75),(R Z6928 u75 75),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3395,(R Z7366 u75 75),Z3395,Z3395⟩⟩,⟨⟨(R u68 Z392 68),Z5309,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨(R u32 Z1574 32),(R Z6160 u122 122),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2402 48),Z7051,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3829,(R Z7485 u77 77),Z3829,Z3829⟩⟩,⟨⟨(R Z720 u77 77),Z5566,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R Z1840 u4 4),(R Z6345 u77 77),(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R Z7139 u116 116),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,⟨Z4857,Z7659,Z4857,Z4857⟩⟩,⟨⟨(R u118 Z1130 118),Z5692,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R u48 Z2041 48),(R (R Z6548 u98 98) u116 116),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3108,(R Z7248 u98 98),Z3108,Z3108⟩,⟨Z5007,Z7813,Z5007,Z5007⟩⟩⟩,⟨⟨⟨Z275,Z5186,Z275,Z275⟩,⟨(R u96 Z1452 96),(R Z6037 u75 75),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2279 112),(R Z6952 u82 82),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3509,(R (R Z7395 u75 75) u122 122),Z3509,Z3509⟩⟩,⟨⟨Z495,Z5417,Z495,Z495⟩,⟨(R u96 Z1606 96),(R Z6221 u122 122),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2434 112),(R Z7070 u77 77),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3880,(R (R Z7515 u82 82) u89 89),Z3880,Z3880⟩⟩,⟨⟨(R Z775 u75 75),Z5598,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z6372 u82 82),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R Z2838 u115 115),(R Z7162 u116 116),(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z4916,(R (R Z7693 u89 89) u98 98),Z4916,Z4916⟩⟩,⟨⟨(R u83 Z1186 83),Z5743,(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),Z6596,(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨Z3164,(R (R (R Z7297 u75 75) u77 77) u98 98),Z3164,Z3164⟩,Z5045⟩⟩,⟨⟨⟨(R u3 Z305 3),Z5237,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨Z1501,(R Z6080 u116 116),Z1501,Z1501⟩,⟨Z2326,(R (R Z6989 u89 89) u122 122),Z2326,Z2326⟩,⟨Z3591,(R (R Z7428 u77 77) u116 116),Z3591,Z3591⟩⟩,⟨⟨Z522,Z5474,Z522,Z522⟩,⟨(R u96 Z1645 96),(R Z6264 u75 75),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2472 112),(R Z7088 u82 82),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z4744,(R Z7537 u82 82),Z4744,Z4744⟩⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z5620,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨Z1977,Z6460,Z1977,Z1977⟩,⟨(R (R (R Z2968 u50 50) u57 57) u186 186),(R Z7186 u75 75),(R (R (R Z2968 u50 50) u57 57) u186 186),(R (R (R Z2968 u50 50) u57 57) u186 186)⟩,⟨Z4936,(R Z7714 u89 89),Z4936,Z4936⟩⟩,⟨⟨(R u96 Z1232 96),Z5785,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2145,Z6648,Z2145,Z2145⟩,⟨Z3234,(R (R Z7316 u75 75) u82 82),Z3234,Z3234⟩,Z5069⟩⟩⟩,⟨⟨⟨⟨(R u68 Z178 68),Z5126,(R u68 Z178 68),(R u68 Z178 68)⟩,⟨Z1327,Z5837,Z1327,Z1327⟩,⟨Z2209,Z6900,Z2209,Z2209⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R (R Z7350 u75 75) u89 89) u122 122),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z351 u67 67),Z5272,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1547 96),Z6133,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2362 48),Z7033,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3708,(R Z7454 u77 77),Z3708,Z3708⟩⟩,⟨⟨Z677,Z5541,Z677,Z677⟩,⟨Z1770,(R Z6318 u77 77),Z1770,Z1770⟩,⟨(R (R (R Z2650 u50 50) u51 51) u180 180),(R Z7124 u89 89),(R (R (R Z2650 u50 50) u51 51) u180 180),(R (R (R Z2650 u50 50) u51 51) u180 180)⟩,⟨Z4771,(R Z7643 u98 98),Z4771,Z4771⟩⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z5651,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z2022,(R Z6508 u89 89),Z2022,Z2022⟩,⟨(R (R Z3051 u115 115) u121 121),Z7229,(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩,⟨Z4982,Z7774,Z4982,Z4982⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5163,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u32 Z1414 32),Z5865,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2247 48),(R (R Z6932 u77 77) u82 82),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3433,(R Z7373 u75 75),Z3433,Z3433⟩⟩,⟨⟨Z459,Z5362,Z459,Z459⟩,⟨(R u32 Z1578 32),(R Z6174 u77 77),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2406 48),(R Z7056 u75 75),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3859,(R (R Z7501 u82 82) u89 89),Z3859,Z3859⟩⟩,⟨⟨Z736,Z5575,Z736,Z736⟩,⟨(R u68 Z1853 68),(R Z6353 u82 82),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2797,Z7145,Z2797,Z2797⟩,⟨Z4900,(R Z7664 u122 122),Z4900,Z4900⟩⟩,⟨⟨(R Z1142 u82 82),Z5706,(R Z1142 u82 82),(R Z1142 u82 82)⟩,⟨(R u48 Z2050 48),(R (R Z6560 u98 98) u122 122),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),(R Z7262 u122 122),(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩,⟨Z5014,Z7829,Z5014,Z5014⟩⟩⟩,⟨⟨⟨Z283,Z5203,Z283,Z283⟩,⟨Z1463,(R Z6046 u82 82),Z1463,Z1463⟩,⟨(R u112 Z2286 112),(R Z6971 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3528,(R (R (R Z7401 u77 77) u82 82) u98 98),Z3528,Z3528⟩⟩,⟨⟨Z500,Z5429,Z500,Z500⟩,⟨(R u32 Z1628 32),(R (R Z6234 u75 75) u77 77),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2456 48),(R Z7074 u77 77),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3884,(R (R Z7521 u82 82) u89 89),Z3884,Z3884⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5602,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1931,(R Z6388 u82 82),Z1931,Z1931⟩,⟨(R Z2861 u54 54),(R Z7170 u122 122),(R Z2861 u54 54),(R Z2861 u54 54)⟩,⟨Z4920,(R Z7697 u89 89),Z4920,Z4920⟩⟩,⟨⟨(R u83 Z1192 83),Z5748,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨Z2110,Z6604,Z2110,Z2110⟩,⟨(R u118 Z3192 118),(R (R (R Z7301 u75 75) u77 77) u116 116),(R u118 Z3192 118),(R u118 Z3192 118)⟩,Z5057⟩⟩,⟨⟨⟨(R u3 Z318 3),Z5241,(R u3 Z318 3),(R u3 Z318 3)⟩,⟨(R (R Z1515 u77 77) u89 89),Z6096,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨Z2333,(R Z6999 u98 98),Z2333,Z2333⟩,⟨Z3615,(R (R Z7435 u77 77) u89 89),Z3615,Z3615⟩⟩,⟨⟨(R u3 Z532 3),Z5488,(R u3 Z532 3),(R u3 Z532 3)⟩,⟨(R u96 Z1649 96),(R (R Z6282 u75 75) u122 122),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2476 112),(R Z7094 u82 82),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z4749,(R (R Z7543 u82 82) u122 122),Z4749,Z4749⟩⟩,⟨⟨Z1002,Z5626,Z1002,Z1002⟩,⟨Z1993,Z6468,Z1993,Z1993⟩,⟨Z3005,(R (R Z7191 u77 77) u89 89),Z3005,Z3005⟩,⟨Z4959,(R (R Z7727 u89 89) u122 122),Z4959,Z4959⟩⟩,⟨⟨(R u96 Z1241 96),Z5791,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2156,(R (R Z6664 u116 116) u122 122),Z2156,Z2156⟩,⟨Z3249,(R (R Z7332 u75 75) u89 89),Z3249,Z3249⟩,Z5091⟩⟩⟩,⟨⟨⟨⟨(R u68 Z182 68),Z5140,(R u68 Z182 68),(R u68 Z182 68)⟩,⟨(R (R (R Z1355 u82 82) u89 89) u122 122),Z5843,(R (R (R Z1355 u82 82) u89 89) u122 122),(R (R (R Z1355 u82 82) u89 89) u122 122)⟩,⟨Z2218,(R (R Z6918 u75 75) u82 82),Z2218,Z2218⟩,⟨Z3335,(R (R Z7354 u75 75) u98 98),Z3335,Z3335⟩⟩,⟨⟨Z377,Z5296,Z377,Z377⟩,⟨(R u96 Z1557 96),Z6140,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2376 112),(R Z7042 u89 89),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3758,(R Z7460 u77 77),Z3758,Z3758⟩⟩,⟨⟨Z694,Z5550,Z694,Z694⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R Z6326 u77 77) u116 116),(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨(R u118 (R u114 Z2773 114) 118),(R Z7128 u98 98),(R u118 (R u114 Z2773 114) 118),(R u118 (R u114 Z2773 114) 118)⟩,⟨Z4777,(R (R Z7649 u98 98) u122 122),Z4777,Z4777⟩⟩,⟨⟨Z1095,Z5661,Z1095,Z1095⟩,⟨Z2026,(R Z6530 u89 89),Z2026,Z2026⟩,⟨Z3075,Z7236,Z3075,Z3075⟩,⟨Z4988,Z7781,Z4988,Z4988⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5173,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u32 Z1430 32),Z5871,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2255 48),(R Z6937 u77 77),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3439,(R (R Z7380 u75 75) u122 122),Z3439,Z3439⟩⟩,⟨⟨Z478,Z5370,Z478,Z478⟩,⟨(R u32 Z1582 32),(R Z6193 u98 98),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2410 48),(R Z7060 u75 75),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3863,(R Z7505 u82 82),Z3863,Z3863⟩⟩,⟨⟨Z740,Z5583,Z740,Z740⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R Z6360 u82 82) u89 89),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),Z7150,(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,⟨Z4906,(R Z7670 u122 122),Z4906,Z4906⟩⟩,⟨⟨Z1164,Z5716,Z1164,Z1164⟩,⟨(R u112 Z2065 112),Z6573,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3141,(R Z7269 u122 122),Z3141,Z3141⟩,Z5022⟩⟩,⟨⟨⟨Z293,Z5215,Z293,Z293⟩,⟨Z1480,(R Z6064 u98 98),Z1480,Z1480⟩,⟨Z2308,Z6980,Z2308,Z2308⟩,⟨Z3534,(R (R (R Z7405 u77 77) u82 82) u116 116),Z3534,Z3534⟩⟩,⟨⟨Z508,Z5436,Z508,Z508⟩,⟨(R u32 Z1633 32),(R Z6248 u75 75),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2461 48),(R (R Z7079 u77 77) u122 122),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z4734,(R (R Z7527 u82 82) u98 98),Z4734,Z4734⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5607,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1950 u54 54),(R Z6400 u82 82),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 Z2869 118),(R (R Z7174 u75 75) u82 82),(R u118 Z2869 118),(R u118 Z2869 118)⟩,⟨Z4924,(R Z7703 u89 89),Z4924,Z4924⟩⟩,⟨⟨(R u32 Z1209 32),Z5752,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z6617 u122 122),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R Z3207 u122 122),(R (R Z7306 u75 75) u77 77),(R Z3207 u122 122),(R Z3207 u122 122)⟩,Z5061⟩⟩,⟨⟨⟨Z329,Z5247,Z329,Z329⟩,⟨Z1519,Z6101,Z1519,Z1519⟩,⟨(R Z2343 u77 77),Z7007,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3619,(R (R Z7440 u77 77) u89 89),Z3619,Z3619⟩⟩,⟨⟨(R Z591 u4 4),Z5505,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R u96 Z1653 96),(R Z6292 u75 75),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2480 112),Z7110,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z4755,(R (R Z7549 u82 82) u122 122),Z4755,Z4755⟩⟩,⟨⟨(R u83 (R u68 Z1021 68) 83),Z5633,(R u83 (R u68 Z1021 68) 83),(R u83 (R u68 Z1021 68) 83)⟩,⟨Z2002,(R Z6482 u122 122),Z2002,Z2002⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R Z7199 u77 77) u122 122),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩,⟨Z4966,(R Z7740 u98 98),Z4966,Z4966⟩⟩,⟨⟨Z1255,Z5813,Z1255,Z1255⟩,⟨Z2162,Z6696,Z2162,Z2162⟩,⟨Z3255,(R Z7336 u75 75),Z3255,Z3255⟩,Z5104⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24736 ok24736)
