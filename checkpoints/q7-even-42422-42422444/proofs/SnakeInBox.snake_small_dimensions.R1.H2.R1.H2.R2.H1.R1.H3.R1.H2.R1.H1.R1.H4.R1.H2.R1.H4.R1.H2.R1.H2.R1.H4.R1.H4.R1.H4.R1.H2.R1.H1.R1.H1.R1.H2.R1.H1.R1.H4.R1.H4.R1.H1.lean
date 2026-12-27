import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s35206 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3473719) (lf 909824986230341682) (lf 286731)) (node (lf 11879702673) (lf 9297870665461944008728) (lf 11879702673) (lf 11879702673)) (node (lf 114912858300559) (lf 7896134300734210031662) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980517093) (lf 7748308127873434304524) (lf 16980517093) (lf 16980517093))) (node (node (lf 3288473613) (lf 3309923) (lf 3288473613) (lf 3288473613)) (node (lf 135802505322675) (lf 7600842270470639566876) (lf 135802505322675) (lf 135802505322675)) (node (lf 65426780905495) (lf 7822347338732888768584) (lf 65426780905495) (lf 65426780905495)) (node (lf 1675405039931916340) (lf 747675608167006222) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 1286173) (lf 783713199668355102) (lf 1286173) (lf 1286173)) (node (lf 16980091067) (lf 6862972508620426952734) (lf 16980091067) (lf 16980091067)) (node (lf 8191345281055680184474) (lf 1098966829160628236) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 139105067163867) (lf 8781451902290172985366) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 15503646887) (lf 9297870661063897497616) (lf 15503646887) (lf 15503646887)) (node (lf 179226167279687) (lf 7896026211044618059816) (lf 179226167279687) (lf 179226167279687)) (node (lf 2105561) (lf 2105414) (lf 2105561) (lf 2105561)) (node (lf 3211529) (lf 1107975676206039076) (lf 3211529) (lf 3211529)))) (node (node (node (lf 5033271307) (lf 3260741) (lf 945866977925742662) (lf 5033271307)) (node (lf 102266796671155) (lf 8043618169236979400728) (lf 102266796671155) (lf 102266796671155)) (node (lf 5436448841) (lf 9372080992216517935150) (lf 5436448841) (lf 5436448841)) (node (lf 62129856929871) (lf 9076545758776975998988) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14228553880) (lf 3539313) (lf 14228553880) (lf 14228553880)) (node (lf 3825639465) (lf 7527109337371195686940) (lf 3825639465) (lf 3825639465)) (node (lf 8120901719) (lf 9298239987019668127816) (lf 8120901719) (lf 8120901719)) (node (lf 69827109511223) (lf 801718803695550478) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 86441664369572614550765582) (lf 1080959575597105187) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8523341871) (lf 8043618172535514284062) (lf 8523341871) (lf 8523341871)) (node (lf 14832853149) (lf 1157559254183215118) (lf 14832853149) (lf 14832853149)) (node (lf 16980599029) (lf 9224110711864247484442) (lf 16980599029) (lf 16980599029))) (node (node (lf 828759099802173604) (lf 7822203192758487072784) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1663051) (lf 9371846801737359360040) (lf 1663051) (lf 1663051)) (node (lf 16443547813) (lf 16510099574) (lf 16443547813) (lf 16443547813)) (node (lf 3293463) (lf 137450094542886) (lf 3293463) (lf 3293463)))) (node (node (node (lf 95118293082253) (lf 3490125) (lf 9002956974950468698186) (lf 95118293082253)) (node (lf 12685058227) (lf 9372026936926361485336) (lf 12685058227) (lf 12685058227)) (node (lf 1728595) (lf 7822347328837284118582) (lf 1728595) (lf 1728595)) (node (lf 140203907735727) (lf 945832893065248780) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 118209782161559) (lf 3195259) (lf 118209782161559) (lf 118209782161559)) (node (lf 9150418326558640242840) (lf 7896134290838605381660) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 14564270233) (lf 9371927887421373104206) (lf 14564270233) (lf 14564270233)) (node (lf 1144050661371723958) (lf 9224281842053018107918) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 270353) (lf 1117009263874179107) (lf 270353) (lf 270353)) (node (lf 499769) (lf 8043708244528061857822) (lf 499769) (lf 499769)) (node (lf 6375989279) (lf 909815645750247450) (lf 6375989279) (lf 6375989279)) (node (lf 140204578693311) (lf 801725400765317146) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 846773498580074636) (lf 9371846788543219826704) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 129207314784459) (lf 8855419032465845207080) (lf 129207314784459) (lf 129207314784459)) (node (lf 136905372803303) (lf 141303216980038) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490079) (lf 130853829984306) (lf 3490079) (lf 3490079)))) (node (node (node (lf 43433863667727) (lf 3424599) (lf 43433863667727) (lf 43433863667727)) (node (lf 30239992635415) (lf 9150296715071022415900) (lf 30239992635415) (lf 30239992635415)) (node (lf 12544308438262711230546) (lf 9372080996614564446262) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 13577380161131920359472) (lf 6051225688587089690638) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 50031738724379) (lf 3473791) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126004373065261234) (lf 9372026939125384740892) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 121510733439179) (lf 9372081028500401651824) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445854497302812229816) (lf 738672806958759958) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 125906229502117) (lf 6420169578360718196752) (lf 125906229502117) (lf 125906229502117)) (node (lf 1515681) (lf 9371927861033094037534) (lf 1515681) (lf 1515681)) (node (lf 761945) (lf 17248337958) (lf 761945) (lf 761945)) (node (lf 3195139) (lf 91270471270436) (lf 3195139) (lf 3195139))) (node (node (lf 1071961176731410598) (lf 6420169582758764707864) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 13758980237) (lf 7600878309163263246382) (lf 13758980237) (lf 13758980237)) (node (lf 9150666052578913616040) (lf 1157560359734657128) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3457325) (lf 137452510462026) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1368215) (lf 3506491) (lf 7748542335944778924082) (lf 1368215)) (node (lf 16174686381) (lf 8855193843688383250456) (lf 16174686381) (lf 16174686381)) (node (lf 131405532717199) (lf 9371873826633658515502) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980418765) (lf 6125012663782550487052) (lf 16980418765) (lf 16980418765))) (node (node (lf 114908697059469) (lf 3260777) (lf 114908697059469) (lf 114908697059469)) (node (lf 135802505322663) (lf 9297942725255005323292) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415255) (lf 9298086864632337252424) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905641205973) (lf 8781397854696597929998) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10478164998020239958028) (lf 963857187447529502) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 12684992669) (lf 9297942726354516951070) (lf 12684992669) (lf 12684992669)) (node (lf 6241869901) (lf 9529729038) (lf 6241869901) (lf 6241869901)) (node (lf 1144052860663447770) (lf 1098960780235685910) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 2751782949) (lf 7600815242275805528080) (lf 2751782949) (lf 2751782949)) (node (lf 5973286983) (lf 9371765736944066543656) (lf 5973286983) (lf 5973286983)) (node (lf 9445732885817342951584) (lf 17248632906) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3244301) (lf 8560235096289913225252) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1155085) (lf 3211591) (lf 1108000964973576262) (lf 1155085)) (node (lf 1482805) (lf 8855337958876459368472) (lf 1482805) (lf 1482805)) (node (lf 5436416017) (lf 9371864822732938641460) (lf 5436416017) (lf 5436416017)) (node (lf 62129856700463) (lf 111060070252556) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 30238650343447) (lf 3342709) (lf 30238650343447) (lf 30238650343447)) (node (lf 8120639529) (lf 9297996768450533867548) (lf 8120639529) (lf 8120639529)) (node (lf 5973385241) (lf 9372081006510169096264) (lf 5973385241) (lf 5973385241)) (node (lf 1684412239320891446) (lf 9076599803072016171022) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 105014032031887) (lf 927841584031383587) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819325087) (lf 9371783745845017919518) (lf 12819325087) (lf 12819325087)) (node (lf 16980353229) (lf 10066599958) (lf 16980353229) (lf 16980353229)) (node (lf 2089087) (lf 8781397861293667696666) (lf 2089087) (lf 2089087))) (node (node (lf 1044936280432255142) (lf 7822239221555506102288) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 58829979623499) (lf 8855364989270316662824) (lf 58829979623499) (lf 58829979623499)) (node (lf 16577847527) (lf 17249026170) (lf 16577847527) (lf 16577847527)) (node (lf 3490073) (lf 1071947978161831974) (lf 3490073) (lf 3490073)))) (node (node (node (lf 94568470151309) (lf 3162451) (lf 9076870052035007725642) (lf 94568470151309)) (node (lf 16443154611) (lf 6346391615862070296604) (lf 16443154611) (lf 16443154611)) (node (lf 185823237144659) (lf 9371873831031705026614) (lf 185823237144659) (lf 185823237144659)) (node (lf 140203773452495) (lf 8560199054298754662412) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14429905047) (lf 3342715) (lf 14429905047) (lf 14429905047)) (node (lf 34638576115739) (lf 7896161312436369653788) (lf 34638576115739) (lf 34638576115739)) (node (lf 67626206978123) (lf 8855401042256591503444) (lf 67626206978123) (lf 67626206978123)) (node (lf 2039929) (lf 9076743918260092289038) (lf 2039929) (lf 2039929))) (node (node (lf 1319057) (lf 1135043453861691427) (lf 1319057) (lf 1319057)) (node (lf 401441) (lf 9371873817837565493278) (lf 401441) (lf 401441)) (node (lf 17114587355) (lf 1157516374705487908) (lf 17114587355) (lf 17114587355)) (node (lf 9445881518900173848766) (lf 1044919782925189146) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 34637770711055) (lf 7822347307946563190800) (lf 34637770711055) (lf 34637770711055)) (node (lf 128657491853515) (lf 9372062974519473537064) (lf 128657491853515) (lf 128657491853515)) (node (lf 128108608430249) (lf 137449758998598) (lf 128108608430249) (lf 128108608430249)) (node (lf 3260709) (lf 13556596806) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9961593105864873598986) (lf 3318163) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 65425170161703) (lf 6862945485923151052828) (lf 65425170161703) (lf 65425170161703)) (node (lf 16443449557) (lf 9298059835337991585850) (lf 16443449557) (lf 16443449557)) (node (lf 132507192074417) (lf 8559982882616152113166) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 50031738707979) (lf 711647908310794256) (lf 50031738707979) (lf 50031738707979)) (node (lf 4094124077) (lf 6715371534432717832222) (lf 4094124077) (lf 4094124077)) (node (lf 138003542139035) (lf 141302814277665) (lf 138003542139035) (lf 138003542139035)) (node (lf 69827377979499) (lf 91269531746326) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 125356406571173) (lf 7895909104260166680592) (lf 125356406571173) (lf 125356406571173)) (node (lf 2105505) (lf 9372080983420424912926) (lf 2105505) (lf 2105505)) (node (lf 663585) (lf 1044926383820439590) (lf 663585) (lf 663585)) (node (lf 3260675) (lf 111061680865316) (lf 3260675) (lf 3260675))) (node (node (lf 3288719405) (lf 7895909108658213191704) (lf 3288719405) (lf 3288719405)) (node (lf 1695823) (lf 9297978763947629002798) (lf 1695823) (lf 1695823)) (node (lf 8255266891) (lf 1157560360539963508) (lf 8255266891) (lf 8255266891)) (node (lf 3162419) (lf 135254024044626) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 4899282961) (lf 3440961) (lf 8781596032871411892274) (lf 4899282961)) (node (lf 1466419) (lf 7600842268271616311320) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297806) (lf 9371900848231422787630) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1135039063198040268) (lf 90169349013516) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 936845490254913678) (lf 3285391) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 9076653869361651925142) (lf 7379517370382741323804) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568621101266) (lf 9150539933640156676168) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 134705544077493) (lf 9530032142) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 8117414157133615939724) (lf 783718697226534947) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4228341815) (lf 7600878300367170224158) (lf 4228341815) (lf 4228341815)) (node (lf 8389369941) (lf 801729253887852558) (lf 8389369941) (lf 8389369941)) (node (lf 1144052309766652090) (lf 9076743922658138800150) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 7046766631) (lf 9150341744470226436112) (lf 7046766631) (lf 7046766631)) (node (lf 729161) (lf 9150422822457658785832) (lf 729161) (lf 729161)) (node (lf 1925349) (lf 17248698450) (lf 1925349) (lf 1925349)) (node (lf 3244303) (lf 97867675353126) (lf 3244303) (lf 3244303)))) (node (node (node (lf 42334217674763) (lf 3342663) (lf 1108013059601662022) (lf 42334217674763)) (node (lf 64325524299813) (lf 7896134288639582126104) (lf 64325524299813) (lf 64325524299813)) (node (lf 16174948559) (lf 9371783759039157452854) (lf 16174948559) (lf 16174948559)) (node (lf 69826438094895) (lf 134149814779916) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1252030385236410391) (lf 3309943) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12416639129) (lf 7896107269240841109532) (lf 12416639129) (lf 12416639129)) (node (lf 14564384981) (lf 9372026965513663807564) (lf 14564384981) (lf 14564384981)) (node (lf 140204444672183) (lf 1071934784022298638) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 8191075032088930599054) (lf 927851479636181027) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114325175) (lf 8043681222930297585694) (lf 17114325175) (lf 17114325175)) (node (lf 6376087639) (lf 88520752939030) (lf 6376087639) (lf 6376087639)) (node (lf 115457138711704186634616894) (lf 10335338522) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 11068316686594672459788) (lf 8043618164838932889616) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 50033081278475) (lf 7896161319033439420456) (lf 50033081278475) (lf 50033081278475)) (node (lf 1908841) (lf 1107983375673507890) (lf 1908841) (lf 1908841)) (node (lf 3375389) (lf 8560199068592405823526) (lf 3375389) (lf 3375389)))) (node (node (node (lf 918828892453732493) (lf 3293523) (lf 9224480049914646020200) (lf 918828892453732493)) (node (lf 12685058213) (lf 6862900449926877265948) (lf 12685058213) (lf 12685058213)) (node (lf 119861130461395) (lf 9371900852629469298742) (lf 119861130461395) (lf 119861130461395)) (node (lf 9372026984762366017710) (lf 9002956940865608237068) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10330573028833030774806) (lf 3441021) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 103916399648923) (lf 8855401011470265925660) (lf 103916399648923) (lf 103916399648923)) (node (lf 67626072694859) (lf 9372081013107238862932) (lf 67626072694859) (lf 67626072694859)) (node (lf 113643749955258445950812216) (lf 9003083042754686468110) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1351717) (lf 6420151563962208682000) (lf 1351717) (lf 1351717)) (node (lf 1564849) (lf 9298113863140357341214) (lf 1564849) (lf 1564849)) (node (lf 14967038111) (lf 17248321572) (lf 14967038111) (lf 14967038111)) (node (lf 1056889) (lf 1125984577425817626) (lf 1056889) (lf 1056889))) (node (node (lf 11142328850567662002190) (lf 8855391997673941401616) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 6241755211) (lf 8043618180232095678508) (lf 6241755211) (lf 6241755211)) (node (lf 136905372803241) (lf 1157555959674814538) (lf 136905372803241) (lf 136905372803241)) (node (lf 3211559) (lf 16375513158) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11745353871) (lf 3473761) (lf 11745353871) (lf 11745353871)) (node (lf 93696104730989123407757334) (lf 7895963154052764991516) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106587207) (lf 8043708259921224646714) (lf 48934106587207) (lf 48934106587207)) (node (lf 9445818464106941382832) (lf 90169483231246) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 120407194837147) (lf 900799095143424016) (lf 120407194837147) (lf 120407194837147)) (node (lf 4094074909) (lf 7822176178857304195102) (lf 4094074909) (lf 4094074909)) (node (lf 138003676356811) (lf 747674506507853836) (lf 138003676356811) (lf 138003676356811)) (node (lf 68727731871803) (lf 111060741341206) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 1324087979945549858) (lf 6198817656675055681552) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 178126521466952) (lf 7895990182247599030312) (lf 178126521466952) (lf 178126521466952)) (node (lf 1827025) (lf 1157560355305472038) (lf 1827025) (lf 1827025)) (node (lf 3326211) (lf 134151425392676) (lf 3326211) (lf 3326211))) (node (node (lf 3288703017) (lf 6420178589958019465240) (lf 3288703017) (lf 3288703017)) (node (lf 43435743043599) (lf 7600959373956556062766) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846282987) (lf 6124958620587021942796) (lf 16846282987) (lf 16846282987)) (node (lf 3309875) (lf 135255500439656) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 145140367032336) (lf 3547567) (lf 9224416969833048768562) (lf 145140367032336)) (node (lf 1378133375302656034) (lf 7379517368183718068248) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 5436465229) (lf 9371909855430677545006) (lf 5436465229) (lf 5436465229)) (node (lf 1135035764260307116) (lf 7453232280287582666764) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 14295670937) (lf 3441009) (lf 14295670937) (lf 14295670937)) (node (lf 3825655861) (lf 8855256896282189807644) (lf 3825655861) (lf 3825655861)) (node (lf 1108007568553951382) (lf 9150548940839411433544) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1117027413064843444) (lf 130851414065166) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 52228882915351) (lf 819750793317302307) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228309039) (lf 9371765731446508404766) (lf 4228309039) (lf 4228309039)) (node (lf 8389369885) (lf 909815644944941070) (lf 8389369885) (lf 8389369885)) (node (lf 14020102025499227619388) (lf 738675005982015514) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 128104447402149) (lf 7895981161854204739600) (lf 128104447402149) (lf 128104447402149)) (node (lf 15570960585) (lf 8043681228427855724584) (lf 15570960585) (lf 15570960585)) (node (lf 16443580645) (lf 17248927854) (lf 16443580645) (lf 16443580645)) (node (lf 3490065) (lf 127554489745446) (lf 3490065) (lf 3490065)))) (node (node (node (lf 42334217805837) (lf 3293515) (lf 1126034055449444422) (lf 42334217805837)) (node (lf 11363716799950966136868) (lf 7896161310237346398232) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14027432081) (lf 9150485880549023481910) (lf 14027432081) (lf 14027432081)) (node (lf 140203907735783) (lf 7453286323483111211020) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671562903) (lf 3449251) (lf 10671562903) (lf 10671562903)) (node (lf 16711622837) (lf 9371846795140289593372) (lf 16711622837) (lf 16711622837)) (node (lf 14564368585) (lf 8855401038958056620110) (lf 14564368585) (lf 14564368585)) (node (lf 140204310323415) (lf 8560199055398266290190) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1318945) (lf 1080977167783411747) (lf 1318945) (lf 1318945)) (node (lf 516157) (lf 9371846796239801221150) (lf 516157) (lf 516157)) (node (lf 6376054863) (lf 1107974029086474262) (lf 6376054863) (lf 6376054863)) (node (lf 140204578889951) (lf 130852219371546) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 103915460010125) (lf 8043681215233716191248) (lf 103915460010125) (lf 103915460010125)) (node (lf 12175328513094859710474) (lf 8855401018067335692328) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 66527500509225) (lf 115459526115398) (lf 66527500509225) (lf 66527500509225)) (node (lf 3490077) (lf 11945951282) (lf 3490077) (lf 3490077)))) (node (node (node (lf 43432789811215) (lf 3424597) (lf 43432789811215) (lf 43432789811215)) (node (lf 1499191) (lf 7822131141761518780444) (lf 1499191) (lf 1499191)) (node (lf 14631485651) (lf 9150666024534118629430) (lf 14631485651) (lf 14631485651)) (node (lf 9372022478413690945710) (lf 82472901722126) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1269787) (lf 3359103) (lf 1269787) (lf 1269787)) (node (lf 138001528610995) (lf 9150566931048665137180) (lf 138001528610995) (lf 138001528610995)) (node (lf 104576584825608357357961290) (lf 9372081014206750490710) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 136905775554777) (lf 84672461881366) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1315079681179164706) (lf 7895891089861657165840) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 1548465) (lf 9371909846634584522782) (lf 1548465) (lf 1548465)) (node (lf 778333) (lf 1157559255659610148) (lf 778333) (lf 778333)) (node (lf 2105593) (lf 9076870025646728658970) (lf 2105593) (lf 2105593))) (node (node (lf 131404458746023) (lf 9298239956233342550032) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027432139) (lf 7896161321232462676012) (lf 14027432139) (lf 14027432139)) (node (lf 9150666052579048063144) (lf 1157560358258262098) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3326247) (lf 127556905664586) (lf 3326247) (lf 3326247)))) (node (node (node (lf 927837191354318991) (lf 3162467) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 135802102669491) (lf 6862963500321660567580) (lf 135802102669491) (lf 135802102669491)) (node (lf 52232641470487) (lf 9298140900131284402234) (lf 52232641470487) (lf 52232641470487)) (node (lf 66528305913909) (lf 8560027918612425900046) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 119857371906203) (lf 1116971880478433296) (lf 119857371906203) (lf 119857371906203)) (node (lf 8389107741) (lf 9150341752166807830558) (lf 8389107741) (lf 8389107741)) (node (lf 120410684874907) (lf 88520081850380) (lf 120410684874907) (lf 120410684874907)) (node (lf 13946306041455445753914) (lf 134150485868566) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 12282306727) (lf 7526983229984559317008) (lf 12282306727) (lf 12282306727)) (node (lf 47834058006599) (lf 9297942731852075089960) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810641) (lf 17248436274) (lf 1810641) (lf 1810641)) (node (lf 3482023) (lf 7748434241857140441124) (lf 3482023) (lf 3482023))) (node (node (lf 7583703081) (lf 7822131139562495524888) (lf 7583703081) (lf 7583703081)) (node (lf 61029271330831) (lf 9298059828740921819182) (lf 61029271330831) (lf 61029271330831)) (node (lf 16175161517) (lf 6124994649384040972300) (lf 16175161517) (lf 16175161517)) (node (lf 3424565) (lf 137454926381166) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 17314365450) (lf 3522871) (lf 1044932977064722482) (lf 17314365450)) (node (lf 16174686383) (lf 9371657641756916432920) (lf 16174686383) (lf 16174686383)) (node (lf 131405666967695) (lf 8855364992568851546158) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980517069) (lf 8559964867118130970636) (lf 16980517069) (lf 16980517069))) (node (node (lf 5436219409) (lf 3342691) (lf 5436219409) (lf 5436219409)) (node (lf 100617327796375) (lf 7822203199355556839452) (lf 100617327796375) (lf 100617327796375)) (node (lf 103367511432038939215052822) (lf 7896134315027861192776) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1675407238955171892) (lf 7453232281387094294542) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 51129237069837) (lf 819741997224189982) (lf 51129237069837) (lf 51129237069837)) (node (lf 12685058221) (lf 7379481342685233922078) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956933029675162) (lf 1157559254048997388) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067032763) (lf 945838390623387670) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1035927981531660455) (lf 6346436645261274316816) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 179226167328839) (lf 8855256902879259574312) (lf 179226167328839) (lf 179226167328839)) (node (lf 1777825) (lf 13556596769) (lf 1777825) (lf 1777825)) (node (lf 3293449) (lf 7748542328248197529636) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1812062219) (lf 3293509) (lf 1044946171204288582) (lf 1812062219)) (node (lf 12215287987) (lf 7600959361861928157208) (lf 12215287987) (lf 12215287987)) (node (lf 7583965261) (lf 9371765743541136310324) (lf 7583965261) (lf 7583965261)) (node (lf 62129856929839) (lf 9224119711366920847372) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14228553884) (lf 3178869) (lf 14228553884) (lf 14228553884)) (node (lf 3825639449) (lf 8043618171436002656284) (lf 3825639449) (lf 3825639449)) (node (lf 5973401625) (lf 9372026963314640552008) (lf 5973401625) (lf 5973401625)) (node (lf 66528440148023) (lf 7453286324582622838798) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 87421577519247) (lf 1144009971319816227) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341855) (lf 8855274911780210950174) (lf 8523341855) (lf 8523341855)) (node (lf 14832804045) (lf 1107963582316724238) (lf 14832804045) (lf 14832804045)) (node (lf 16980549853) (lf 91269800181786) (lf 16980549853) (lf 16980549853))) (node (node (lf 8560118009301034123428) (lf 7895990169053459496976) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 50033081294923) (lf 9371864816135868874792) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040927463) (lf 17248993398) (lf 16040927463) (lf 16040927463)) (node (lf 3326231) (lf 909818389160575014) (lf 3326231) (lf 3326231)))) (node (node (node (lf 112710479126669) (lf 3539277) (lf 9076743951245441122378) (lf 112710479126669)) (node (lf 134702859460787) (lf 9372062965723380514840) (lf 134702859460787) (lf 134702859460787)) (node (lf 50033618231379) (lf 7896134305132256542774) (lf 50033618231379) (lf 50033618231379)) (node (lf 132507191861423) (lf 1044912086343794700) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 12282224791) (lf 3219847) (lf 12282224791) (lf 12282224791)) (node (lf 1531963) (lf 8043708243428550230044) (lf 1531963) (lf 1531963)) (node (lf 16711884953) (lf 9150666037728258162766) (lf 16711884953) (lf 16711884953)) (node (lf 1144050661371592886) (lf 8560235084195285319694) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 1319071) (lf 1117010363385823267) (lf 1319071) (lf 1319071)) (node (lf 1056829) (lf 8855364983772758523934) (lf 1056829) (lf 1056829)) (node (lf 8523603999) (lf 1157552657918656538) (lf 8523603999) (lf 8523603999)) (node (lf 140204310388959) (lf 8560090975604278968346) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1433647) (lf 7600977371862391160848) (lf 1433647) (lf 1433647)) (node (lf 129207314800843) (lf 9150666016837537234984) (lf 129207314800843) (lf 129207314800843)) (node (lf 132506789404841) (lf 141303619682374) (lf 132506789404841) (lf 132506789404841)) (node (lf 3522847) (lf 134152364916786) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9961448981879765196810) (lf 3359067) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 65424633258023) (lf 9297870667660967264284) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564368595) (lf 8043681238323460374586) (lf 14564368595) (lf 14564368595)) (node (lf 16175194345) (lf 84671925010446) (lf 16175194345) (lf 16175194345))) (node (node (lf 32437673615371) (lf 3506559) (lf 32437673615371) (lf 32437673615371)) (node (lf 9224227824150620029082) (lf 9372062967922403770396) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003542139091) (lf 9372081032898448162936) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445854497302006923448) (lf 7453223278585886048278) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 98967590600869) (lf 6862891436130552741904) (lf 98967590600869) (lf 98967590600869)) (node (lf 2105529) (lf 9298239963929923944478) (lf 2105529) (lf 2105529)) (node (lf 761937) (lf 1157522971909570598) (lf 761937) (lf 761937)) (node (lf 3219847) (lf 7748380198661611896868) (lf 3219847) (lf 3219847))) (node (node (lf 1071961176731410574) (lf 6715317487938654404632) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027432077) (lf 7822239238048180518958) (lf 14027432077) (lf 14027432077)) (node (lf 1925227) (lf 1157562558757945448) (lf 1925227) (lf 1925227)) (node (lf 3522861) (lf 127557442535506) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 11141300366) (lf 3350935) (lf 8781560004074392862770) (lf 11141300366)) (node (lf 11879653521) (lf 9297915701458217795608) (lf 11879653521) (lf 11879653521)) (node (lf 1071978771065200842) (lf 7896161322331974303790) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 16980418733) (lf 84671790792716) (lf 16980418733) (lf 16980418733))) (node (node (lf 792721505079378060) (lf 3309929) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 135802505322647) (lf 6862999529118679597084) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804653068499) (lf 9371873840927309676616) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905641205941) (lf 9002758783581515202574) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10537361549) (lf 1080950779503992862) (lf 10537361549) (lf 10537361549)) (node (lf 16980091053) (lf 8043591150937750011934) (lf 16980091053) (lf 16980091053)) (node (lf 8389369947) (lf 10805690382) (lf 8389369947) (lf 8389369947)) (node (lf 1144052860663447738) (lf 8781559988681230073878) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 57727112241189) (lf 7895963147455695224848) (lf 57727112241189) (lf 57727112241189)) (node (lf 7047028807) (lf 7379535391378320605224) (lf 7047028807) (lf 7047028807)) (node (lf 876579) (lf 14093533217) (lf 876579) (lf 876579)) (node (lf 3293453) (lf 9076743930354720194596) (lf 3293453) (lf 3293453)))) (node (node (node (lf 15944059559947) (lf 3227975) (lf 1126015363751493702) (lf 15944059559947)) (node (lf 33538661834789) (lf 9298059816646293913624) (lf 33538661834789) (lf 33538661834789)) (node (lf 7583965201) (lf 9371909858729212428340) (lf 7583965201) (lf 7583965201)) (node (lf 69826438324303) (lf 115458116829196) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 47830836387863) (lf 3211639) (lf 47830836387863) (lf 47830836387863)) (node (lf 8120639513) (lf 9371783744745506291740) (lf 8120639513) (lf 8120639513)) (node (lf 8120901705) (lf 9371873843126332932172) (lf 8120901705) (lf 8120901705)) (node (lf 1684415537855774774) (lf 909805195021041678) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 122606218076303) (lf 1116992771199516707) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325179) (lf 7600959365160463040542) (lf 17114325179) (lf 17114325179)) (node (lf 14832738461) (lf 10805755926) (lf 14832738461) (lf 14832738461)) (node (lf 69827243729007) (lf 9076545766473557393434) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1044936280432255140) (lf 7896026197850478526480) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 50032947060747) (lf 9150512894450206359592) (lf 50032947060747) (lf 50032947060747)) (node (lf 16040911015) (lf 909824992068845618) (lf 16040911015) (lf 16040911015)) (node (lf 3195163) (lf 1098969576328708134) (lf 3195163) (lf 3195163)))) (node (node (node (lf 112160656195725) (lf 3195219) (lf 9224444009022999085138) (lf 112160656195725)) (node (lf 12416622757) (lf 6420178592157042720796) (lf 12416622757) (lf 12416622757)) (node (lf 185823505580115) (lf 7896161326730020814902) (lf 185823505580115) (lf 185823505580115)) (node (lf 140203773452463) (lf 9002920912068589207564) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 963870386419859607) (lf 3375485) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 67624193450011) (lf 8043735265026314502172) (lf 67624193450011) (lf 67624193450011)) (node (lf 52232909905995) (lf 9298122900026426048596) (lf 52232909905995) (lf 52232909905995)) (node (lf 66528440393833) (lf 8781695092272004923406) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 303139) (lf 1144050653250650147) (lf 303139) (lf 303139)) (node (lf 96718788214909369626001440) (lf 7896161313535881281566) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967070879) (lf 11006148641) (lf 14967070879) (lf 14967070879)) (node (lf 2105473) (lf 1071941381092065306) (lf 2105473) (lf 2105473))) (node (node (lf 61026049777679) (lf 7896134284241535614992) (lf 61026049777679) (lf 61026049777679)) (node (lf 128657491869899) (lf 9372080988917983051816) (lf 128657491869899) (lf 128657491869899)) (node (lf 136904835899561) (lf 141304022384710) (lf 136904835899561) (lf 136904835899561)) (node (lf 3309861) (lf 14093533254) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10671497359) (lf 3375457) (lf 10671497359) (lf 10671497359)) (node (lf 65424633159703) (lf 7379454319987958022172) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443482325) (lf 9371846811632964010042) (lf 16443482325) (lf 16443482325)) (node (lf 16175145169) (lf 8781343811501069385742) (lf 16175145169) (lf 16175145169))) (node (node (lf 10404368998033204142090) (lf 756683904920084496) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4094124061) (lf 6862945487022662680606) (lf 4094124061) (lf 4094124061)) (node (lf 122610245066955) (lf 141303619682337) (lf 122610245066955) (lf 122610245066955)) (node (lf 69827377979483) (lf 7748380190965030502422) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1368103) (lf 8043483056850111528976) (lf 1368103) (lf 1368103)) (node (lf 9445588753034933305504) (lf 6715398561528040243240) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 106390194915959185433296928) (lf 1157552658723962918) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3285391) (lf 115459727441956) (lf 3285391) (lf 3285391))) (node (node (lf 3288719401) (lf 8043483061248158040088) (lf 3288719401) (lf 3288719401)) (node (lf 44535523139599) (lf 9371765740242601426990) (lf 44535523139599) (lf 44535523139599)) (node (lf 1958123) (lf 1157562559563251828) (lf 1958123) (lf 1958123)) (node (lf 3195187) (lf 137453047332946) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 4899282969) (lf 3473729) (lf 9224317890641246437426) (lf 4899282969)) (node (lf 32439284441139) (lf 7822203197156533583896) (lf 32439284441139) (lf 32439284441139)) (node (lf 1071978771065200782) (lf 8855401021365870575662) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 1135039063198040236) (lf 91268860657676) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 936845490254913676) (lf 3342703) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 9076626847213796245654) (lf 7822239228152575868956) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999917878962176150) (lf 9298113886230101524552) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1135043461982748884) (lf 111060204470286) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1302559) (lf 963862685005709347) (lf 1302559) (lf 1302559)) (node (lf 4228341807) (lf 7822239229252087496734) (lf 4228341807) (lf 4228341807)) (node (lf 6241820701) (lf 88520216068110) (lf 6241820701) (lf 6241820701)) (node (lf 2072701) (lf 9076843001849941131286) (lf 2072701) (lf 2072701))) (node (node (lf 7046766629) (lf 9297915697060171284496) (lf 7046766629) (lf 7046766629)) (node (lf 860233) (lf 7600959370658021179432) (lf 860233) (lf 860233)) (node (lf 1925351) (lf 15570575464) (lf 1925351) (lf 1925351)) (node (lf 3408145) (lf 11140644902) (lf 3408145) (lf 3408145)))) (node (node (node (lf 24740957921293) (lf 3162443) (lf 1099009158747635782) (lf 24740957921293)) (node (lf 11363464596172608782372) (lf 8855364980474223640600) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14027448465) (lf 7822320307239519846454) (lf 14027448465) (lf 14027448465)) (node (lf 13503584177088541573198) (lf 135249326424076) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 1252047977422454807) (lf 3342711) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 16711622839) (lf 8043681221830785957916) (lf 16711622839) (lf 16711622839)) (node (lf 14564384969) (lf 9372062994310682837068) (lf 14564384969) (lf 14564384969)) (node (lf 136905775440087) (lf 1098956382189174798) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 8191210140627843104918) (lf 963880277192015907) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819226783) (lf 8855337962174994251806) (lf 12819226783) (lf 12819226783)) (node (lf 6376087631) (lf 141297311072278) (lf 6376087631) (lf 6376087631)) (node (lf 115457138711704186097745982) (lf 111061009776666) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 97318390243469) (lf 7600959357463881646096) (lf 97318390243469) (lf 97318390243469)) (node (lf 58829174300683) (lf 8855392010868080934952) (lf 58829174300683) (lf 58829174300683)) (node (lf 66528037642313) (lf 1157560356110778418) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391773) (lf 8781559997477323096102) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1171471) (lf 3342675) (lf 9224480056511715786868) (lf 1171471)) (node (lf 16443220149) (lf 7379409283991684235292) (lf 16443220149) (lf 16443220149)) (node (lf 119861130461395) (lf 8855401025763917086774) (lf 119861130461395) (lf 119861130461395)) (node (lf 8855513644349823500462) (lf 9076743917160580661260) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12416393367) (lf 3473789) (lf 12416393367) (lf 12416393367)) (node (lf 138001394393267) (lf 9298122869240100470812) (lf 138001394393267) (lf 138001394393267)) (node (lf 50033349713947) (lf 9150666042126304673878) (lf 50033349713947) (lf 50033349713947)) (node (lf 113643749955258445145505848) (lf 9076870019049658892302) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 29140078370853) (lf 7379382255796850196496) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564833) (lf 8043744273325080887326) (lf 1564833) (lf 1564833)) (node (lf 17114587343) (lf 90170758578212) (lf 17114587343) (lf 17114587343)) (node (lf 1056881) (lf 9224281848650087874586) (lf 1056881) (lf 1056881))) (node (node (lf 97318524477583) (lf 9298113855443775946768) (lf 97318524477583) (lf 97318524477583)) (node (lf 5167996941) (lf 7896107278036934131756) (lf 5167996941) (lf 5167996941)) (node (lf 132506789159081) (lf 1157559258209747018) (lf 132506789159081) (lf 132506789159081)) (node (lf 3227943) (lf 16509747270) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13892837519) (lf 3490145) (lf 13892837519) (lf 13892837519)) (node (lf 93696104730988573316399126) (lf 8043537106642709839900) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48934106587159) (lf 8043735281518988918842) (lf 48934106587159) (lf 48934106587159)) (node (lf 2007157) (lf 738668408912248846) (lf 2007157) (lf 2007157))) (node (node (lf 120409073885339) (lf 927820693310300176) (lf 120409073885339) (lf 120409073885339)) (node (lf 8389107765) (lf 7895963155152276619294) (lf 8389107765) (lf 8389107765)) (node (lf 122610245001371) (lf 747686058225090572) (lf 122610245001371) (lf 122610245001371)) (node (lf 69827243630651) (lf 115458787917846) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 1324087980348203042) (lf 6346391609265000529936) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 21743894600) (lf 8043564134837543878696) (lf 21743894600) (lf 21743894600)) (node (lf 2105567) (lf 1157562554328760358) (lf 2105567) (lf 2105567)) (node (lf 3350935) (lf 135250937036836) (lf 3350935) (lf 3350935))) (node (node (lf 3288702993) (lf 6862900447727854010392) (lf 3288702993) (lf 3288702993)) (node (lf 52232104534031) (lf 7822320302841473335342) (lf 52232104534031) (lf 52232104534031)) (node (lf 16040943819) (lf 78074720927756) (lf 16040943819) (lf 16040943819)) (node (lf 3326259) (lf 137454523727976) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 145140367032344) (lf 3178821) (lf 9003083062545895768114) (lf 145140367032344)) (node (lf 1378133375436873762) (lf 7600878297068635340824) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 5436465225) (lf 9150666020136072118318) (lf 5436465225) (lf 5436465225)) (node (lf 1135039062795190444) (lf 7748380185467472363532) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 14295670941) (lf 3457393) (lf 14295670941) (lf 14295670941)) (node (lf 3825655849) (lf 9297978754052024352796) (lf 3825655849) (lf 3825655849)) (node (lf 1777753) (lf 9298122893429356281928) (lf 1777753) (lf 1777753)) (node (lf 1135041811574325428) (lf 134149948997646) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 52231030431771) (lf 900815587817930787) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228309023) (lf 7379535385880762466334) (lf 4228309023) (lf 4228309023)) (node (lf 14832853205) (lf 909805198712061966) (lf 14832853205) (lf 14832853205)) (node (lf 114852675792889672658288700) (lf 7453223280784909303834) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 128104984289447) (lf 7379481334988652527632) (lf 128104984289447) (lf 128104984289447)) (node (lf 15571026121) (lf 8855337967672552390696) (lf 15571026121) (lf 15571026121)) (node (lf 15638241445) (lf 16375513121) (lf 15638241445) (lf 15638241445)) (node (lf 3162391) (lf 130853024677926) (lf 3162391) (lf 3162391)))) (node (node (node (lf 9887797112474236461066) (lf 3342667) (lf 1126035154961088582) (lf 9887797112474236461066)) (node (lf 101716973740197) (lf 9371900836136794882072) (lf 101716973740197) (lf 101716973740197)) (node (lf 16174948553) (lf 9298059833138968330294) (lf 16174948553) (lf 16174948553)) (node (lf 132507192058063) (lf 7748434228663000907788) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 118208171548823) (lf 3506553) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416524441) (lf 8043699236229295472668) (lf 12416524441) (lf 12416524441)) (node (lf 16711885013) (lf 9150548944137946316878) (lf 16711885013) (lf 16711885013)) (node (lf 140204310323383) (lf 8781559984283183562766) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 270367) (lf 1117005965339246627) (lf 270367) (lf 270367)) (node (lf 516153) (lf 7600977379558972555294) (lf 516153) (lf 516153)) (node (lf 8523604055) (lf 1157560354231730198) (lf 8523604055) (lf 8523604055)) (node (lf 140204578889919) (lf 134150754304026) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 12684992677) (lf 8855337954478412857360) (lf 12684992677) (lf 12684992677)) (node (lf 12175328519691929477130) (lf 9150548923247225389096) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 1621361844068098088) (lf 141301337702470) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3522845) (lf 111062620389426) (lf 3522845) (lf 3522845)))) (node (node (node (lf 43433863553039) (lf 3473749) (lf 43433863553039) (lf 43433863553039)) (node (lf 31339772796967) (lf 7895918118056491204636) (lf 31339772796967) (lf 31339772796967)) (node (lf 1744981) (lf 9298239977124063477814) (lf 1744981) (lf 1744981)) (node (lf 1974385) (lf 8559964868217642598414) (lf 1974385) (lf 1974385))) (node (node (lf 32437673631771) (lf 3383707) (lf 32437673631771) (lf 32437673631771)) (node (lf 138001528610971) (lf 9298140883638609985564) (lf 138001528610971) (lf 138001528610971)) (node (lf 104575551798932480008470554) (lf 9372063002007264231514) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 136905641238745) (lf 9224065673668950442006) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1315079681447600162) (lf 9297843639466133225488) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 1548449) (lf 8855419026968287068190) (lf 1548449) (lf 1548449)) (node (lf 778329) (lf 1157562554194542628) (lf 778329) (lf 778329)) (node (lf 2105585) (lf 9224443978236673507354) (lf 2105585) (lf 2105585))) (node (node (lf 131403384938639) (lf 9372026932528314974224) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082829) (lf 9372062976718496792620) (lf 114912724082829) (lf 114912724082829)) (node (lf 8855486620552901755048) (lf 1157555961688080488) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3375405) (lf 130855440597066) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1187857) (lf 3195235) (lf 1187857) (lf 1187857)) (node (lf 135802102669479) (lf 8043555121041219354652) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426781003847) (lf 9371927876426256826426) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727329169461) (lf 8781388847497343172622) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 981886983952629915) (lf 711652306357305368) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685107381) (lf 9297915704756752678942) (lf 12685107381) (lf 12685107381)) (node (lf 138003407855771) (lf 945832893064945676) (lf 138003407855771) (lf 138003407855771)) (node (lf 13946297033705294348346) (lf 135249997512726) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 127005875314855) (lf 7822131135164449013776) (lf 127005875314855) (lf 127005875314855)) (node (lf 1468220762757857351) (lf 9371729708147047514152) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 2105565) (lf 573473) (lf 2105565) (lf 2105565)) (node (lf 3514795) (lf 909817289648947236) (lf 3514795) (lf 3514795))) (node (node (lf 7583703057) (lf 7895918115857467949080) (lf 7583703057) (lf 7583703057)) (node (lf 100949364644900102929465358) (lf 9371846805035894243374) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980467917) (lf 82472767504396) (lf 16980467917) (lf 16980467917)) (node (lf 3506485) (lf 135256305746036) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 1237135) (lf 3391803) (lf 1071954575231598642) (lf 1237135)) (node (lf 11879686313) (lf 6715371531134182948888) (lf 11879686313) (lf 11879686313)) (node (lf 131406606491851) (lf 9150512897748741242926) (lf 131406606491851) (lf 131406606491851)) (node (lf 16980517037) (lf 9002686724887965515788) (lf 16980517037) (lf 16980517037))) (node (node (lf 82209907429036952849072140) (lf 3178857) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 135801968418983) (lf 7895990175650529263644) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804250415315) (lf 8855365006862502707272) (lf 135804250415315) (lf 135804250415315)) (node (lf 139104933028053) (lf 7748380186566983991310) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 10478164998020239958042) (lf 900806791724818462) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 12685058205) (lf 7600842271570151194654) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956933029609626) (lf 725164211931660302) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140204578660539) (lf 1044917583901933590) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1384489) (lf 6420223621556246741008) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 9150404808059149271080) (lf 1646665) (lf 1646665)) (node (lf 2105553) (lf 13557309514) (lf 2105553) (lf 2105553)) (node (lf 3326217) (lf 8560199067492894195748) (lf 3326217) (lf 3326217)))) (node (node (node (lf 5033287691) (lf 3342661) (lf 1098989367538040902) (lf 5033287691)) (node (lf 12483723443) (lf 7822320290746845429784) (lf 12483723443) (lf 12483723443)) (node (lf 5436448785) (lf 8043618184630142189620) (lf 5436448785) (lf 5436448785)) (node (lf 69826572574799) (lf 97865930522636) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 116560313417880) (lf 3277173) (lf 116560313417880) (lf 116560313417880)) (node (lf 8120639541) (lf 8855274910680699322396) (lf 8120639541) (lf 8120639541)) (node (lf 5973385289) (lf 9298276015816687157320) (lf 5973385289) (lf 5973385289)) (node (lf 69826975031351) (lf 8781451897892126474254) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 105014032031895) (lf 963869282075574307) (lf 105014032031895) (lf 105014032031895)) (node (lf 12819325111) (lf 9150422816960100646942) (lf 12819325111) (lf 12819325111)) (node (lf 16980353237) (lf 747686058896179222) (lf 16980353237) (lf 16980353237)) (node (lf 16980549821) (lf 747682205236772890) (lf 16980549821) (lf 16980549821))) (node (node (lf 1044931881915957412) (lf 9297942718657935556624) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 58829174317131) (lf 7822347321140702724136) (lf 58829174317131) (lf 58829174317131)) (node (lf 16577798375) (lf 16778535034) (lf 16577798375) (lf 16577798375)) (node (lf 3408153) (lf 945847186716409894) (lf 3408153) (lf 3408153)))) (node (node (node (lf 112711552868493) (lf 3359055) (lf 9224317903835385970762) (lf 112711552868493)) (node (lf 12148170917) (lf 9372080980121890029592) (lf 12148170917) (lf 12148170917)) (node (lf 1522266157846528083) (lf 8855364996966898057270) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 140203773485263) (lf 1098955282677547020) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14429708439) (lf 3244411) (lf 14429708439) (lf 14429708439)) (node (lf 33539064487963) (lf 8855364982673246896156) (lf 33539064487963) (lf 33539064487963)) (node (lf 9150562459341049888920) (lf 9372062995410194464846) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1117028512710705334) (lf 8781596013080202592270) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1319069) (lf 1135039055815114787) (lf 1319069) (lf 1319069)) (node (lf 466993) (lf 9150512888952648220702) (lf 466993) (lf 466993)) (node (lf 14967070935) (lf 1157562553523453978) (lf 14967070935) (lf 14967070935)) (node (lf 9445881521099733975230) (lf 9076599809669085937690) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 26941189316623) (lf 7896125277042280857616) (lf 26941189316623) (lf 26941189316623)) (node (lf 119860593524939) (lf 9298239969427482083368) (lf 119860593524939) (lf 119860593524939)) (node (lf 136904835915977) (lf 135250735710278) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178789) (lf 135251876560946) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9961593097067841052682) (lf 3391835) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 65424633258007) (lf 9371657643955939688476) (lf 65424633258007) (lf 65424633258007)) (node (lf 14832804051) (lf 8855337977568157040698) (lf 14832804051) (lf 14832804051)) (node (lf 16175194321) (lf 693632412638461966) (lf 16175194321) (lf 16175194321))) (node (node (lf 50029859659787) (lf 3539327) (lf 50029859659787) (lf 50029859659787)) (node (lf 1126004373065261210) (lf 9372080982320913285148) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 138003542139083) (lf 88520082333708) (lf 138003542139083) (lf 138003542139083)) (node (lf 9445854496202495295672) (lf 7748371183765775745046) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 125355869667493) (lf 7379400270195359711248) (lf 125355869667493) (lf 125355869667493)) (node (lf 1450145) (lf 9372026940224896368670) (lf 1450145) (lf 1450145)) (node (lf 729169) (lf 91270270205990) (lf 729169) (lf 729169)) (node (lf 3227907) (lf 97867541135396) (lf 3227907) (lf 3227907))) (node (node (lf 8781505959783715618958) (lf 6862891440528599253016) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832738445) (lf 7896026214343152943150) (lf 14832738445) (lf 14832738445)) (node (lf 8255299691) (lf 1157559260625666158) (lf 8255299691) (lf 8255299691)) (node (lf 3359023) (lf 130855977467986) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 2751668241) (lf 3375425) (lf 9002920932959310135346) (lf 2751668241)) (node (lf 16174686377) (lf 9371702677753190219800) (lf 16174686377) (lf 16174686377)) (node (lf 999913480378728590) (lf 8855392014166615818286) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 15369609389) (lf 6567734521552385032204) (lf 15369609389) (lf 15369609389))) (node (node (lf 936836693155233932) (lf 3342697) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 7010591510958326464662) (lf 8043591149838238384156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122609976631447) (lf 7896161336625625464904) (lf 122609976631447) (lf 122609976631447)) (node (lf 136905641074869) (lf 9076545759876487626766) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12684861581) (lf 1116979577059827742) (lf 12684861581) (lf 12684861581)) (node (lf 16980091037) (lf 6863008537417445982238) (lf 16980091037) (lf 16980091037)) (node (lf 6241869853) (lf 9530515470) (lf 6241869853) (lf 6241869853)) (node (lf 1144052860663316666) (lf 9224281846451064619030) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 57727649128487) (lf 8043537100045640073232) (lf 57727649128487) (lf 57727649128487)) (node (lf 598087) (lf 8043618178033072422952) (lf 598087) (lf 598087)) (node (lf 23757406242) (lf 14094180434) (lf 23757406242) (lf 23757406242)) (node (lf 3326221) (lf 9224317882944665042980) (lf 3326221) (lf 3326221)))) (node (node (node (lf 24740152582155) (lf 3260743) (lf 1071984262045827142) (lf 24740152582155)) (node (lf 64324987412517) (lf 9371846792941266337816) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027448525) (lf 9372062981116543303732) (lf 14027448525) (lf 14027448525)) (node (lf 69826438324271) (lf 127552744914956) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 47832447000599) (lf 3252619) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639157) (lf 7600959364060951412764) (lf 12416639157) (lf 12416639157)) (node (lf 5973286937) (lf 9371900864724097204300) (lf 5973286937) (lf 5973286937)) (node (lf 140204444672231) (lf 945833992576876558) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 122608365592731) (lf 1144014369366392867) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819292335) (lf 7822320294045380313118) (lf 12819292335) (lf 12819292335)) (node (lf 16980353181) (lf 17248206870) (lf 16980353181) (lf 16980353181)) (node (lf 69826975227999) (lf 9224119719063502241818) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1417261) (lf 9297978747454954586128) (lf 1417261) (lf 1417261)) (node (lf 58829040082955) (lf 9298086847040151207976) (lf 58829040082955) (lf 58829040082955)) (node (lf 16577781927) (lf 1157540564901183538) (lf 16577781927) (lf 16577781927)) (node (lf 3244315) (lf 1125991174495584294) (lf 3244315) (lf 3244315)))) (node (node (node (lf 112161729937549) (lf 3227987) (lf 9224480037820018114642) (lf 112161729937549)) (node (lf 134702591025317) (lf 6641539521041959993372) (lf 134702591025317) (lf 134702591025317)) (node (lf 185823505596499) (lf 8855392018564662329398) (lf 185823505596499) (lf 185823505596499)) (node (lf 140203773255855) (lf 9224281840953506480140) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1253401) (lf 3391869) (lf 1253401) (lf 1253401)) (node (lf 67623924949019) (lf 8855392004271011168284) (lf 67623924949019) (lf 67623924949019)) (node (lf 67626341195851) (lf 9371909876321398472788) (lf 67626341195851) (lf 67626341195851)) (node (lf 66528440295481) (lf 9003056021156922195982) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 319523) (lf 5756068777307456864272) (lf 319523) (lf 319523)) (node (lf 1564861) (lf 8043735266125826129950) (lf 1564861) (lf 1564861)) (node (lf 14967038159) (lf 11007172644) (lf 14967038159) (lf 14967038159)) (node (lf 1056895) (lf 1098962979258941466) (lf 1056895) (lf 1056895))) (node (node (lf 11142112670088899641358) (lf 9150512881256066826256) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1679437) (lf 7895990184446622285868) (lf 1679437) (lf 1679437)) (node (lf 128108474212521) (lf 1044946175029739594) (lf 128108474212521) (lf 128108474212521)) (node (lf 3326245) (lf 15570108486) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11745239183) (lf 3408225) (lf 11745239183) (lf 11745239183)) (node (lf 93694038668630720082395158) (lf 7600815248872875294748) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098999269854716114) (lf 8043699252721969889338) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 16175145137) (lf 9002704740385986658318) (lf 16175145137) (lf 16175145137))) (node (node (lf 10404369013426501148682) (lf 783705503086960656) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 8389107771) (lf 7379454321087469649950) (lf 8389107771) (lf 8389107771)) (node (lf 138003676356819) (lf 134151224172660) (lf 138003676356819) (lf 138003676356819)) (node (lf 69827377979451) (lf 97866601611286) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 30239724216359) (lf 8855139796094808195088) (lf 30239724216359) (lf 30239724216359)) (node (lf 5704884297) (lf 7379481348182792060968) (lf 5704884297) (lf 5704884297)) (node (lf 1827037) (lf 1157555957258895398) (lf 1827037) (lf 1827037)) (node (lf 3293443) (lf 127554355527716) (lf 3293443) (lf 3293443))) (node (node (lf 3288719377) (lf 9371648634557661675544) (lf 3288719377) (lf 3288719377)) (node (lf 44535523106831) (lf 7600896323561772761134) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056427) (lf 1126035157578367094) (lf 2056427) (lf 2056427)) (node (lf 3227955) (lf 130857453863016) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 145138219417616) (lf 3506497) (lf 8781695112063214223410) (lf 145138219417616)) (node (lf 11289668611578937106466) (lf 7895990173451506008088) (lf 11289668611578937106466) (lf 11289668611578937106466)) (node (lf 1071978770998050958) (lf 9150548926545760272430) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1080992568731861164) (lf 6567788564747913576460) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 12147990681) (lf 3375473) (lf 12147990681) (lf 12147990681)) (node (lf 9076653869361651826838) (lf 7896026204447548293148) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108004270019068054) (lf 9371900862525073948744) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1135043461982748852) (lf 115458251046926) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 17044242358287) (lf 1116985074618007587) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228341791) (lf 8043600158137004769310) (lf 4228341791) (lf 4228341791)) (node (lf 8389369933) (lf 141296774201358) (lf 8389369933) (lf 8389369933)) (node (lf 68727731888189) (lf 9224443976037650251798) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 97318121824421) (lf 6420241635954756255760) (lf 97318121824421) (lf 97318121824421)) (node (lf 127557846040777) (lf 7822320299542938452008) (lf 127557846040777) (lf 127557846040777)) (node (lf 15705358564) (lf 17248878696) (lf 15705358564) (lf 15705358564)) (node (lf 3440913) (lf 111061815083046) (lf 3440913) (lf 3440913)))) (node (node (node (lf 42333143965709) (lf 3195211) (lf 1108016358136594502) (lf 42333143965709)) (node (lf 11363716799950966136882) (lf 9298086838244058185752) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 14027432137) (lf 7896107283534492270646) (lf 14027432137) (lf 14027432137)) (node (lf 13503521126143666798638) (lf 137448349712396) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1252047979033067543) (lf 3408249) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12416622761) (lf 8855337961075482624028) (lf 12416622761) (lf 12416622761)) (node (lf 16711885015) (lf 9372081008709192351820) (lf 16711885015) (lf 16711885015)) (node (lf 136905775440055) (lf 1107963581578133518) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 8191210140627843104910) (lf 1117002666804314147) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325167) (lf 9150485867354883948574) (lf 17114325167) (lf 17114325167)) (node (lf 8523604059) (lf 1157540563022135318) (lf 8523604059) (lf 8523604059)) (node (lf 115457138711701987074490430) (lf 115459056353306) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 11879686309) (lf 7822320286348798918672) (lf 11879686309) (lf 11879686309)) (node (lf 58829979607051) (lf 9298113868637915480104) (lf 58829979607051) (lf 58829979607051)) (node (lf 66528037642281) (lf 1157562555134066738) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440925) (lf 9002920926362240368678) (lf 3440925) (lf 3440925)))) (node (node (node (lf 43431850270731) (lf 3375445) (lf 43431850270731) (lf 43431850270731)) (node (lf 16443154597) (lf 7526983236581629083676) (lf 16443154597) (lf 16443154597)) (node (lf 14363033811) (lf 9150548930943806783542) (lf 14363033811) (lf 14363033811)) (node (lf 9372026984762365821102) (lf 9076870017950147264524) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14563877015) (lf 3506557) (lf 14563877015) (lf 14563877015)) (node (lf 138001394393243) (lf 9371909845535072895004) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626072694811) (lf 9298239994716249522262) (lf 67626072694811) (lf 67626072694811)) (node (lf 113643749955257345633878072) (lf 9224443971639603740686) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10773132750418941878306) (lf 7600743184681767469072) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 2105535) (lf 8855401012569777553438) (lf 2105535) (lf 2105535)) (node (lf 14966972575) (lf 1044925284308811812) (lf 14966972575) (lf 14966972575)) (node (lf 2105599) (lf 8781596019677272358938) (lf 2105599) (lf 2105599))) (node (node (lf 131403519221927) (lf 9371900831738748370960) (lf 131403519221927) (lf 131403519221927)) (node (lf 6241755149) (lf 9150485875051465343020) (lf 6241755149) (lf 6241755149)) (node (lf 136904835670185) (lf 1157552661676752978) (lf 136904835670185) (lf 136904835670185)) (node (lf 3260711) (lf 16778215494) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13892968591) (lf 3514795) (lf 13892968591) (lf 13892968591)) (node (lf 101717107957927) (lf 9297915703657241051164) (lf 101717107957927) (lf 101717107957927)) (node (lf 65426915254343) (lf 8855419042361449857082) (lf 65426915254343) (lf 65426915254343)) (node (lf 68727597867093) (lf 7453223274187839537166) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 120409073901723) (lf 963849490866135056) (lf 120409073901723) (lf 120409073901723)) (node (lf 4094009373) (lf 8043537107742221467678) (lf 4094009373) (lf 4094009373)) (node (lf 138003676356763) (lf 747674512614801420) (lf 138003676356763) (lf 138003676356763)) (node (lf 69827243499579) (lf 127553416003606) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 100617059377319) (lf 6862900443329807499280) (lf 100617059377319) (lf 100617059377319)) (node (lf 21743960136) (lf 8855220874082240544808) (lf 21743960136) (lf 21743960136)) (node (lf 1826977) (lf 11946696754) (lf 1826977) (lf 1826977)) (node (lf 3416479) (lf 137449960325156) (lf 3416479) (lf 3416479))) (node (node (lf 7583703085) (lf 7379409281792660979736) (lf 7583703085) (lf 7583703085)) (node (lf 61028197556239) (lf 8855337970971087274030) (lf 61028197556239) (lf 61028197556239)) (node (lf 16846250187) (lf 8559928838321111941132) (lf 16846250187) (lf 16846250187)) (node (lf 3375413) (lf 134156391448686) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1006739467) (lf 3195205) (lf 9076870038840868192306) (lf 1006739467)) (node (lf 102816619602099) (lf 9297978751853001097240) (lf 102816619602099) (lf 102816619602099)) (node (lf 7583965263) (lf 9298239972726016966702) (lf 7583965263) (lf 7583965263)) (node (lf 1957999) (lf 8781397853597086302220) (lf 1957999) (lf 1957999))) (node (node (lf 12080873624) (lf 3482023) (lf 12080873624) (lf 12080873624)) (node (lf 3825655833) (lf 9371765730346996776988) (lf 3825655833) (lf 3825655833)) (node (lf 5973401685) (lf 9371909869724328706120) (lf 5973401685) (lf 5973401685)) (node (lf 2023543) (lf 135249460641806) (lf 2023543) (lf 2023543))) (node (node (lf 86441664369572614550798358) (lf 927837185984806947) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8523341879) (lf 7527109338470707314718) (lf 8523341879) (lf 8523341879)) (node (lf 14832853197) (lf 1044923633766301710) (lf 14832853197) (lf 14832853197)) (node (lf 14020102025499227422780) (lf 7748371185964799000602) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 128104984289445) (lf 7527055287578597376016) (lf 128104984289445) (lf 128104984289445)) (node (lf 127557846040777) (lf 9150485872852442087464) (lf 127557846040777) (lf 127557846040777)) (node (lf 2007269) (lf 16375881844) (lf 2007269) (lf 2007269)) (node (lf 3211543) (lf 134151559610406) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9887797121270329483274) (lf 3391821) (lf 8560235117180634153034) (lf 9887797121270329483274)) (node (lf 12416622771) (lf 9371909843336049639448) (lf 12416622771) (lf 12416622771)) (node (lf 14027399313) (lf 9371846809433940754486) (lf 14027399313) (lf 14027399313)) (node (lf 132507192058031) (lf 8560090967907697573900) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12282175639) (lf 3539321) (lf 12282175639) (lf 12282175639)) (node (lf 16711622825) (lf 9371864809538799108124) (lf 16711622825) (lf 16711622825)) (node (lf 14564368537) (lf 9298122896727891165262) (lf 14564368537) (lf 14564368537)) (node (lf 135805189939383) (lf 9002920913168100835342) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 270365) (lf 1144027563506122787) (lf 270365) (lf 270365)) (node (lf 516145) (lf 8043699237328807100446) (lf 516145) (lf 516145)) (node (lf 6376054815) (lf 10805788698) (lf 6376054815) (lf 6376054815)) (node (lf 140204578824415) (lf 135250265948186) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 11611185293) (lf 9150485859658302554128) (lf 11611185293) (lf 11611185293)) (node (lf 12175328519692063694858) (lf 9298122875837170237480) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1621357445551554600) (lf 127554154201158) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3359007) (lf 115460666966066) (lf 3359007) (lf 3359007)))) (node (node (node (lf 43432789794827) (lf 3490133) (lf 43432789794827) (lf 43432789794827)) (node (lf 31339772698647) (lf 8043492070646436053020) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973385299) (lf 9372026953419035902006) (lf 5973385299) (lf 5973385299)) (node (lf 13577380161132323012656) (lf 8781325797102559870990) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 50029859676187) (lf 3408255) (lf 50029859676187) (lf 50029859676187)) (node (lf 138001260109979) (lf 9371927859933582409756) (lf 138001260109979) (lf 138001260109979)) (node (lf 104576584825608357357961242) (lf 9298276037806919712880) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445854497302812360920) (lf 90170020102166) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 99517413531813) (lf 5829873768000938803216) (lf 99517413531813) (lf 99517413531813)) (node (lf 2105533) (lf 9150566932148176764958) (lf 2105533) (lf 2105533)) (node (lf 778321) (lf 11140382753) (lf 778321) (lf 778321)) (node (lf 3162371) (lf 9224470999834437779482) (lf 3162371) (lf 3162371))) (node (node (lf 131404458745999) (lf 9372062961325334003728) (lf 131404458745999) (lf 131404458745999)) (node (lf 14832738507) (lf 7600869301964008489006) (lf 14832738507) (lf 14832738507)) (node (lf 9150634525732254580904) (lf 1099005863232700520) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3391789) (lf 134153975529546) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1140973581) (lf 3228003) (lf 1140973581) (lf 1140973581)) (node (lf 105015642841255) (lf 9297933718055750565916) (lf 105015642841255) (lf 105015642841255)) (node (lf 47834326425623) (lf 9150666026733141884986) (lf 47834326425623) (lf 47834326425623)) (node (lf 1675407239156768852) (lf 9002749776382260445198) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 119859250954395) (lf 927825091356811288) (lf 119859250954395) (lf 119859250954395)) (node (lf 12685107373) (lf 6862963501421172195358) (lf 12685107373) (lf 12685107373)) (node (lf 138003407790235) (lf 945832896219463692) (lf 138003407790235) (lf 138003407790235)) (node (lf 13946306040904549089338) (lf 137449020801046) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 15503532199) (lf 7895918111459421437968) (lf 15503532199) (lf 15503532199)) (node (lf 1468220762757857351) (lf 7379517376979811090472) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1810593) (lf 1318982) (lf 1810593) (lf 1810593)) (node (lf 3547567) (lf 945846087204782116) (lf 3547567) (lf 3547567))) (node (node (lf 11879702701) (lf 8043492068447412797464) (lf 11879702701) (lf 11879702701)) (node (lf 100949364644900102929432590) (lf 7600977388355065577518) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980467885) (lf 6567716507153875517452) (lf 16980467885) (lf 16980467885)) (node (lf 3359031) (lf 137455329034356) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 1368207) (lf 3473723) (lf 1098976173398474802) (lf 1368207)) (node (lf 11879686289) (lf 7895963151853741735960) (lf 11879686289) (lf 11879686289)) (node (lf 122609439694991) (lf 9298086850338686091310) (lf 122609439694991) (lf 122609439694991)) (node (lf 16174915757) (lf 9076473701182937939980) (lf 16174915757) (lf 16174915757))) (node (node (lf 97316511015053) (lf 3211625) (lf 97316511015053) (lf 97316511015053)) (node (lf 135801968418967) (lf 8043564128240474112028) (lf 135801968418967) (lf 135801968418967)) (node (lf 119311441748119) (lf 9150512912042392404040) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104933028021) (lf 8560036925811680657422) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 85837127663781805736280076) (lf 927828389891694622) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091061) (lf 8043564129339985739806) (lf 16980091061) (lf 16980091061)) (node (lf 6241869909) (lf 747686058359308302) (lf 6241869909) (lf 6241869909)) (node (lf 138004481663163) (lf 1071939182068809750) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 26940786663461) (lf 7379454313390888255504) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436416071) (lf 9297978760649094119464) (lf 5436416071) (lf 5436416071)) (node (lf 1712289) (lf 13557047370) (lf 1712289) (lf 1712289)) (node (lf 3178765) (lf 9224281854147646013476) (lf 3178765) (lf 3178765)))) (node (node (node (lf 5033385995) (lf 3162439) (lf 1107996566926999622) (lf 5033385995)) (node (lf 12483739827) (lf 7896107267041817853976) (lf 12483739827) (lf 12483739827)) (node (lf 7583965257) (lf 9371846808334429126708) (lf 7583965257) (lf 7583965257)) (node (lf 69826572574767) (lf 9395814412) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1237015) (lf 3309941) (lf 1237015) (lf 1237015)) (node (lf 3825541145) (lf 9150422815860589019164) (lf 3825541145) (lf 3825541145)) (node (lf 8120901717) (lf 9372062992111659581512) (lf 8120901717) (lf 8120901717)) (node (lf 1684415537923154006) (lf 9002812826777043746830) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 122606218076311) (lf 1116991671687872547) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819325103) (lf 9297996769550045495326) (lf 12819325103) (lf 12819325103)) (node (lf 14832803997) (lf 1157516373765963798) (lf 14832803997) (lf 14832803997)) (node (lf 9445872513900345000124) (lf 7748380193164053757978) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1044936279962468516) (lf 7379517363785671557136) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 43435877294091) (lf 7896134297435675148328) (lf 43435877294091) (lf 43435877294091)) (node (lf 15638257831) (lf 16778272890) (lf 15638257831) (lf 15638257831)) (node (lf 3424537) (lf 1044926379994955814) (lf 3424537) (lf 3424537)))) (node (node (node (lf 112711552966797) (lf 3457359) (lf 9076843030437243453514) (lf 112711552966797)) (node (lf 134702322573477) (lf 6198817663272125448220) (lf 134702322573477) (lf 134702322573477)) (node (lf 1522266157846528083) (lf 9298086854736732602422) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 140203773485231) (lf 1107962482066505740) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 118209782210711) (lf 3277179) (lf 118209782210711) (lf 118209782210711)) (node (lf 67624059232283) (lf 9298086840443081441308) (lf 67624059232283) (lf 67624059232283)) (node (lf 1794139) (lf 9372081009808703979598) (lf 1794139) (lf 1794139)) (node (lf 1144050110474928310) (lf 9002956941965119864846) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 1319065) (lf 1144046255204073507) (lf 1319065) (lf 1319065)) (node (lf 1056825) (lf 9298086841542593069086) (lf 1056825) (lf 1056825)) (node (lf 14967070927) (lf 747687708901818404) (lf 14967070927) (lf 14967070927)) (node (lf 9445881521099197104318) (lf 9224173762259030786074) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 61026184060967) (lf 9371864802941729341456) (lf 61026184060967) (lf 61026184060967)) (node (lf 128656686547147) (lf 9372026945722454507560) (lf 128656686547147) (lf 128656686547147)) (node (lf 136904835915945) (lf 141303753916486) (lf 136904835915945) (lf 136904835915945)) (node (lf 3195173) (lf 137450899849266) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9961593105863934074890) (lf 3539291) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 34638307581975) (lf 6715371533333206204444) (lf 34638307581975) (lf 34638307581975)) (node (lf 16443416787) (lf 9150485882748046737466) (lf 16443416787) (lf 16443416787)) (node (lf 16175194289) (lf 7748326143371455447054) (lf 16175194289) (lf 16175194289))) (node (node (lf 50031738740763) (lf 684626310546522128) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124085) (lf 6420223629252828135454) (lf 4094124085) (lf 4094124085)) (node (lf 121510733373595) (lf 1319041) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056315) (lf 9224110709665224228886) (lf 2056315) (lf 2056315))) (node (node (lf 125356406538405) (lf 7600761199080276983824) (lf 125356406538405) (lf 125356406538405)) (node (lf 2105521) (lf 9372062969021915398174) (lf 2105521) (lf 2105521)) (node (lf 1056849) (lf 1157540564095877158) (lf 1056849) (lf 1056849)) (node (lf 3252619) (lf 11006427172) (lf 3252619) (lf 3252619))) (node (node (lf 1450033) (lf 7600761203478323494936) (lf 1450033) (lf 1450033)) (node (lf 990906280989769868) (lf 9150404811357684154414) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7449960523) (lf 1157560360137310318) (lf 7449960523) (lf 7449960523)) (node (lf 3457327) (lf 134154512400466) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 4899151889) (lf 3408193) (lf 9224281861844227407922) (lf 4899151889)) (node (lf 16174686353) (lf 7895981166252251250712) (lf 16174686353) (lf 16174686353)) (node (lf 1071971074416656526) (lf 9298113871936450363438) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16980222125) (lf 8559982881516640485388) (lf 16980222125) (lf 16980222125))) (node (node (lf 7674638256168252850316) (lf 3244399) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9076653869361651925158) (lf 6863008536317934354460) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164759) (lf 8855392028460266979400) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104664461525) (lf 97866064740366) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14832345229) (lf 1144001175226703902) (lf 14832345229) (lf 14832345229)) (node (lf 1564735) (lf 7379517371482252951582) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 17248141326) (lf 6241820749) (lf 6241820749)) (node (lf 1135045110511911098) (lf 8560235088593331830806) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 57728185999399) (lf 8855193839290336739344) (lf 57728185999399) (lf 57728185999399)) (node (lf 7047028807) (lf 8855274917277769089064) (lf 7047028807) (lf 7047028807)) (node (lf 1892581) (lf 14093918290) (lf 1892581) (lf 1892581)) (node (lf 3211535) (lf 9003056033251550101540) (lf 3211535) (lf 3211535)))) (node (node (node (lf 42332338626571) (lf 3293511) (lf 1099005860212703302) (lf 42332338626571)) (node (lf 64325255864357) (lf 9371864807339775852568) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027448521) (lf 8043618185729653817398) (lf 14027448521) (lf 14027448521)) (node (lf 61030076637231) (lf 130851279847436) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 47832447049751) (lf 3277175) (lf 47832447049751) (lf 47832447049751)) (node (lf 12416639145) (lf 7822320292945868685340) (lf 12416639145) (lf 12416639145)) (node (lf 8120901657) (lf 9371927886321861476428) (lf 8120901657) (lf 8120901657)) (node (lf 140204444672215) (lf 1044913185855422478) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 7010483411371519295630) (lf 1080966172666970147) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12819292319) (lf 7896107270340352737310) (lf 12819292319) (lf 12819292319)) (node (lf 1826911) (lf 1157522970835828758) (lf 1826911) (lf 1826911)) (node (lf 115457138711704186634747998) (lf 97866870046746) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1351112876781576204) (lf 9371765723749927010320) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 58829979639883) (lf 9371873823335123632168) (lf 58829979639883) (lf 58829979639883)) (node (lf 1108016365787996326) (lf 1157552659529269298) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3277083) (lf 7748542329347709157414) (lf 3277083) (lf 3277083)))) (node (node (node (lf 112161730035853) (lf 3277139) (lf 9224471042715391262824) (lf 112161730035853)) (node (lf 16443187381) (lf 6715326497336932417564) (lf 16443187381) (lf 16443187381)) (node (lf 120410953392339) (lf 9298113876334496874550) (lf 120410953392339) (lf 120410953392339)) (node (lf 9372026984762366017742) (lf 8560235083095773691916) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3825410071) (lf 3416479) (lf 3825410071) (lf 3825410071)) (node (lf 11585104751533025091610) (lf 9371900838335818137628) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 67626341195803) (lf 9372026969911710318676) (lf 67626341195803) (lf 67626341195803)) (node (lf 66528306077753) (lf 9076842997451894620174) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 417827) (lf 5829855753602429288464) (lf 417827) (lf 417827)) (node (lf 1564857) (lf 8855392005370522796062) (lf 1564857) (lf 1564857)) (node (lf 17114587351) (lf 11006910500) (lf 17114587351) (lf 17114587351)) (node (lf 1056893) (lf 1107970178647900186) (lf 1056893) (lf 1056893))) (node (node (lf 11142328850567662002214) (lf 9298086833846011674640) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 5436448843) (lf 9371765739143089799212) (lf 5436448843) (lf 5436448843)) (node (lf 136905372803273) (lf 1157552661139882058) (lf 136905372803273) (lf 136905372803273)) (node (lf 3162407) (lf 15972810822) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13892722831) (lf 3440993) (lf 13892722831) (lf 13892722831)) (node (lf 93696104730989123407855654) (lf 7822176177757792567324) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1761367) (lf 9371864826031473524794) (lf 1761367) (lf 1761367)) (node (lf 132506789224625) (lf 6125057700878335901710) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 102815008792731) (lf 819734300642795536) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094074925) (lf 7600815249972386922526) (lf 4094074925) (lf 4094074925)) (node (lf 122610245066907) (lf 725157614727577612) (lf 122610245066907) (lf 122610245066907)) (node (lf 68727732002875) (lf 10066903062) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 1324083581899038754) (lf 9297861653864642740240) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 178126521466952) (lf 7822203205952626606120) (lf 178126521466952) (lf 178126521466952)) (node (lf 1827033) (lf 1157559255793827878) (lf 1827033) (lf 1827033)) (node (lf 3318163) (lf 130852890460196) (lf 3318163) (lf 3318163))) (node (node (lf 7583703087) (lf 6198817661073102192664) (lf 7583703087) (lf 7583703087)) (node (lf 61028197556295) (lf 8043618181331607306286) (lf 61028197556295) (lf 61028197556295)) (node (lf 1925323) (lf 1157562559697469558) (lf 1925323) (lf 1925323)) (node (lf 3277107) (lf 134155988795496) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 145140366901264) (lf 3522881) (lf 9003056040948131495986) (lf 145140366901264)) (node (lf 1378131176279400482) (lf 8855220865286147522584) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 1712209) (lf 9298122879135705120814) (lf 1712209) (lf 1712209)) (node (lf 1135039063197843628) (lf 747674508655378444) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 14295474329) (lf 3408241) (lf 14295474329) (lf 14295474329)) (node (lf 9076653868811560468630) (lf 8043600157037493141532) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568621101206) (lf 8855401035659521736776) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 1135043461982617780) (lf 127552879132686) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 34636696870935) (lf 1144006672784883747) (lf 34636696870935) (lf 34636696870935)) (node (lf 8523341883) (lf 9297978755151535980574) (lf 8523341883) (lf 8523341883)) (node (lf 6241755165) (lf 909805195020738574) (lf 6241755165) (lf 6241755165)) (node (lf 14020102025499227619420) (lf 90170288537626) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 101716168335525) (lf 7600833256674315042832) (lf 101716168335525) (lf 101716168335525)) (node (lf 14497218761) (lf 7896107275837910876200) (lf 14497218761) (lf 14497218761)) (node (lf 1908965) (lf 15973228654) (lf 1908965) (lf 1908965)) (node (lf 3457297) (lf 115459861659686) (lf 3457297) (lf 3457297)))) (node (node (node (lf 42334217707533) (lf 3244363) (lf 1108019656671526982) (lf 42334217707533)) (node (lf 11363716797751741530148) (lf 9371873814539030609944) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 16174948557) (lf 8855337975369133785142) (lf 16174948557) (lf 16174948557)) (node (lf 13503584176538449985582) (lf 801717704183922700) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1252047979033116695) (lf 3424633) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 12416622745) (lf 9298059818845317169180) (lf 12416622745) (lf 12416622745)) (node (lf 14564384921) (lf 8855392031758801862734) (lf 14564384921) (lf 14564384921)) (node (lf 136905775308983) (lf 7748542316153569624078) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 8191210140627843072142) (lf 1144024264971190307) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 17114325151) (lf 9298059819944828796958) (lf 17114325151) (lf 17114325151)) (node (lf 6376087583) (lf 1157552657650221078) (lf 6376087583) (lf 6376087583)) (node (lf 140204578889967) (lf 127553684439066) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 11879686285) (lf 7896107262643771342864) (lf 11879686285) (lf 11879686285)) (node (lf 12175256455500821782538) (lf 9371900844932887904296) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 62129453998121) (lf 141300800766022) (lf 62129453998121) (lf 62129453998121)) (node (lf 3473693) (lf 9076707902657212792870) (lf 3473693) (lf 3473693)))) (node (node (node (lf 25840603766799) (lf 3391829) (lf 25840603766799) (lf 25840603766799)) (node (lf 9002857885867424759972) (lf 7600770212876601507868) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14631469267) (lf 9371927874227233570870) (lf 14631469267) (lf 14631469267)) (node (lf 9372026984762097385646) (lf 6051207674188580175886) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 972878685320454294) (lf 3539325) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 105015911276699) (lf 8855419025868775440412) (lf 105015911276699) (lf 105015911276699)) (node (lf 67626072629275) (lf 9372062999808240975958) (lf 67626072629275) (lf 67626072629275)) (node (lf 136905775554793) (lf 9076897040647423164430) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1315075283132653602) (lf 7822104113566684741648) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 1548473) (lf 9298122870339612098590) (lf 1548473) (lf 1548473)) (node (lf 17114587295) (lf 1157552658589745188) (lf 17114587295) (lf 17114587295)) (node (lf 2105597) (lf 9003056027753991962650) (lf 2105597) (lf 2105597))) (node (node (lf 131403519221903) (lf 9298122862643030704144) (lf 131403519221903) (lf 131403519221903)) (node (lf 12249052440094493458444) (lf 9371846803936382615596) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 9150666052579048063176) (lf 1157555960211685458) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3309863) (lf 115462277578826) (lf 3309863) (lf 3309863)))) (node (node (node (lf 113811198828687) (lf 3539297) (lf 113811198828687) (lf 113811198828687)) (node (lf 101717107957911) (lf 9371702679952213475356) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232641470535) (lf 9150566947541339553850) (lf 52232641470535) (lf 52232641470535)) (node (lf 68727597867061) (lf 7748371179367729233934) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 102265185861787) (lf 1080943082922598416) (lf 102265185861787) (lf 102265185861787)) (node (lf 8389107757) (lf 8855193846986918133790) (lf 8389107757) (lf 8389107757)) (node (lf 138003407855819) (lf 10805673996) (lf 138003407855819) (lf 138003407855819)) (node (lf 67627146502203) (lf 130851950936086) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 11745435815) (lf 7379409277394614468624) (lf 11745435815) (lf 11745435815)) (node (lf 21743960140) (lf 9150368779262130241576) (lf 21743960140) (lf 21743960140)) (node (lf 1810649) (lf 11946434610) (lf 1810649) (lf 1810649)) (node (lf 3449251) (lf 801730898323456036) (lf 3449251) (lf 3449251))) (node (node (lf 3288670225) (lf 7600770210677578252312) (lf 3288670225) (lf 3288670225)) (node (lf 61028197523471) (lf 9150485876150976970798) (lf 61028197523471) (lf 61028197523471)) (node (lf 16175161549) (lf 9076437672385918910476) (lf 16175161549) (lf 16175161549)) (node (lf 3391797) (lf 135255903092846) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1812045835) (lf 3227973) (lf 9224471013028577312818) (lf 1812045835)) (node (lf 102266796671155) (lf 9371765728147973521432) (lf 102266796671155) (lf 102266796671155)) (node (lf 5436465169) (lf 9372062977818008420398) (lf 5436465169) (lf 5436465169)) (node (lf 69826572574827) (lf 9002758782482003574796) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14228357272) (lf 3506545) (lf 14228357272) (lf 14228357272)) (node (lf 8120639543) (lf 7379535384781250838556) (lf 8120639543) (lf 8120639543)) (node (lf 5973401673) (lf 9150566955237920948296) (lf 5973401673) (lf 5973401673)) (node (lf 69827109511255) (lf 137448483930126) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 86441664369572614550798350) (lf 963865983540641827) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228243487) (lf 7600896314765679738910) (lf 4228243487) (lf 4228243487)) (node (lf 16980353243) (lf 1071945231530573838) (lf 16980353243) (lf 16980353243)) (node (lf 14020102025498824769596) (lf 9002749782979330211866) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 128105521160357) (lf 7600842263873569800208) (lf 128105521160357) (lf 128105521160357)) (node (lf 127557846040777) (lf 9298059825442386935848) (lf 127557846040777) (lf 127557846040777)) (node (lf 1876133) (lf 17248977012) (lf 1876133) (lf 1876133)) (node (lf 3277079) (lf 135251071254566) (lf 3277079) (lf 3277079)))) (node (node (node (lf 9887797121271134789642) (lf 3457357) (lf 8781596046065551425610) (lf 9887797121271134789642)) (node (lf 134702591025331) (lf 9298239960631389061144) (lf 134702591025331) (lf 134702591025331)) (node (lf 16174948497) (lf 9371864823832450269238) (lf 16174948497) (lf 16174948497)) (node (lf 140203907735759) (lf 9002812825677532119052) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14429659287) (lf 3187075) (lf 14429659287) (lf 14429659287)) (node (lf 16711622809) (lf 7822347314543632957468) (lf 16711622809) (lf 16711622809)) (node (lf 16711885001) (lf 9371909873022863589454) (lf 16711885001) (lf 16711885001)) (node (lf 1144050661371723990) (lf 9076707889463073259534) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 270361) (lf 963886874261880867) (lf 270361) (lf 270361)) (node (lf 516129) (lf 7896134291938117009438) (lf 516129) (lf 516129)) (node (lf 8523604047) (lf 17248239642) (lf 8523604047) (lf 8523604047)) (node (lf 140204578824383) (lf 137449289236506) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 12684992653) (lf 9298059812248247402512) (lf 12684992653) (lf 12684992653)) (node (lf 120410416455883) (lf 9371909852132142661672) (lf 120410416455883) (lf 120410416455883)) (node (lf 1621361843598065704) (lf 141302814277702) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3440927) (lf 127555295051826) (lf 3440927) (lf 3440927)))) (node (node (node (lf 43433863536651) (lf 3359063) (lf 43433863536651) (lf 43433863536651)) (node (lf 34638307680295) (lf 8855148809891132719132) (lf 34638307680295) (lf 34638307680295)) (node (lf 7852433491) (lf 9372062982216054931510) (lf 7852433491) (lf 7852433491)) (node (lf 111225898279995991730552880) (lf 9002686725987477143566) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 50029725442059) (lf 3441023) (lf 50029725442059) (lf 50029725442059)) (node (lf 855787295844221082) (lf 9298239962830412316700) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 104576584825608357357895706) (lf 9372063014101892137072) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9445854497302812360888) (lf 6567779563046216957974) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 125905692598437) (lf 6198808649475800924176) (lf 125905692598437) (lf 125905692598437)) (node (lf 1515697) (lf 9298140884738121613342) (lf 1515697) (lf 1515697)) (node (lf 778273) (lf 11141390374) (lf 778273) (lf 778273)) (node (lf 3187075) (lf 9224480007033692536858) (lf 3187075) (lf 3187075))) (node (node (lf 855780697969049742) (lf 5829873772398985314328) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 121509793849485) (lf 7379517380278345973806) (lf 121509793849485) (lf 121509793849485)) (node (lf 9150666052579047833768) (lf 1157559260223012968) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3440941) (lf 135253487173706) (lf 3440941) (lf 3440941)))) (node (node (node (lf 3288473615) (lf 3260771) (lf 3288473615) (lf 3288473615)) (node (lf 105015642841239) (lf 6862972507520915324956) (lf 105015642841239) (lf 105015642841239)) (node (lf 65426781003799) (lf 9372062984415078187066) (lf 65426781003799) (lf 65426781003799)) (node (lf 1675407239156768820) (lf 91268994875406) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 119859250970779) (lf 1116976278524944408) (lf 119859250970779) (lf 119859250970779)) (node (lf 12685107357) (lf 8043555122140730982430) (lf 12685107357) (lf 12685107357)) (node (lf 9224371956933029675210) (lf 1098955282677243916) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 140204713140443) (lf 7748434234160559046678) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 12282355879) (lf 8043492064049366286352) (lf 12282355879) (lf 12282355879)) (node (lf 179225630408775) (lf 7822239234749645635624) (lf 179225630408775) (lf 179225630408775)) (node (lf 1777873) (lf 1056838) (lf 1777873) (lf 1777873)) (node (lf 3178761) (lf 1071946878650204196) (lf 3178761) (lf 3178761))) (node (node (lf 11879702697) (lf 8855148807692109463576) (lf 11879702697) (lf 11879702697)) (node (lf 131405666967755) (lf 9371864819434403758126) (lf 131405666967755) (lf 131405666967755)) (node (lf 15772262573) (lf 675616914617319436) (lf 15772262573) (lf 15772262573)) (node (lf 3424567) (lf 137455463252086) (lf 3424567) (lf 3424567)))))))
set_option maxRecDepth 524288 in
private def p35206 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x287c54e813f0a3204228b8c755125a1d643ab875b0c26186c2c985e3079a175c1c2916f86e645b62c6881b22d722fc43c51698eae1d6c2c2857b06ce0d740e086130c3617bc1f346578cea367a32ac6570b2619528b3c7550eb631742c2857306ce0d5430e81e308222fac3148c48a2cb0b741135163804a0ee28b0c75b0eae17ac308515f889a213e001884f11221da28aec5a90c9d456e16e80f6a2b300643e7877f917e1dfa8abc7570eaa1c2427d8766a17b1f6485e8380a2ab1d542a98588a2a717443725151840a05740d04a7da2a20bb41748a7ca2a329e417b8aa8a29f12843a8829f06321a8c1a586d3229b44cc408514ba2620422894c1a9034e081489451378ae61d5489b514986aa15cc09a51478ad61cc446c886aa27f0514290913ea28b0cb40ff817503bd450e0a282ff064a0daa8a0c59b02cd27c602d805913e144fe2a38588a27b148c1f3513b877e1032595c9f700ae2842407c80f06952c0e595805b00b22c0a595cb2b00ae2fc2893d127069544e60ae81aaa26f103420985f30ca143b687686bea26b1df443b51338eee22da898c56b0f66233c4364b6b97120c845b54bd5901e2f4e46787dc88e72f4c5ea875108e544be0a2852b008e0442896c8cf10ad21ce3bd88730ad544ae2b7840ca25316840b4484190ea2102893c80d11b3236c46c47ab8f561e76461879c9f0f3e342698f86a24b233c3fb5123897e1b8a890c0ed109a1eb645687aca23f167c0b3511d8bda186288dc2d904fa089a88cc5d50dc9437e86f87e0a22f17b430a5115840a0c0c0ae81c0a227051c879858106d5444645c87f8a21f0574886c30304ad442e2d38594a213165c2ca51078b3e05a2097c143025d44166bc8d7506d5440e39f8650a203357c6b0836aa1ff092c0cb8166a1fb027487b80a2a1f70aec87b50f9848a089287bc4bd21e543d6122809c898306f402440d7828e130406b50f3828e035a878c32705c943be0a18329025d43b62d6800aa1d701a4874c4791055439e15d80d6a1bb0be486e47d38b5216523c8c7d308f322b43c8447388f211cc2b550e58e6e16a436350e38be60f2a870c5f10b29437e44e87b68e6b1d3439a50dd8e9e14641a58109101e436e46787b2a1b30d2c44d889d1025435e4678896a1ab22b446250d38ad6218c46d886aa1a316842ca485f91b6217a867c895108b236c42250c587c2012a5c8c25502d12e3e84b816e90f721ec2c6479f91221e7a5c5c75b0eb22e445c585b3171d1d9e0b5875b0eaa0d9c1aa87670be24314327865100ea077a865d0b906fd431e434882e8ecb1d9400150c5a18a34fa3b9c7d9089a1dcc42950c58ece16a46d187670be21d5c3aa835502d60d9c3ad90c70caa077c384858f0b463604862857b0ae614046ca85a92195433683f87cea19705ac3ac85810ae60d8c1aa90691b3e1b2c0028d2d052a125c135848118a9431e3b385f10eae1d5438484c70b1e168c6c090c51b2a0fa46c48027218e20d43b1882921930e2c1bf50c78eb61d5c1db83cd0c2143166c087670b4616a42f887570eaa1c24263814d0b0215cc27b8491218a431c6d1847b089a212c3b187d1105205bc1c08d9519a71d6c3ac8cd2a18f1d6c3aa81c30caa0fa485b8da2a18b1d9c2f887570eaa1c2427b8d90a1871dcc412476f80061db63b7876ca1831dcc3ec50bf8fb20e0c85ec773106142ee3b1882907051e3e461878ea17320bc43487d698b31d6c3ac85b70b723162669c5b70b72334a85bc47b216b0e0c859c44d216320a4461884a906f22b441b47678eae1d542f687670e1142561bb908390361d7c3aec75d000521fe0a690828ecf1d9c84a887f1b31416e3b987cc90ff36442bd85810b3a11b42cf816b06aa0d9c0f084c70eaa0d8c2cb81a31b3e416c22f887f176e18b45b7487f829a163443f876b109e112c22f8d9ea12b4254856c5ed0b2942563b38d910bda1d5c84a858f0eb241b48568d9ea15f16946f4847b1b8542b6263858f0eb61d5c30883cd2157117c854c44b214f0ddc852d071109141ae001906b02b5311631886271889423e0a6908ea14711ec84950a1a122112a84fc86910a1426e84d858ca13b1634225909b90fe4266448884ea12f16343e888c310f542562f687570eaa0d741aa82df0e15424e226821b2123214443487f0a11f072c0b947678bda13dc3b3508d831605c2845c14d04c6307e2c68c1f043542262c28581072e1782843d05f0fd5085e10b87eb0ec61f440b8508584c234ea841c2630435420643f858ca0ff22fc3e2507da0ee307c2c65077845a08623c3c8bf0f0d41a63ac875708ce1a4a60fc87f0fdf22443f747679b3241dc2c7875b0eae18443b385e71b111d9e1e684c70ecd21f63528c1e8ecf41f43b3887d20d141f641b8d3f1b12009c1dd507ba0ea0ef283bc59520ee366241cc869107141e683a83baa0ef05ac1b385850b0215cc1b1859f0b2e068c20583951b12416c6ca8d8107de0e2c5c94bc38eb61d643aa8bc91786189c5bb5075a0c620da839d065106941c645f881aa0df0014696506d84921a52835c7c5117e1d72834c14d0b19419e43d9065918620a2831c76720c321f42c64bdd8eb21d5c5ee8c050cee301a6e9cdc31ba60fbc6f2505f91861f4282ec14d1ac1416e6ca818b1aa141660a68172a0af16b43604215829e085282ac14f042d) (ReplayFast.packedGroup 6 0xd8c0d084ab21120e7a255c36306ce06843ac875509562e466538a4300262f22255c36306ce068455e875b0eb2177c3aa874b09562e8455c8a2d05522c662da8dea89570d8c1b381a10eaa1d2c25585b31aae35ac0c48a77141a0aac4964abd8eb61d545208bc70026328a517cdb3210a35c245ac75b0eb216142c0836706c606841cb85a70bad186e2c2836906ce0d8c30d81a08fef19dc17982350daa1fdc46788b4938f0ddc3b5815886f70dec45bd0670b191f7686b87dc90f316845c847b384220d8c1aa85a70b4a35bc6f487a5851e098c0aa416190f21632020c7590eaa32cc3ad8cb10eae185c02087a502c216743088593222a17648b48ba282c301043ab875b0c2e0d9c1ae87b303821d543ac8cb30eae32d433a8cad0f4a01043ad8617196205740b08ba30c2216d458c8d948f671e9402087570eb6185c3aa8759196632c42f0815d02c22e8c30885b50b2617646ef47a58eae1d543ac8cb3196a30a43d28d448bc31d5c3ad85e10c2d1e963ac87570b3a1a52083c7b3119e1e92020c7590eaa32cc3ab8cb50eb632c40208677185241a451785b5174501063ab875b0c2e06f43ac8755196632c41b38363008206ac5d185b51bbe167445b869480831d5c3ad861700521d54658874b0b0a15cc1b383550b62165c30891610bda17bc0838abd0082271c0a081fb0856198444f877b0f32021402981e308222ffc02d8caa820f1d543ab8cb50e9615ec2b9835d06aa04f428c82f90e3e23543bd87b9020e0364172850518de038465748b78eae1d6c30b87590eaa32cc65a8cb10e960aa40fc85b5116e010455e851905f224b438f856511a61984861c779113522de3ac875519661d6c65885b503f20aa43a589c7009610ac33088990eee22dc36a84a7013632b2517c7570eb600a43aa8759196632d4658874b0b0a0da41b38675195a026c04c8abd145e04f428c82f902121ecc3ba889720d22e8c0fc800d0cc2271c20e809100de32aa834c7550eae32d43ac8cb30cea32b41b1875b0c2e026c2c2836906ce4544025861b800e024230bc61b0b22185a6f5c4af125917861b3835d0381177e2f0858f0bbd317e1b38c2386c606a25c4c75b0eb205840ae85e0935f1d643ab85990d251fe6838882682ab1d543ab8c610eb2317c0aa8597227a16746ef867518a219dc61185810132287c2cf858506ce0d8c8b94155a27a1fe43aa875918be1d6c62e875718c21d2c2c0857b0c2618440aa8b890ac2159425384af18a2287c2368673012e2a7417c871f119a1dd44118897135e07ec3304b8982aa1d5c3aa875918be31842c0857b171219cc33a846d18a12e2689e87550eb2317c3ad8c5d0eae31843a5858506d20d9c5c48a9d027a146417c892d0e3e0d1446688d50eea1dec44b87b90cc204242158029012626ba5c4c75b0eae1fe43088613227a1d543ac8c5f18ba1d2c5c486d5116e1ddc44c8823135e30f60fd842b0cc12fae179871e97130aac1528a1f012a308a496c2f90a321b5438f88b51183233c46641558eaa1d6462f815517120aa4220875b0eae1fe43088613227a31843a587cd18a2230449686d50cee308c41189af001a026450f48238b0a0da41b38822925b1d543ac8c5f0b0a16042558397187923063aa875b18ba07e43ab87f90c22184c89e874b0b0a0da41b388b70eee2264330842b135e208e02280928f9b19d425385110daa118489688b482ab41a40aa476b8f961d8e434882282ab1d543ac8c5f22e21d6c0c287570ff218441e68613035a44f44968c6106c62fac611910f02ba165411382c30ec619d43b58d5702aa1f3486183768ed71d5c3fc875b0c260d8c2d391508ec7377c2d385a50b4635bc6f48de522ae37ac0b885e50fa21f543b1876b118222bc37e86ab22eb131c237845897d71d543ac8c5f187a12ac3ad8c5d084e1d5c89e8c610e960d9c1aa8677054a377c36a85d70b4e168c45b8d6f1bca1ddc44c8661038e07845f545c98b9216528b8c7f90b0a16042ca85c907292f3e2c28bcea2cf05740d1513d8eaa1d6462f875b18ba16cc61e8c3f8b0a16c45e7c581073d2c662f785930b221d6c3ac87570b0a17640ae913d0c351fe62c887550eb2317c3ab8c610e962c640a88bcf184605a433b82f3054a17fc11c8c3f0ff214543bb88d10e3d2f3e58c9167179e17bc2c985910eaa1d6462f875b18ba1d5c63085851b3e19d4628913d0c3605745c485d922d316d46ca51678b221d643ab8c5784aa1a5258cc5910eaa1d6462f875718c2315c58c8c230d2a351633b8d9e98af17bc2c8875b0eae16142bd836706ba07041f3861a963317b42f785eb0b221d643ab858106c60d741aa8b190d2645a412b8de5044e459c172810b013e30c600290f2963317b42f787570eaa31842bd857306ba0d5404c809b143e2a7458c82e50a0a30c462b80e10de235128b4c5ed0b221d543ac8c5f0eae31841b1835d06aa19d433b8c511846026404d8257044e287c172916916331d543ac8c5f095e04fc3ab8c61153a146417c80d9020a1ecc3ba886d0eb631743a5858506d20d9c8b885ff187e012c21180910ad601bc0358c490a822c628b8c5910eaa16142c0836706c645c48b9c39f035630f40098b88979f164401487550eb2317c3ad8c5d0eae31840a881bd179e05a40fa82f703621f843bc87b71b3e19d462880990136)) (q (ReplayFast.packedGroup 6 0x2ce418f8bfa83632e8c2c08585072e1d543ac8ca7011e1a5c6ef8677184e1d6c3ab836706c606ac32b859f0362184a34bc08f0b021d542c2839717461d64653875b0eae0d9c1b18779035606a42cf81b10c22184c4118657037a270461386771a0601f40038d2083631d5402085810b0a0e5c64a8759194e023c2b985eb0bde102c64581b1184e19dc6e941b182a21d543ad8ca30eae16142bd809b02ba2ae430b8bd7027a146417c83e703ea00a40d890df08e517865fd8c0906f23062255c00703c1129e06090f288e70be408442a98cee2faa047c7590eaa16142c0839718ae2e8c6538c570b3a01041b38363011e30a40d5408f8eaa16042c28397192a119c62b84ab079a19cc3a5877917423754154837110361d7c4248449094224b42f08ab8808311cc047867508b61d6c3aa85850b0215cc1b4836706c60d541cb80910082136c2538ddf1a420e4c3bc89c1035205f40bb8009226e04dc58144a78eb21d5c63740418b0a0d9c1b48473012216041cb808f094e19d4020845b0eaa1d2c1b1860d0eea2c6487980bf017a055414f877703521a5c04a87791b7e24b41c68ab88ef31d6c3aa87790b6632b23bcc75b0eaa3274651469786c60d9c0d485810b0a0e5c3ac87570eaa1a5c0b38ddf1b8635bc6ac818907162e823bbc4a70cea116c3ad87590eaa1d2c1b185b1135e175c2ef87cd0f6642bc8a887f718551dd62c08585072e1d6c3ac80a10eea177c5c488b48eeb16042c283970eaa28b432b8abd17fe27040068ba08caf0d9c1b1913888e7023c33a804108b61d6c3ac87550b0a16042bd836906ce0d8c1ae835500a6001400383972226027c050847307ce024c2f7865722a22af42ef8bff13822e840068a2c8caf16042c283970eb61d5c3aa836706c6136c30981a90b3a167c55e8d6f1ab22ffc0c48ba088e70d9c1aa835d06c6444c2c08585072e1d5401480470086136c51681a9157a2ffc4e0842b08e5136e3ad87590eae165c2eb85930c2511ce0a084a70cea1d6c3aa82ab08e6021400781fb194511ce0a085110eb21d2c2c085730f261e543cb87750eee1de442b88cd0f4e21c4230871f01a2110417b800f092611ca047c0410a22116c3ad87590eaa16142c08cdf196a136c52184a9013e028432b808f00520f84023804302162f6c4ee81f51136001c61683971722317c2c885930bad226e3ac87550e9616142b98369229210345b38cc50a8201642b580850f7621c2047c6570eb21d543a585850af60da41b3835d07ce04442f780d9185a226c04783cb198a277407880f316ce31fc2a08059062a15ac08f8ae38f7a21aa44dc7550eb21d6c66f874b0b0a15cc1b48355077e336c57189dd03f6104c30e865d11361de4438856b0a6214dc66b8b67018a04da616c75b0eae0d8c0038b9118be45442cb861295c716141b4836715c5195e3aa87590eb6337c2c2836906ce10742158657198a27741f08ae380de023a433c7a7117221ba26dccb50eb21d540208511185a2b8c17c84db19c51eee3bc879689b71d643aa8ae30eb6337c3a585850b020d9c1b1835d06aa219c5b383972226329c05f84a5084e335c29e914b00521eec26d48678b020d8c65847bb8b0a15ec1f387590eaa044c68a80f9077e331226dc5850af60f9c1d087590eaa33ac5b38d15198a0efc66d80dd0a6e041422f87bb09b61df44334d158eb21d542c2858106d20d9c1b1835d06aa0e5c0499113194e277405f800500b2335c1bc8d1499d715cc1b48355017204ca671c75908b61d5c6718c6f8b3a1a4a616c7590eaa31bc04a8c2d0cf6338e6e185850b020e5c3ac8755071a329a65ac7590eaa04f409f8ae3148631bc04a8ceb0cf630b2659c8950f7b236c3de4cb1817243ca32bc7550eb21d6c66f85850ae610742158cc513ba01bc20640418cae12ac02087550b0a16041b383631966167c2cb8395196219d46ef836d0b6a06ac5d04cb389561d5c3ad80410c22164c6cf867519621d6c3ac85850b02186a32bc4ab0eb61d643aa865719bd32c63ac87550b0a16041b68395194d32be3f588ab918622aa3b4c769000530a63ac87571851085e0a6821697470e4c5d14c578b0216141cb875b0eb21d5c2cc85df18ae22d2656c5b9178d32ae2d08166895712ac2ce85e0993b16d45d04c6f8eb21d5c04b80950d2d28b62c28581073e1d6c3ac87551482290c5ff8a2c8bc31d643ab869501361a4a255c4ab0eb21d5c2f08c2984aa276e2d086948c370e5c2eb45e18bc21d5c3aa875919c61d6c67085850b020da41b3861b01222f2c036806f0b6a0e5c6108655198e177c3148dda895716141b4836706c60d741aa84ab013e028c12a9113000a02442f0c04b0bc112ae255809d16321d643ab858506d20d9c1b1835d06aa444c00280bf017a02440aa89db0b321a524edc5810b0a0e5c33987590eaa0d8c89489db194e2f2400889dc93b716042c283970eb61d5414f8c2917fe2f1c00889da98531d6c3aa874b19462e8455c8c9d0b6a12844964b1986ce0d8c1ae83550012444a255c4670ce61d643aa85810ae60d9c1b1835504aa1a44124809909560024003849321da0a440aa8b19116a06aa58cc5810b0a0e5c3ad87590eaa1d2c2ef8abd17220a7c5ff8ba115722c645164bff8b662e8e1c68dbe97231d642c08585072e1d545c844ab8eb61d642c2858106ce) (ReplayFast.packedGroup 6 0x2072462d0631189215e0a78c1e905f1d6c3ac8b74903705cc3b6c0030eda1f5a3ecc5b518cd1e962c680030eda22023b3c7670fb2371a3b3c7a5179117863ad875517ca30020aac1551a1e001c3aa85930eae1c241b3835506c60d74880876709fa362438582dd0b0a15cc6c085e10b5207846cc840b07de001462245e18eaa164c3ab870b06ce0d541b1835d22021d9c16e870909fa41742f08c548fb336ec23f8d328f4b11ec2408d348c6b1d6c41745e18b461d542c987570e12131c38582c306c60d741aa828f05be13ec5e78c5f0bc22e0c0028b851a4e28bc1328d628bc336bc6df8de110ae428c6ea415597e2314c6878da91b3217943ac875506ce0d8c1ae83551b0205542d285ad1b2a41740f091010f4a18d43618259050e34b43ec8d9108fa1d6c5e78c5f0bc21de4313882e8fb341742f2835d06aa336c5e78c5f05ca1de435e86250c4e1f6235ec7790eb61d6435e86ed171631f42dc8c648d7b1d6c3ac8757195918d62d685a50bca164c3ac85810ae60d741aa846f0d7a089c172800509262f3c62f84f90ef22e0c1e583e9070620ac456888f10362dcc60d863490371d6c3ab816d0c4e2f143758bc08f4b05543ac87550f4a1b0c002881a8f4b1af41b3835d06c60d5488285ad220216946ca8bcf18be2e0c130906e82ab36046cc8da90b26163c3ad87590eae1d542c2858106ce0d746d1872b02aa169c6ca86110c260f841ca81c107161de40ae8ca70d2a31ba0aacd991b52368c3958d810eaa0d9c1b1835d06aa078488087a519ae055412c8cb11b2211ec5e14cb186ba0d5466d82e5196105560aa826b20dd335e2c08573000a125a5e4cdd908fa34ea5e1c06d18321aac31488b11127431c1c1482f9772334c64b47798eb21d540368779179216dc65345e199ae1d6c3aa882f0fb20fa41bc85e10c4a2fd2417cd2708fa359a3ecc1730fae1f64434880b105e224c1bf86350b6616dc5e14cd78eb61d6466b4c1b8b6a16dc5fb4b738eae1d545bd8b790dd62dca5bacc1b16ea16e45fa4cdb89f2116266bcc1516e216d46094cc5870632d6001882911861d82629cc531a1d316637786f3155530de84d844c97071d6c3ac8b8318b230dc2da8c38970b28bc131826b1a5d2e0e3ad875917062e142d98b7c9917168c5e74c7fa12e05c25f8c7590eaa16142c08d0f1b5236246298d9917e2169c2d68c7f1b2a36046d183ef0e5601b466285b3072a322a5f8cd991b121d6c3ac85850ae60d9c1aa81e118aa16946ca8d8108160fbc62f8bcf196a2fc2622cd2d0eb60d9c1b1835d06aa441440d826102aa31145f047a59b460d9c1aa836306ba44043d2910498ab368c1b3835506c60d748808d991b1216142c085731b02102c1f780051a5a125c14a826b0902310a629c5ab0b52168c6ca8c5f000a36046d1836706aa0d8c1ae91010eb61d642c085731a5a125c14a826b0902314c5c085b518a932d665a86271752330c2dc8c8497572ea45d585b317252f263ac87550ef22f22660c72b0c6d21f63ac875510f92fc63ad8759180a300c2d98bf0996b1d643aa877919892f9665f8627197121f643e8cb50d421a7c5f24cb58eaa1d6443e81550d4630625ddc5b3177532c61b183551961220e441858c9963089c0028294995b33745e285b9194131fe2c285730b56102a4e1c5850ae631fc208499d8c6218a40364979933a270c0308978971f05345c74ca980b2016c5834b058eb61d545a48b430c4e2c12651cd3f1b121d542bd85731b52141426b872b198132762c6906706fd31fe2c985850ae610346164c7b97e2322c3138c8498df1b2c6cf4c57960626ca616c75b0eaa0d9c1aa86550c9e16ac0ef468f8d1e1652615c75303f216dc3304c298a921d225f3c54f092121f65f3887d18290e6e21f820f01210e661cc857f0735309e216913a97ff10d428e85888cbf1d4c32f4beb828e02ec09b4bdb83de19725ebc75705721a1c3704bd586d608ec0e04b9185f21c725c4c5970aae0cdc3a487470b4a42b25b3c4b30a9a10bc2c44b398bd61962571c56b15c60482084c141006a145c0844b19827a0bd4019810895bb119c22b4abd855612bc433c56b10ce0342555c7570eaa16142c083970cae32a2521d0bd02e128b62d185d893bb227c3ccc8750f3127060fd842b010926be22780f88ef716643fe44738a321dec23944db827e0aac25780d109b61b52408c51905f220423dcc8750f71217642e8add1556039c532485d90ba2ca406e8c7a8f8734fc6d482cd1af11df63be87c2919b1d6c3ab88b58b3a184a44dd0d90cc1217607080db16c1215e6b58de104c636ba411c2550381206e1b18355051a16b41484811820a1dee3dc877b11aa1c7a401c59b0ffb16942ca47f7891e0a1c36147cd85f214643d9c13d02111ea63ac87550b5a0a1436047a791721e9a3cbc81106951e565ea834a8eef45341a5406d8eaa1d6c3ab806d19c11dd63bd885c8ebf22f413886978efa200a33bc8db0ff9136e45d81b190ea1ea2047c1ef0cc101b63ad87590b0a16041b1808f072e01b42cb85d70bbe136c2d391510b0216141cb81b10caf0e346c041b18eb21d546538d45184d01b62c08585072e023c020875b0eb21d541b483671746328c6538c950d2e33a46ef8677184e026c04c8ab9145a0aac0d88ba103f200344e08093012200a486e806b00da))) (q (q (ReplayFast.packedGroup 6 0x1c6a38fc74f0e3d1c5e3a787168e3b1d3c38e465d8ea619723f1c8190fc51f0643a87c08007202c00147f390161fca3d1c80b0f451e36405878c8f0b202c3c247a190d21e823c5c8690f151e0e4348782908f2274423483f913a20fa3f3c89d0fcd1f8644e87e090c322e44304859917221623ffc8b90ffd21964678864907b233c41e4805919e2012431c8db10c5220644888a48f5f22443d74789915a1e2243bc8c3110d1e06461878090e322fc451486f917e22122c6c8810b1915ae43b856a90db21c42b5486b90de15aa40ac86d0ad5204e435856a869720541a5477190260d2a001c77100051d863b0800297571d6c06087550c9d047609d811c823f04ec08f4b83829e41da10cc14f043105c60a6817082df05340b74121827604820bec5f502f92dde2138c2a939b15445f549c38a8e309a4e0c755185126f63ac9122905f05044e048298ea630f240bc2b522a1024e0a48092811b0524046408b8292022a048c149012104460a28110826f050c09b4133828604ca338c75b0ce11b963ac86e48e931d543a446e38eb21b8a370c7590dc11b7e3ac86de8dbb1d6436e4131828604c209ac14302691d1e3aa87468e8b1d543a247278eae1c9a1cdc14907352036184912e8fef0d2c2b59135102d1f9608580fc8fb320341a547d18696206440b47c3829a4232222c47b088910560e58f92881f10542b8840e8ef31794660474b91b61f9235ed0650f8d17860a68a4280db18ac310806c89b7053c849444589a242d21b4c7570eaa1c2a0bec7570eaa13f43844173a0ca1faa0aac481070503061b4817d0182136c22285b10d7903061b4817d02aa17842b9858500a6104c1b3817306d2164c1b1874b17e21de406085b103511de62c987570eaa0b74385474b8eae164c2c7875b0c260d741aa85e10e960b9411283690d7a16c4060815d17c91d2e0b985930ef11af61b38c2306d118d65a28057139917861b485a30b56317a1b4c3690b4e36541b48b770ae616140aa80530b56104c4de882886d30da42f0844509b705cc2c987570eaa0d741aa870b0e1213ec16f444582aa11145fb85730b0a014c209836706aa077c0b985930eb61d5c3aa836306ba0b8431a8bf1105e30246038c0317da136c37685a51bde0a3c5f0463586ba0d541708155088a2fdc2b9858500a6104c1b381df0f86270c5f645e186d205cc0aa80530b261d5c3aa85850ae618d420986bd17e2030427d8708818315cc2c2815500a6104c3aa836706aa077c5fb882f18121d5c603875b1806136c2d280c11b45136e3e88d6a818315cc2c2815500a6104c3ac8c050e960d8c1aa869d17c22f242f082950fb23004053821d01822f7426d8a108d7b055431a8bf70ae61614029841306ce0d540ef87570eaa0d7435e8bc10fee0b942d2822704b2270c6048c0717da1f643768dee938705544decd8107ee36623ecc7570eaa30246038bed0bc21bb46b98b851b951af60b985930d7a1de68ab8d608d7b055431a882f17ee15cc2c2805308260d9c1aa81df0fee16946cc8ca31b4518d61b484458b4636521b4c36706aa055402981df06d218d45fb8c3f088918d62d48da286d31a742d8815500a6164c1b48c2d0b5d0da60aa805313862f040b9869d0b0215cc1b48cdb092e36a406481730b622f3c3bc84f917061a845d187590eae32943758c9e86d316c41b3835502aa014c0ef83690b0a0d748a482e5179e36a404884450eb21af43ec85b30b6e18d23ecc6bd0ef21d643ab87d913792dde2d38bce8fb31f642da86ed173d2c1636586a890531d6c5bb88290b7216d464248298eb61d6466185b7190d1f460aa882f02e6164c8ab87590eaa16bc6df8ddb1bc6373c30f86eb004a0ef441a88c310521f441c1908f08de096436147f78ae616140aa805308260da48a481730eb21d542d78bcf088a376c5d58d43160a04543fb8d3697e313e41e54be197c22f263ac875518121a846024bc182e6164c5ddc7570eaa13dc3844af987062646354882d115f2244457415b8296056a463c891118d18d657c8057132117863ac875518121a7c602417382e616b443e815502e616ac2b980530b0216b4248836706aa078c0be85730b0a055402985ab082617842d38bab0b020e7431a45e18b5a16ac2d3875b0eb21d5465c8cbf197617846f38ddb0d4216d4621817b174d2eae6df83f71bb52cd659a8de69717016c030897c82e705540b985a917ee014c1aa836703ca16945e78c5f1b2a11163ac844496ef1d6c3ac8baa90fb2fc46d147d98eb21f645c548519b7e378423d8dd4905f2eec5e48dc082e705cc6d14445905e306c5bb85b316d905ce2c0857309220554029836706aa077c82e8bc117ee2fc443e82590ae616140aa80530826164c2c7875b0eb21d5c3aa8c011826306460b8c150c4a35b46e08dd702e60fc43eb8dd110d20f2c42884c7088a116c33a86931bc92fde6b081cb1b312f062c085730922168c6458c5f17822fc66c8847b1b012f066ca86358eb218d45e04be58b26163c3ad875706ce0d740e083e10c212eee1fa83f71b6d2cd66e0847b1bad18d63ac863519a62eea4decb3517ee015c4de4bc987e2374210dc14f04352f0e461882906fd2f0631a8c990b6a2e5a3e2c15b0b1a45ac3e249c78296271a5c2d0bf20b12dd63ad875518f52dce8659058911f22b44474a2fa0be) (ReplayFast.packedGroup 6 0x378c5dd846d092221446ea8c8c808317bc0208bbb1b51010632b836302fa186c2f780c102d616042c29089072a231c339875b0eb21d542bd857308da12440208c8d192a324464787670a761b2c367861f0b6a029c3978b9511be05d43ff8c33063a09c2020c57302fa1604248857b118e19cc23685ef2112195c1b4836300da0fa430d80c10b0a0e543ac845f1bb201043658c990ece1a9461c828306fe36b441687ef0f250da62c08585072a19cc3ac857b1b9636fc6e38bbb0d9611b46a88dba86bb30a41c1406d8b0216141ca8ba3175619cc2c0857b0ae636a45dd846d092201b46eb8b3506d101b62b98581092201b443e8c8282fb17bc8448ba302fa2eac6c0417d8c3617bc06087a906ba0d540be82e106c616042c29089072a1d5c3aa8c5518b231ac3748c6898ab0fa430d85ef01821ea40be8db51b960dfc413907f20e231546adc3cd06e5315646385ef0eb61d5c30b8611035a167c62a8d5a9b030d8c6c085e51b31360630d85ef01821ea40be8da8818303043ad875506ce0d540f081df0812193a6a8c45f19211e4e2b9858109221d643ab87551b760e2c6ec86cb194a32646488ca70cf61a9482a417d86ba0d540be436988be32320bec36902fa0b7a1b1c8c70b02161484483950bde1d6c3ac875706ce0d8c1ae83550f26167c30883cd17463654846814f20ba24d488287a90d96368a3c9d0890eb61d5c3c98617079a35445d18d9e8f2742241b3835d03822dd41f48d8117461e4a876c76b02b5437e863837e9b3f052c8b748cd8956078a463c5ef0eb61d5c6cf859d0c220f8446680c106ce0d7485e81c08dfb231c37e50dd839605ba86cc0230edd435e8b68374a17b167c2ca50af91822052851c4d10899377e87980a09bab375422f8ddea137098442b50938fae1d8c1b9403d803a00f23c4c01d0f1121d630f858c8e2b07bc43a8895113e228446c87d110e61c5439950858f8e417c0b84c9d90ee16fa5fdc76d02e10ee61dc8bc3978620d23c9cd510296327230dc7590eb6030430d8792933b430c470479397f616042c28395210a15cc3c9840b13392fee8428d9896eb17bc1f083c68f2742243c985810b0a0e548428d99133b2e8c3ad875516ea26745fa862517f542362c6876317460dca844c0c10eb61d6430dc5850b02165c30d47938f260fa46c08ba31aad35ae1c58d5786e635263fc837e8f2715cc2c29085082617bc3ad8757079a18442cf8793000e35ac6a481911aad35ae0c481931ad54216060875b0eaa17ac32847938eb61d5c1e6861706ce0d741d085ef0c22167c0e0908500de00a42c08585072a014c5d18792a10b0d9c1b181aa8f271d6c3ab8b9b173e261c2118515105e0f5c41e8792a0ef17ac32750758bde0f1a837c2b30dc541a608883050141419e28d8504a0c711bc22a4def89f6115a6f5c3850bb537a636486a89bcf0fbc1dc4de588f60e0a148c2ad0521378601f878d1075376e460880e9ba711fc2244dd188b6131c22b4dcf84c605c26e1c26b02e137062378db788b611526d9c5a30b29114622d84509b5f13ec22c4d9184ca086a6c4d05f02dd35e618181fd06d535ce1fe90cf0cbd35c62f881d9220535be36585be9adb117c3414d6784c641526b1c6cb0cfd358611481669ab3098c669c171030a334a6a2c1670d32061436481710d52350e45787d499a7334c0b34d3f915e1aaa69dc25902e132b623f8cac9a6f11ec1c04d35a24e1cca699c837077534be15a81a89a5b092c0b3424d833e09346554d2788de0e0a690c259044534563f787689a1f1c3c38583311381340e15986e088eb0dcc14bc76b02ad0a4e14b834f05250e261c48475070133ae0c8817099d3116c84a4ce388ca115a66fc4e309da162266ec08700912f5608587e501f2027c05182d505b6050c5ea4cd7a1060dca449c3f11125334e1149054998741d41dc4cc185ba1f921c8c391226132ee37085de997316642ca4cb184ca310a656c26b016d328e15587f6993f06240ab48b7916e322e1f78382990f09ac82c4c7d8f3a02da63dc7c1069531be26383bc98cf41cc1de48098f822022632c84710d9317e45b838098ab08b40ad4c53896a1b82622c4c708992016402880e988708b482a4c3f8d5216e40b84c3d871e0e02616c6cb0d012cae595858c98570e04614d0b10891309e3b78c238fe2415260dc2d51835307e21c809098370b6c1b54c1589860282609c25102d130161978136807b01f401e4c01871a0e025fbc24917112fb623d847f1dc12fae0c9815697cb07bc3cb4be1a13e1f2a5eec449212241525edc1c30cb6194a3c4c07d0eca1e2401e4bd5856e0daa5e7c28322c92f2622f844897831f9c3b84b918216013a5c4c2dd04492cae84f8448957b1d84555d065070127c68538448925b1ca435348db89a61132467c3f10705230e08580a2917f197445cd0c310d91f160a587c4915b0c0c5ea48a5827a452a451c13f157911ce09e8472913b1d3c49648918eaa2e22408c13d102101060208aaa910f27c45954885827a437243ac75317b521a63a78b9085531d44154408f8ea6023a40cc75922a5202e3ac91188dab1d4436a46d38ea21b4a082c13d02091cc63a687308e671d34399472f8e9a1cba368c7510da11c663a7871882af052c0ab415982960562042c141010919863a9866081a304fc068471b8e9e)) (q (ReplayFast.packedGroup 6 0x45c4045808d029e3ee449c817902ca06641cc8179127245c40b28195029e06647df838f051210f41bf882720e2356c026443d927245c40ca814f03323efc1c7828911e23a3c02d817712350a260a78e8f012210cc8d083f116ea3eea0bcc14f1d1e24e48b881b302f2466c02280911f7e10f4219838f12620fc47dd85f3078d05e68b881b30372053c49c85ab233a44140ec80091dda05e40c18185033205747df838f05121dfc48c882711de23c41c080d7015a239a144c14f1272002477680191222006a0bcc14f12720024776913104b205e41978289096623a47e288eb07d2120480288f5002636045b388f0a30f1dfc00c49198f061dfc44588270b7a0dfc32d83e9230e0cdc32a4911829e24e48b885ab03b212cc0cc8fbf071e033449c8179014224441bf838100b602b448c491188b601d603a882691e711f422444b39272053c0c1800904b20cbc1448eed230e3f1424090052112003402b8910811745c449c808b231e23cc8bb919d036a12ca800c45b013d12ce0a78fb91d1e3894800807d127202342d585eb220a07640c18009065e0a241988eed11d23f14328842f0902198c1ce84b311e9467649c90ff22e1463e0a78fb91d1e38948b88939011640040cc839891e705948b8408b811606541038164811b053c7478fb91f820fdc479918f233a467c04691a1887a10cc498519f927245c40a78385071e3efc0cc85a70736176a8cec93922e2053c8cd8fbf071e45c403d814f1d1e3f041fb837f104e1dfc0de8165030a00628cdc1990b4e05941cd81b30bb6466621e8090a32f10cc8cac5470825464e08580f6a31f167c8b848f391e6053c7dc918f1f7e0e3c0a78fb91d1e23cc8c78fc107ee464c1cc8930a32723cc8b8840f23230f840de804ca31f45c449c859b033246360de816491e7053c7478fb91f820fdc49c80011c4a40041c2837f104e20ac3bf847900fa005c4798065085e104c2a688f5015641760048eeca00b120482e500180fa0e344784945928a3a8e75183f507ee4002751d00b07e24012750c3370aae04d248ec45b014123b603e88e711e2004c47548e991da241c8c388e891db2474476806111e5247602b9187123925167528ea107de3a8a49cc14f029a3e42497c38b06e5248e49789470dda2512490c923231a24843188938a31b189c312891c927b15243828744924724f44a386291245462e2a983310e8946261e98372a30f016c02c8900a30b21c441951838f0220741ba518182d20ad40b2517f87260dca8bec00508b2115c2588496a2f701f400c5179a2c20062801c38d200545de0b2830302cd45ce3f08806a2e3052c0a78f64a2df1b04363916b896a1b928b4c5530e8d45863c28824a2af24ac4a186a51295454e3659151a20616fa8a6c48b08b1452e1c58374a29313dc22c505d8706417405a514787ea0ef28a1c9170b6a252a89fc2b306ce1b9289ec27b06d544ee28e83e68fb70abc89c40c7865e031c2a881368e971d2c3ed5139840a0bf41b551378332169c2ee513583320592898c14b1a9a053c6ba90f5828a051c87a512f90f211b2896d0a5089544a623e90b4a24f0b8407b5123828a051c04f51198c26185418385290e4d444e2188643040619c2887c38b0b7a0dfc881d0c7111543362c9858f2143186430984370ce142362a88130a11302dc1c1905d8f4620c26f1c4b11bb315342c44dd78b521cdc35f4dd58bd2135c1de46a3a0be41941c086a302e12fee0a6826117f5372e2fa83c89b8f0acc68186e50d6a329a6dfc6b71a0536ee25a86e29b6b17c42d18cb89b5b123c22a480b857a202a6d4cbd3035d17360c885bf0af605c22e4c5cd0b91041e08380d09b47130c3724d9f89ee0f226ccc6630b46365419a864e9b2b168c33186529b0315e42bb856d000e124c6bc8d610a42149c22b4d798a3a148c22b4d61809e012c10380909aa3028c04f82b721e5337e3318614994f17b48844041808235e25eac04117a932960208cde9837010460d4bff80822ffa5b3c04116cd22b602088ac9933010489f4c958082450a2c4c0410b110dae020836a99230f341f483c690a321445af4aa981ba2aa2641c01d0edd31ae1bb8763114d31a6341844b213e229a5f0cbe10895231646286fa98b30dd462ac76b02b130e60c281669867150c191914697870c8c3994bbb88be27c25cacb9506ed27a652d80a913d1278e52780ab13c52eae46c873295772aec59e80db18d92bfe27d80f895fb292457f80e115f92e8e1d587a4972b052c8b64b35829a31fa594c19102dd23360a6848104d6290a463c26120a921f63b1837490a331e406d8ada8f571e3c03347a9a0fe05623c9c4d308951d9e01383bc8eb7117c1ba4759a1021d5e3f79054852f0a5c1ba47558452230a397c115004603b43d580b68dd313e41e446cf8dd62ca232bc46708a9186e1f88bc322c51616237837c86f71a7c1bd457384c62e120bec18b02dd01b684c844a8083010430d85850ae601b40be861a8c3f428410c4581a19a05ba2bdd0c111190da600381e286cf16742ca436384b208a41114355830a35820bec36706aa2332060c14b21ad01d6838837480db17ac5d58075081901063ac87570eaa16142c088c721120e540be804106c62e8c6ca8da30d9632943748ca6808305f42c0858521120e5446386730bde15ec2b986570082) (q (ReplayFast.packedGroup 6 0x1bd429a831716b6298c17687191196234c46c90c30e621a7437185b11052297c2e891d696b7051c0a291d295af050c0a28ad701b62d6a4dcd1e90b060d8437189fd029217442e791f1001a004c4dc51f18286051453980db15e947be8f7858306c21b8c0a489b1028e28848e6c5d1239947be2c383650dae19c48f6c5eb0fa531de2ba83530e8e1d143568c2f8bd60d9a586d1e9161a31da428d1e9028605144284b5da10e05c2586c143028a2d72547d1e9028605146178b0d01ba2a3a304c5ed0c1216528f5c5ed1b6547a60a1814501f634f28f3c5eb0cc6168c32851e58bd636ca8f1c40921c547860fd865c917f07ec21588be994712bc65151df8e561aaa8eec5ef07c20f225b0c24904491bc62cc86d70bb11b3e36786f10dda2d82367c6cf1641476e460871ca3b3003c52951d7801a291a8eac5e30f49470e0078b1a95d7003457551a9801a29a25e1c5431785046e08d842b03f61fdc1a581030f3206c4417811501a1046e0fd811a914707ec25782ab05f2228c08dc11b023246a2451c2f90a3210ac0fd84af05561fdc08b88a29bdb050c590814506460c6c42e86b1185d2f5e2c18143054e0a8c57a8b0b0d1a202a396c58306c2050c47288d70e621a7437086730d0a4752357c5830aea0d841a986af0dc6470c370471b828605141888317162a1ac442e44998286051406d86b110ba05244bf842b05d6160c1b0813917ae1b8c68191cf16be1c342d886731bda1c6c46988d5218621cc39684988d63160c2ba836106a61ac437191c31a05475638d8b5ea34b05140a391a4a3a71a1c34280a495971a345654adb8286051407380e10de2298a56cc149028625d40fd8b22954f050c0a28b2501ba2a9a554c143028a2aa24f2c143028a051c4f280dd13e50b1e0a48139028a051c5518adb15b225ac4f58ad7058e0b2c3a782ab03f610ac8e8c7d1114219725aecad901b62d728e7c0db0a322d7a4fec143028a051c4fe80db13d547360068b8ca3471eec3b84c7b81520a7463d8120964f050c0a286f50dda2142375c143028a1bac554caa9164d08861428223050a17c439b82210b561b0487282b9239e468c38482d923a247343458594a3a3151415c84b50b56060c00481d509260dac2279122a39f16ac39b828521ca1b0425a8687194e1b928e6c5ab050a1cdc36090e5096a1b942f885cb0b29468e142822684430b4c8d183070441472e8c7883106fd47261688224a38f1eb40754c5f8716317a8e2c5210221470e3a28db50e91470615c868d0dc9024e1038092a37b12f423651af8046000a8c7c14d000545762f68710a243463c26a9120a18b0f2421683caa17717b4390870ea16321dc3e3463b8c7610c43384de390760ef23f6c7ed109a086422582291b8b116c05147db864a05a43ed8caa9a7310b46bc84591bc6115a679c373074a0dfa404c463090e114a3b9c2d90502089a08fc315059e202408f402b898e15f42ba90c5088200ac28084ff0ee605140a1915b1aea05140028d2b028603dc16180071abe25f46be4773a37200ae0a4814500560efc0258cf30ee501b6036882c9a6342ec4254cf9870642c42234cf3800a35f401583e9218a131c85a847d1a5500ae6988583218a33e4002836519e600ac1b080070352161c1ce8d389b3b1cdc8ae4d398b0611042ba84931a5635f423e838f0292051c4db8a27001a2e5a698ccf30056364a692c2c3043133e65ba877299e705240a283c10be612ac0258772895705240a1836506a612ac03c402b9b3a2dd401549ab8922032a015d0c50292050c263877300f2070c003802a8ee746f467b402b800a1dcc69c84410b0615d4248802b089a212c8328149028e0e04008801312b11dce1a98361052a11042c18575092205240a28cf91b8a34c46b2847f04d646ba015c4410b0615d4248802b1b8a34c46b2847f0ee605ba015c35306c20a540a48d39089a212c832879d20be05bc6798d2500560e044d5800f016934e623d847d1a7136761e383cd0ef6431426390ab1b3946fe0a2814306b60d4c89351bd803a342a015c149028605140a3802a92fb11f413084da805727a4015897ca35f26ac0158a948d13115434486bea18b46bc0a481451b1a13e469e801f218a33da8ddc149028a01228d7d1af237336140128d0aa36f05240a2804aa35f46bc0a48145009646ca8dac6d70d2946ce67b91b1804236128d7c007079a05240a285870afa0f9c02481ad037a46ae8d587cb0ec60dcc8d6c38d1af946ae1b0835b06ca0d4c6a68c9f22011ec6082811d0f7a1ec28d4c0d10f4e1e5a083c3390676041c3d951a78b0615d42d684969a2b345410d51a588b602928d1c2d30e1546861c986cb06ea23ac2df519f837a05a28cec2452281466e1c688cca31f1354226497d92fa02a44ac4db38b2e36ca8b8c3f119894416156911ea1df0fdc8644de78bce379a24cc1fb0856197a24ac4990ade1252852c057063e0482435c3cf07a221aa802c2af03fe05d40d4493985561b4209ac557026d031e063822721de0ca409a848d1271031e19780c7026a24e62a5845892631354225491b8ada15e42084919837606d41b54911836606e41b548f1889223be852837491d71d8c44548e7a2f63a3a045c939000e022a259c7210e1510f612a81668513169c2ed41798b5a1652046c5f308120f1a045d1710b3e) (ReplayFast.packedGroup 6 0x40e8f48575028605141a986e70dda217431f874681b747a408380db028605244bf89fd02120bc408182cb05d6473c4288869001e2cc446990c306262c1c1888b15001a2bd480285b10ba620a456b42eba3d2041c4fe80db02120bc4081871b161a12bc0a18145062e21741898b0706222c540a4897f05d615d409c8587068a2b5c215834715fa183c59e80350a2e126444f8799108221cc04283d707e6014c1d08b410c9a104224cc149028625fc215836506a619848f085b50c3a2bd41fcc17503c10d1e2158033035e2f4c44b8661001a16c48028af4868b050c0a4897f028a180c3028b3d00a200d467b42f18292050c8f4810701b625fc0a287530e9e2b5c5af86030c0a2cf4028803519c904260a4814323d2041c06d897f0aea05141a981f303da07ec57e8b0715ae17e43028109023719043878746821305240a191e9020e036c4bf81fb15ae05140f98afd0c0e2cf430291cf10a20bac367886911aa1ee40844103828647a408380db05d627f409c814506b615f4081855b0ac2128c25484af095a2d4c5a68b0d16621abc5eb885d0fa21cb43738b270d0a1c9a081c14323d2041c06d89fd028a040c14e82ab05462c545868b0b0d62217408d8851239e2c9c43488d511962364178853b16a61adc4dc849915ad0bc60a4814323d2041c06d897f027221cc215873115ae1a744dc411b86b615f43438119a2ba1c9a081c149028647a408380db12fe0bac4fe8583027205142c387710fa2203c86188d721b6003c5988119001a040c08d87f7239e145c55d860315ae0e7c2d8889a823747a408380db02862bd4598814912fe0bac2c383650ab2046c32e8ad70ba619c417888510e3a1b3c31f864119522d02178c149028647a408380db12fe05143028b1915f9046e029814323d2041c06d85750b0e18741fc84131681040e09c810705d6203c08c87d111ae1dc486187bb0292050c8f480db12fe15d40a28353020602142ac8033006a2bf455d860f0c0e214456b871d23c21b9c367861d0e8d04660a4814323d2041c06d897f05d60514212842b15762b5c3038afd006636a2083d1e90292050c09c81450b0e0d940a38b21144226c4178810702320d145868751095e17242ce90bb18ee2174191811b18ea0d1c2d886710bd6190c638863b0b29190e09c91e902862c840a489b1028e28841a28b0d0ea212bc08c82f1028a17242ce90bb18ee2174191811b18ea150c083841f00b2040c0f98bd10c0a214428c887311aa1c7a081c7710fee1eec08180848b93051c5108345161a12bc3a8811905e205244d88143164247a409c835b0afa190c63a88a3023631e418f831b0e4e2fbc54785ed001a003c5c68c630b924012321c143164247a42ba81450b0e0d941a9864306460c7c42e8bef0c8219c43a387490f6716946534643828e28841a28b0d095e1d4408c810705e205244d88139028a161c1b283470b6219c43d987d10c86235c5e880331a02014430188510f6b146438f47b3828e28841a28b0d095e1d4408382f1029226c40a18b2123d204e40a281f303da2f445f791f10c0e19044288c6d10ba146438f84250a8642ba1a3c751113a1b5463c88bd0c0a1f440f98bd0868b046408382f1029226c40a38a2123d2160c1b081391bda0d1467686e50b62226c3d98c74868b47a46f68119020e0bc40a489b1028e28840a18b21027205142ce90bb18ee21743a6834518ea07ec08d87d10ac212a446b8c730e3e1a1463c43458b3a47ba08cc10705e205244d881471442050c59091e9027205141a3829d05560a8c5478b0d184a1ac442e854302321a1c346885118e61464254871f08e62354019803510e62f4455d842b0c0e31d208cc14714420aac586829d151e0a9c5c683450b060d841ad857d1032371c63a872711422142083c35b0afa19cc0838c790e4e17b40a489b1028e28842c18587001e318c0068b8d022f17241cf4107829226c408c8bd1006607cc0a38a2102862c848f485190f6a2c3425782ab110a045c08347b58ce605244d8811917a207cc4508c75028e28842c183610f67473437241198ce60bc40a489b1028e28840a18b2123d2160c1b091f110a21d3c28c8643068a07dc0fd8b8d18ea20643038b0d18da12bc21280350f6622943da81190f4e0342321d1f110a214640a489b102862c842ba8587114231d43038c6d084a00d43db87bb107e02141eb805300ae01641d08bef18e2190c20847b7829226c48f88851114231d43038c6d05e21edc08448a18a321d3c17881491362051c5108143164247a42c1836102720514451842b161a1b946f685b11052228486187d1001a0a745c68a8f10161ac4631885d095a150c43651f185e205244d886050c1e31d463680350a2e47c43db87b2a3e305244d8842b03f615d42c387bb107e430c41783d70cba014c1fa83a10c3a104463842f185ea0bc417c8c7917a217f461281491362051c510836106ca00340078b8d18c605742e481aa913707ec215889a98ef15d41a9874723da1d1245cc42b117220a241ec425006a205441e83d68e3347a438c90bb0ce6050c0a2814718ee21748e98143028a294419185370292258c4f2858306c22aa4375850b0e2e232c46988d921861cc434e86e30b6220a455285d123511c6685d867323d2160c1b08149028605140a380e101ce25744ef8c7710ba))))) (q (q (q (ReplayFast.packedGroup 6 0x37463b885d0a6a05244ba850d0ce602044f284af0ea244c409c80df084a20f443984d707460ea445d893906f6372206fc07f23d2020c06f913119ad020e8f4807f13ca44c40a48143028a258c52880e5001e020c2848cd6810701fc8f48143028a2944898814912c62794072876f001e003406d859d217631dc42e83230a6e19cc04082ab095e1d4409c8083020e22ec45e88730fa210942158aa1154a181c3018a7c820f222c15584af0ea244c409c86d50b7a21d445f4083828a05244b191e900fe27940078a9f001a29a40a18a5101b6167485d8c7710ba0c8c29b8081095e1d4409c81fb03e607b40418aa514f229fc40988730ba6181433b88d515520aa40ba40db828a01fc8f480db01ba041c53c814912c6045c55285370102279425787510b0604e42c3800f153e0464554860f1542142445c85b1073d046603f91e901b603740a289e50292258c0068a69020e29e408b8aa5085607ec29b8081055612bc3a8836102720d9428588b90ad604642d887d103560bcc0ae8a8a820f01fc8f480db01ba03944f281db0a1205140a4810712c5076e0a4814500fe47a406d80dd12c6045c552842b03f614dc072808113ca0aac2578751226204e400688bf1172204c4398a690b6219dc08c834b05de05d453f86230f4905d603f91e901ca02044f282ab22620d841b281a9200a1dbc0b58a8f0fe202a410c826c823302048f4807f13ca12bc0a4814501b603744b18117154a1d4429b8139117216c40068a69063e0c6c53f9005151d045e0a2807f23d2036c06e89e5022e29a40a4814512c6160c2c3800f153e174c1cf4117a3d201fc06e81450292258c00689e481b747a403f89e50292050c4ba80db15d5040e2da882881b7050c0a4897523d205142c3836501b62b640f981ed15fa2c043038b1d084a046408186410ce1036e03f8143028a2944286814912ea02048f489e5055612bc3a8813901b6217429a800f1636045c0ba8119084a10ac20f8b1d16462c7c303860322262bf45548b0105ea1c741908dda823347a403f8143028a21740ba853514a2143404089e5095e1d4409c835b0afa21cc46a886902322aa20bac35b0afa1b9c39386ea822f050c0a48975027216c42e9817481b701fc0a1814514a214340a48975010247a44f284af0ea204e406d81170b62040c0bac8b91645040e2ba83530205036e8f4807f13ca020406d8117828605244ba85830b0e003c1ce8b1a81b7050c2ae857506a616c406d86611646040e33185c3194e1d1a06dc5b10286133c0a28a510a1a279415584af0aea0d6c2be8353112e2264460913310d21b4c554869d0e4e47ac3a4408180fe47a42c181490286051c04080dd01c225d44f98b250206036c40591c281b7040c03f91e9010203740a180e1164a14340a2858706ca19cc2ce90bb18ee2d6c42e8aa90a6a1bac17c871f1196236406d833d15b21ccc2e8861d0ce1036e339808123d201fc07080dd02862c945ad8aa905f2143438f88d32186232c46c81450b3a42ec63b885d0dd614d4081814912ea160c1b0811706761cc434e86e30b62174406d86611645045e339808123d201fc07080dd02862c945ad8aa905f2143438f88d7028a167485d8c7710ba1d3408181390fa2045c18e8a8e822f1d342ce8143028e27cc0a489750b060d8409c836506a6003c3e88b1b0642175458086e302ea47b40f0410380fe47a404080dd028603840a389f302922bac4ba40db885610a459185cf1635020603f91e90102036c4f28149028a46a44b140db80fe47a40a48143028a051c073895d23ae277a040d1e900fe02042c187191016036c0a4814513ca258c0078a9e81b701fc8f48149028605140a380e712ba47644ef40818286051455380e714c101fe06d810323d20514551814912d607ec56b8145029225ac0fb8a7303da2a1c0f98a7b028e27ac1b0858706ca003c040807f1566174c0d581a90ce206f40ed8cee8207040c0a280db154647a40a18a5d01c644c41ad857d022e1b9c393859d18ee217437987a4822f051406d8aa323d2050c52e80e3028e27ac0a4896b22620034539876f0f96045c17482e714f6055c546815d1a99045e0a3814501b627ac081814912d60034539800f15660b1c58682ab0ea22a8c8f4814314ba44c4071876f062a160c09c85870fb21e5c46c9133059617b408b42cb828e051406d89eb14e62acc1638b0d055612bc4458aa30286297418a91e922620d6c2be87270ce6167463b86d510ba150c39988750b790b1e0a381450b06474c40541098d5a1652081c14501b62a8c8f4814314ba038c42881030a2a051c0a289eb029225ac083d131001e335a081c14501b62a8c42882ed0e9e041c0a18a5d062a051c4f5814912d647a409c81090dda21740818ac300b2150463d8ca3152e1ac458641038dce15d41a98143028a47a442880db15461bb442e87450e8e16a430e858306c2040c3228367058e36cc3724109828a036c55182ed0e9e041c0a18a5d062a051c4f591e90b060d8409c871d1196235446b88d90fa20a7415582a3152e2c3454686b110ba150c39888730d3a12a456586e0820f051406d8aa30286297418a814713d605244b591e90b0604e41b285670ac61094215841f15762b5c56186070bee180c4288a7d02061c7446b87d1054e0a741558a73152e2c342e8863b227d) (ReplayFast.packedGroup 6 0x21d627b83f910d334e41e5465d8cba3a42431d13f10bb12ec22a4851829621062c6883d8ec60b1a40cc6c91bad20460a58b9517464272405d07f0fd22e0a3edc79d01690eae1d5844a8f2f08b4463465d8cba3a6a38dd0c70ec633ca32ec5970cba1c6c30e8e7f029a39c43cb845b1d261f6c2f48e9f1d2a3a5c6f7838b08aa398c23787f7804e2af23edc14d110621ec82d88771d2e062c1c587b782b21e6633c85be8f2f3a4c74b818b07161d6437582ab052e08c418c81028e5b1cb47344759871605f43a5ca2f06e91cb60d68b90842b16442c787ef11021a0c34087130d921c2c36082c304b2085238dc5970e363a6a38fd18f11051c6e22f8e711cfe3a4c74b818b0dd60aac116825904463a3a38cc5e91d3d1bd62c687630d620dd2367c3a9075a182a35dc38b21ad1ade26885e92139197674886b70cba39fc74d8e7116ea47741ff84051d1e08b437a845b0d763a5427086ce8deb165c378ce970dd7062c1c58c588dab165c5ba8e7907d24322367c589090a115235dc147028a029235cc46f04b21b2436246b79d2219342c883e107920f1c26383e90896212c2cb906506fe1ac61c58e968d5f0e340c48c588d3f0b3426a84da87bf0f7c2c4468f8a0601fa343c22d0c3f0b3426a861e8cbb1974111822505021a1c3428e948d0f16441f083c90d0e0b9427c8e948d0f0d6417e82ff01b716441e380db00a11a1627b91dc8cbb3a4408c86230c9b117c74d46238c4611f472c46238b22188a325c853126119162638643879a0f2231fc45f0c471124425884920ca41c41bb8c910705182e427844a820707a40814609829e1d62302c753117117f60a088be8bf7053c8af45f9804a45c22fbc14b20f9172609d8c3283db07cc0f645c3829e46ba2dac5a10fb511ce0a5876e85530be423941ef8b460aa20bac1fb02e9037e0f780de81030bf4040456b8b5230ba2b3c2af2209158e2f887d28abb00246c045358e9e204228bc42b23c1069e2d286f0834b069c1af81a48a1717c46ce44d98bd63652267c5eb1b3112be2cd91348933009c6ea44258b3644da1fcc5f51b3d0fce2d58d70873f051c873437b8a3221a21a5c59f2319020e1958082868f12ec8e043458b3e467a09ac33702690cf615f8da2867712d46df4339865624f218ac38b05e31a8c2df42eb88be0b2e69b847b18510b1e1c98374855705341c581710fae417c863876310f60dfc1d2836e8553198c2ec41f787ee072c5c241db8a1e0f5a0bac42b010a27748f0411b89020e0208cc2870445045e28f8726820f07f40ef410383a21d2c0d740e183de197a06fc6290cbd036e219809081071c142a4874681031c1c170407f8aea050c0a2835323d201fc04180e101ce037c42e8103010215642ae853314ae036c53182ed0e3a234c86181070e8e17b43874107828a05240a1895d0c3a18fc8f08a5e81b7050c0a291e901be217403f808301ce038408180810a66295c2988a5b020e05244ae80db0bda18242ca8a550c162bf4028803719ed041e2ba83530c921ae43a440db86b615f406d410386b615f43738adb01b71c9c2ce8c768103050c0a291e901be2174040807f010603840a380e713be12bc0a4895d0ea215d409c8353020e0ce41888313149e292c0ed80db14c61c7446a8873084a10ac52a8a5f0bee046a06dc0810ea247a403f808301c2039c0a18147028a277c25781070672037c42e8311149e0c4c52581db02ea1f8c19e814912ba04e41b2835301b621b4861811914aa07b457e860514be22fc081811683db00dc0d7411981b6050c0a286030232297a0edc143028a0d6c2be850b0a12141c5318a5514b217ec0ed864b0c121a3c39341db8aea0d4c3a387490d76182208cc1450292050c4ae836506a6040c32e8117948e18741fc4107828605148f4808100fe020c070814701ce277c15584af029225743a885830272161c08b811915fa0ba40ba850b0a12298c52a8603020e297a0bac8d7028604e40a2856b0e3a036c5314119828a05240a1895d027204642b58425085629543038a5e8233050c0a28174822f02048f4807f010603840a18147028a039c4ef82ab029225743a8813902322bf408b81758a161424531860f14a9045e8f48145028601fc04180e7027202043a880e1029225740a389df0556046457e80df10ba12bc2ba836106ca0d4c08b8a6301b621b486185fd0c0a182c52f81fb117e22e408187f70c3a16c452382e70e9229340ae85950b5a068a08cc2e903e61f4208bc08123d201fc04180e10286051c0a280e713be0aac257814912ba1d4409c82ed0e3a1f4446a81fb03e621cc52f8afd084a181c52a40df810247a403f808301c2050c0a3814501ce277c15584af029225743a881390dea14d418b80df14c6142c176871d11aa235c43987d1084a10ac0f98a5514be181c57e40df81060c5c03f808123d203840a18147028a039c4ef82ab029225743a885830272161c06f850914aa180c3078a5f15fa0ba4083c89b0b6216cc1ca8a5281bf47a403f808301c2039c06d83170a6a1bd40408143028e05144ef84af01d21d4489881391026236443187330e621a7434f8a5b01be110426c85e70f49037e2c185750921036e0a2814902862574212842b14aa180c52f408380fe47a40a4814313ca020c06e8975001e01fc0a1814523d2036c2ce90bb0106)) (q (ReplayFast.packedGroup 6 0x3a52326c3c70a8e140a155c64d1d221b5473882ab1d2923be14281828dab08a42cb91dd098e1b547398eb31d5a3abc4f9844a8dab47742638b7507d2165c36a88bb1d851bc6479838d11dd01b6081806d0de23a4473f845b08aa11bc1148e710b2e3a5c0c5838b02b21af41c049b185ca089a378ce910de2040a243c2290d5d01b6243806c90831af41bf46f58b1e2102036c1030452165c03686f11ce63a047568eab1d5e052c0c589c702b21f2c83f909f02c20ea422546f19ce2165c11486f11cfd01b62cb822923ba131c03686f51d0a3b0c3758eac8deb08a436a8e811d5e062c5f081588dab0e3446b406da3ba131c73b8e7300da1b52311c28722c909ee8488448842b0e3462c410da1da0dda081c103021a0852087c10f009d04362cb91a508b6230c05180a1021e043419e827b0c46115422b846f0a8a002425b85050b12125c1178a5d1d221e540458c5f1d2d188e13d845b1186165c4d886231d36052c22f8e671d863adc1c5802707461e94418882519e509ee2cb845b01420cf40518b7523ba00241f48547098e1bd422a84b7092e09ec64c46f58c463a5422f91291cbd1ac641883808c473acc22f8eac87bf30044188003004e3a4a1edc32506d508c61ed83de842b188c08180090dea165c1188a51011639c453486b11cc608547474a6988aa118c22c810b1b5e13bc534834f06ae04dc89342158b2e3a4c10a8a6094a308c437a845508c608bc111827504b239c45348e910296165c72c8a511cc529a608590f30139294674983a31d363a5c74e88b309022c124e6c19323411bd62cb86f5089e47744e68e710f2a1ac24e6c6f5089e27348ee84630b2e39c40a58a510d623a3c7318e93042b085474d83a3045a3a5c74e88a9185908560a58e931d3617a4013822d1d3e1da439b821494a316442c7822f0446125c2a7854d02fe196237ac597149a294446180a30142115c086833d096e151424b8589045e09ec2828a5d0f2a1bd2530c5e71d311bd604586f51d2129762c8858f0cca1cdc1f986510d82075489e427b8b22163c5ba84f712d643cc1a7827b22d21b024e6c10b01fa03e404e8329139929561e590c51bb1193e2c8858f0c9e180438441318a9604c2529c333026d2946232810f014529360a3814501391f2624285888eaf05643ab87c8949703dc2824a47881a151c2a68458948706fc0db836a9443153420949fd8e521b02311ce95020639c474886230557165c15589b980123962311c6231d21235e89683748c47002431142ab829611f447982ab1372235a4f9c84913cb41fc838887102b20dd42dc868093730e2c47748418e6e1b02396c283044508be14282228207040c11788410e5a27944dc49eb829627724f2c9e50f2b1e5474c49e58296116c4f28883118627ac75583a31cc927ae0a5858d218e11542378c8b1d25279622d8ebb1d621154461858d08ae11bc73590c71072131c1c0802706da0eea4dcc72d1082116c7378e7b1cea05342f3858d1072230c22b8e61098e1d9c1f78e728e5b210422d872d1362052c4dc8ebd0bce230c73689dd804e1e924dcc14b08b6117c75b85e71106230c7338eb702960e8a4d8ce7d08be39da420ce71090e1a14420897f9d32179474f485188de3002420c14b08b61634863845508de2dd41f4881187063a42396ced108be3b12117c22f12fe1e547388851045e39c44bf8841029616343b185971022220c82d8b95079a327c1d1872c9083052c74185e70b2e2104743497f82063a62117c22f020639c44bf8e990bca0f841fc8e9e92ff165c358c8511d2d08c63588e90845f040c73f822f1ce208c474a4811858e3ae2118c2310f2a2044749438988f62caa118c2311da23ac472e859707123b2c08c86eb045a3a92118c14d04620aac3cac5e71d250aae4088b2b08fa3aaa118cebb1d6211f4155422f9cfe39c474a8e9b02063a642cb91dd098e112c425884920be41fc74b8d0d1a12062c0be815902e2055c0e38319045e08c43ca81ae92c7146c29183c8890f121c74d465d8746214c46d448788be3a52081c1031d210e8e01380028557052c1d18b2a84d3121c2318454820739c432e810304d20aaa463c0cd014109a6326845b04d2231c76390630296165c766818b0716290c12c826304463a9a49cc4f708ad231e326826908b6258c237859708aa3b0c49c88c712eb1e14446496388b6258a4b5c3ff07b60f1a4b1c939071a24f63bf8827070124e61c68189014222fe066801a84d3116c1348ec891472dd48ee83e9098e42d2450d0c7213e1d661c183e9188a0f2a155c45b1d16117c742826988aa028422b84b70a8a02fc24b41039142165c35888bf02063b340c5838b06ea207443b83148207165c749861d1d2e062c1c586eb0eb20a5c155823104d2040a358c59716ea0fa435888b88713165c45188bf08f60e2446b82cb87160b2a46bc3a31d71231e0c5838b1add22fe76b8ebf1d9e062c37582ab045a09641118ea89147165c2c883e116ea228c1f4847b1d9e22ee1c588b99a920dd2452c3750ff20e02299c89b103a419460043a38296112436790a6871311ec0a590810b1a2e5484c90c7088e0e2469b83830a120e1c1d1853307f6346c68b8c6491470f241e384c707d233e2450ce8d1d16165c743838b0d960dd440e8877113b064c2df489b871a0dd244cc38b05d5) (q (ReplayFast.packedGroup 6 0x47c622f8c2a95b70f3456d51ef86a20b7a8f4c7f906ed478623e91e107660ed489451e1829e33141d785fa9a6717d46994b1d8bea2c728ecc58d07561e927bfcf7f0bce3dea8ebcfa90bce3e8a8e9c38b18e22acc4138ad9898e41c456c51cf8b8e1a62073c79f01ce02da26dc47d09b6113203ac38b00ea31c2657c69b0d2608a43649055195e1aa26a2d1c11ece11fc6a251cda38239e47b351c38fae33aa841c7d711623f3c8419058a3833f4c3fe8fcc987309ec224884b10a6417c3f98c391acd334e1308cd2a353086c61cc229042630e213dc47b04f621fa8d2c4b10d89467e2f78f68a31b0b1c7e651718bde3f228b6c0211c4d45a609d813f0161457e23d84489d5b196c756515d8812136276ac4c723b93b0676a85e71d81452e1b68379076d44fe01384d30bf544f62f987d2a26f17bc3bd512d8f7a0482462c8c522271b5c34951059faa43b62f48fc8a1d73f542f28fcea1cf11f426883ef2169326664c876e9d633ac42f48f5aa1b706f443c50cd8e4242ec38590cd21af0d444e050c9829a3ba2859c5e71f81429e2f48efca12f198c2ed4deb830a37aa848c3450696423e1148185042d421e2f38fe4993311fc64c5085866e1d2264cc7a1213e3262841c62d0d5541f623f8265029e1da42fd879f0fde02dc0738d909ceb179473a50638bd23bc23b6c76d211d397e3908e5f21754016390869a9f1b098c8474f85803a37ea73cc47f0892098473c4f538a0201fa78acfa10bca3e6a76bcfeb0bca3f92764cf830bd23e32763cfd70bd23faa762c51f0c213b0e22f8ebd829e182a75bceb71ff93ae67f085e51fb53ade2f48fdc9a2b053c68a4cf9815a006a3d6c14f0eca1da42fd87ad0fde33e2758c5e70bca3d4a53cc02514f12bf61148afd0d3131fe0a78261031231fa757c18506953ab61e686149d57217c241468788be1a1a753c45f21391a3e26a88d685c70d4c2be835b05c61a3a746c5e51df93a2e74585e90bca3c2a745cf0d0bce3c52743d08502ad1dde83786988da31ddc36847478a9e1d1a64ccc9919593a1601181151cee1da2462c71311893a0e26a82cd19db008c08a8ced0ed13a0623f8265029e420442b879f213232b4073844c9cf3212c429905f0fe605c41aa8d669a8b09546a24e778f3e02da73ad081115e477a737c5f5079539b623f827b1b2139a60128e7e8efb1cd4090877d11c9399e36b86989b1306146c44e658dae1afa61ccc3902e13986198828c9cbb053c84b8e5c9cbf1c2419587489cbb0984304835502e137b634d86931bd30ae46dd4de39bd21a626ecc5f50b29206e130881a9bab165c7e64d958296062c6ca4dc990ee16f2613c261184d34561308d149b8f0e4c66b4dbf88b60dd21f2c3e307c936ce2cb8e429b47179c4414d9f804e3eea6cec59d0b2e3fba6ccc0271fb936563b690dc9b0313f48ee49e588be052c11689e487571d8c84f83ab06ed29fe53f83769ae3052c3d24d498bce1632699c4fd079134c606680a49a4f16747e849e593ca1d7268dc7d702e1345e22f8fc29a03008c66b4cf981da02bc10d4ced8f5e03b2672c32d03bd32d62d0859b1fdd32a61bb86450895328e1668fd4993303942264c8b9fa216647e64c7d804e0fc48d78de298f70acc3724c79865204ca633c47d177521b61f88c67119d0ec623e87a50b1a431c84f8a9f0762113241fc83f10d931de77e8ef721ca3bea2ddc7530ea216ea63ad08704352bae575821a98e7117c5954c71871629ea636c59f0b3a3dc2622c59f188931962cb8fe298c732d453d4c458b2e3e12619cf6d0b323dc2616c45f0f252c7e08a8b1e9853264408d4c2587d2349a60fc5971c592fbe39b871097c3117c4794bd7803e000a427c14f109d2f4e53d8ab3104e131c8388d5b07912f4632285fa9747117c8a54b8d803e1dba5afc1c316792d6e3cb8b53a10e2bd25a6c78f00c92d063f88218967b43ac1bf4b31890209948444b278a92140a592c5971e6d2c8e0d481629643116c5514b1f890202da58ec4fd07952c6e1308cea963345b44974b1584c22c360c48b0ba10a0562583c38d1aad2c061c58831104a0dfc648892e95fb1b242df48a188f6098c0b888a10fad2bd60c58aca95d731f43f54adb988a0f2256cc3c90716356a56bc1851b9d2b2e1308170958720c44298758957b098c2f04abb8912375a559c47d216629ea3dbc1930f6d235e22f88d688eb0e4c0c9847489b7212c26d879d01c602da464c7f31191197623e865c95530e34553c45f14f92a961c6837e8c17134c013860a95470e3445c4aa189aa179484e4a9f88fa0e0a54bc47d1a6223ca547c3e911712a3684182c695170f2c1e384c7150f0f34854484f909e23ca53fcd33103d29f61ba87f914f711f41c043e587ca162253cc0271cc529a61e68b9487bf042c04f4305831239fa081c46d2245036e0248c1f009d01b608180db00d90aae12b8305013d036e06d82ab14d2116c22a80091ce229cc04f810b1d22052c23783df1cc5204615c86e481b70aac534845b08aa115c237822907c22dd406d84f707d2045c53c81ad1022209c83f815b1ce129e630b839b009922de2f388b694e70adc25b90f294d329a47484a5187262942534c597045239c474b838b14a1297638c8e9294a3064c62c40db87c20d6418281bf01b527ce17d82268dab1e0c3e542ab8556) (ReplayFast.packedGroup 6 0x46ec2c48231021d47360c8838f11990f6e15683daa3831c842f690bb0e16152428d8500987f22ac82f906508f6098c61f8d3684f309e448f51b58f061d8c00d868706e93e1e04e80a10a4e044255ec47b157909de111822502ce05a413b827f2271129e25b84a69e3b146c2a485888b0306242c081589e3707540cd818289af135c7908f1d09a23c6a26bcf8709ae13547c15169822a240c48686a1121d29564b18a54a24b14741df8504a22708ec13c822291ef016431288f6a1ab0a1c36350939b5a123c14381190132032a48fc23d044523d6484891f00ae23d2848c2850b5a1b1a847c90f120e189448550838482022a33ac67b0cea249a83ec24501153eae07b832f044d23961738faa8d2f1a5c472452b8a5604427d5c2a10fb1190612385b5844616d411241778dae16b4003817f02ee1b040d38641066a080c0f14ec3a0aa1fac832811a9d7b06648a04eb38d361a4c25f82b90dc510ce025843300de3582758c59723f51aee0a586ba8a4b165c33186150c220c2c292872690d3164c43483c894ab12c452a4e838a3612c42a2858898ab305434c4ad980420f4c1dd48f188761842159c2ad05661a5240dc2e1065203e23b6c45f11e11be662a837281d3053400e876c81cf053407480e70bc61644441858d2182431c57a8c711cba3d9a073c0e923a6039a2fdcfd10473117c42640e781d2039c2fd418f8726424c67540e781ce03a41308191072633ac3eb87830ec6136c00c8373005e389a0c6c2551955039e0748261029a039c37c80030ed234545fd881b05ce1e7c0c5818d031e0c4c8b48d4f101e2134892845f0471039e074826101ce3d9c798818b15ea2bac3ab87d7218208a43b1884d08b6230c713803122fd03a60748ad91d62178c0a6847d18e6220c86087f31d053ac623e8ac321821fcc758838d18553ac622f8e83996a334a56ccad901d216442f18e5c9cf301cc07f4e6d88122a2a6a2c10b01b52b660748fcd0b362b6422f8e791f9a166c8e04ad99f9a166c0a882611fa2473422d8d448437007470840e982d603a410d85e308fa053456c8882843705ac0748e6d08fa09840738ac30f461fcc05b821b02260b0c78b80ff098e3a061c68ab29cdb11f41308c8b871a06242f04ad995b2116c595406d805201b2436c02510d918160a086048bfb1d4c2fe45c98e9a172263fc3a11d6121d62fa887485531d3c15449f18b3246d24b5c5992225037e20e80de83df165c0f747158be625aa149c74f0e2903a67b380a7001631fc13081890eae08b4074840907960f1c26383cd13e239b2074c18904c21d5c11682290162029c10884411e623f346458fd11cda1dec23f8495052603a45c0845b239e32e263fc5e318fd27c623f89f09cdb3f347e9877b1fa127c622689f110a6116c56c4e61856e095a6adc11301fd34c626380fe95b309843d187f3126302d4498905493fb042c04e491d89fa1f92343c0cd123903a60a789f116560f3469990ea816327f405840e7816211f40a78ad91a6202c423e8687029e001c74b80e9071a008c2fa80e69a6302c423e814f1a622b661c58c7118be2acc41385e315b134c6058868701ca3e62680c169211e0592656c1011a6132a617e82de99331c84384481b829e206a5a9c3851ab502c60588b53004641f47e94b5396a63a4261bc393032645ea4f2c037003102c65a98c27029e475405885ad13ca42f47b349e596a62794613c0231d2127960a791d50d0e02c47e689e50b5a2f461b38fd096a7001c0584aeb83163a1a3d6c1911fd917ee0c88bfa81d33a5c3d68ff2816303a4058859f1ecd03a67c980b11ece17ec00f80e88bf71be41aa8bfa81d3136c71340e3804639fa058cf930d0e09842fd8fcd15ea062c3eb87cf17f61e8484f907f01c603a4058844b02b20334550c45b045202822fdc26104362d4c7e644db84c24242073cbd11a01039623e826101ce136c07480e515d5039e130847d029e1da42fd80e71a291a1e34389fd829e11f4378838d08b60e045598c63106203a407287a30fe6086405989318452231a3d6c14f1d051a7e2d387ac8d0f053c343847f04ca3a1434f88c9800e3a42343c6871fa51eb62fa8cb88d3f1eb43438fd308fe099434f8fd51b6a3f4c7c9826508fe053c64c90831d011eb67e8845f0d0e3f4c23f8e6d0892212c7c9879d195a038c83e46878f661a1a37dd0f30aee0442343c68709a6009c1d08ec30f5a441475e845b1faa166416686fa8f5b40e416687ac8df3053c61346878d0e1be47e446b988be08b434084490d72415237cc5970df1231620290e2909b214c4128ca88df317d43fe46879faa165c16684d5118a169489e86870df2116c37d85e30b291be636b82cd09aa1694498861f109a214c11490d50fe646d410d871304b227f437c4687859a4094343845f1262187c42982290fe6086c8a0826103323e8a462c59711891a1e7bd8687204923167e78fd5118a2a8237dce67222608a4389821911921bea462cc37059a135422f845b029e001c67685e5118a3aca61bc2cd0bca426c22d85a5014e084461b846f1f561b5c73386c50d7e0ab47304fab88be3eaa61bc5e509aa053c61b4aa19faa053c550511d8e4244728fdc6630bad47e623d8f72a3ef033406551f5871634dc41688310fde47ce8608d58987311ec61c4deba0ca417c1bf8deb02dd)))) (q (q (ReplayFast.packedGroup 6 0x52c0008f6100d309141114001811614b4898814b029e05348fd891f025e16c42d380010332066c0048edd00d20dac187827d0446089c19582d706520c9c0038f171ce2045447d89031202243c06780ad121209240bf8f7304de1b0440085d50ba2430c482890b084e189c070417f8d3a314c8b440698002066c045891f23f609041128223192a0272000c4110296022c89885a70356247c000836b02ee3dcc0048edd1ece47947b78069000e39c4841818304b2450a0bbc28513e608ba034c08b0b4e06ac1b480018822022c2d391fb0296000427681c303fa07540e982031ede39c40bf822300123d9c76e83f700d23dcc0bb8ca70b2e44642ed85ef070a103c59e8929015223f2034c3f70116052c0008155105611e444780690ef20a420bfc17f09db10442d3808b029600242ae81831dba3dcc00382591ce23d9c240859709da19a4337820f1ede0fdc844811311d2288447a44ed8902176c2ec83850d9230a2208c08b0b4e06ac48f91310b3619040b2917702ce0dac02082090aba060c2ed81630bb106ae13e8411044d058e25f8d02825f14b4097808b035606540b181fd0aba081c1a89131123e24440c091fb000e19041cc84ec8abb16b447744ed89da15722c5c45908ae12c42a6849689db13b412386cb1d2e23b47164163811609140b1455d9d3a23b471944ed9c6223b474d424791fe23e40068914840300240c18285092d058e0d5819502c506ae83e808b0446089448f8c9523f602720c0c201045e0d1c123916b08a904be296891f011644c409782010b5a0a141178181044e0bec0d5836a88230c9c0c142018dc636ec42e418186b20d44045814b0b1616b4142822f044e0d1c003845708aa39c47b384c708de12d443688111ed21a2c6ec84f905c904be0a58f6d0a5a247c04591310b1606040978285045e415c36282270e5211bc247848505f60cac7b3836b000e39c409a838f0702209c415877f111e08040c181c303aa3dbc1fb86368403052c0038e71226206140ff820504160064474807d1c221574026842d22a904be296814b1ee606047b6812f0bd6165463686cb02963db41cc8f67071e24d2097c12f0302052c7b6891f01160804113841106a206ae19381ab03051046045814b1ede3dcc00092050012001c76e8e711ece12041fb838324020e3c4158185111e060c31981c30e562cf4148cf75022a459478b420182963dbc09782291ee606047b6891f011644c42c5827d05060a44902820107d21044397836b09da1c4c2d9872b1eea17b438884fb09ee1c842638f171ed23dc43b391851ac516ce4a589370b6616e447b894689db052c7b78f7309da3dd4395894b126e16cc2dc892311ef083448b472f82963dbc7b9808b060e090c7b886cb12961cac7ba84ed8bda343a208c14b1eda06040978201011609f4902828305223dcc003842f02963dbc89884ed1eea1cac4a586cb18da16542f7891b08222d9c2a3845889db17b438884ed09ee102a100c14b01160a0c13e920505223dbc7b9891f22621cbc3958f750bda343c3888595060e180427d84ed18da0dac49081330d96074c100908f127623dc738472f8116052c8ff894a825f052c7b3814b01161cb476e822304b23dcc7b68481025e2be48ef86cb18d904be0a5808b0e5a3dcc0c08f6d120e164400383e902963b74240808b044609641128325058639c41f88f6917e23c5c09781150e5e243426386cb08ae119c7b84907829616540038e7107ee0fc47b785f31ed1060604589070302088a8efc08b044609640a58af90d963dc434c88bb88b622ea8a1c4810116052c1fb8383211220b408a88af1e2e477c5c48f74920f052c2d58f6f0b5a3dcc7b38f6d011644c40048edd0902480c0c08007044e39c41c783f7070220ac4479169240a18cc3958f7510ea45942078f17025e045448346338b16450c31951698116052c19582d7065245a478b52058e9227042a78458a407052c0048edd0b5a3dcc7b3818524031204045814b071e0e04413886f0b7e47fe36582491ee1247e0458275123d47ee04591fb04ea0ade15b8222a3fb12dc25e8454a3f7022c8fd828321ee47ec1eb8454a3f7022c111800914e6026422a452d8116052c7b582450a593af682b90910cf712d4408452d829a3e5c0a58f6b1d7a06647f181970a5a022c2da822f0cf63f9a75ec14d1f2e022c75e91d584ea088a75ec14b1ed614b40a68f97011632ac0b38fe70b36088c7f182850cf73fa436f86cb124d14b60a58f6b0452447c114814b1ed6061433d8fe7029a3e5c2968ebd1fc6022c11791a11fd1267689c81688cf708a40a58f6b0b6b022c89885b48a5b08a40a58f6b011644c42da814d1f2e052c7b582291d7a116c04580a101463f9c088833d0cf219ec4a441118a5a0c343938345171204420afc15d02be1a6a432c56b0ce1197e18387268523087414842358532084c11a4569885a14a61f385290c25157e169822489bf205443284de86930de41fe433f8ad20d2419f855f0c4a197c4ce8732a39f080432a452b8b1e164c308430986120702021c0430a5503ae26980ea9a37320c68d4843992a08923f1c2070416058a253c21d08ae026c07e43d78562129a0fac18b02960e2c6b5910f06fe22e441390650a1e41fc0ac82ef239600c40fa83ad10f507d621181f507ae210c3f181ae821f) (ReplayFast.packedGroup 6 0xd4c3d248ed828605141ad835315fe449a474c2e50a0a01fa45bd0f50fed22c685e87f691071fdc43dc5ed2179210e2ba8143028a0d6c2be835305c2292c03f48018aea15f428082dd09fd1fee1f783f51a251fde0d5836506b646dc0e047f587e20dfa3f1c44f013d1e9616f8f528f1309dc3e540018002346a3b7c00119050e2600083888ed3000445b4767800231ca3b2c00123b11d860008bd68ebf000473a475d80022e3238fc0010e3d1ade00086b68e5f00044ee472d8002371a395c0011b451b760008ea68d9f000474246a78002352233ac00118f90ec600083b08cdf000458c4669800241aa32ec00121b118ce00091ae8c1b0004631460b80022a322ffc0010c150e8e00083a28bf3000432e45db80021fda2ecc00118bd175600086ce8b7300043d245b5800217e22d9c00121391636000907a8a5b000459544ed800241e2256c001198510f60008760884f00043ae441180021d921b4c0010ed10c06000888285830004840416180020582151c00120c10a56000858c8523000443d40038002000a141c001198909f61fb838284ef00043b74275800233b2137c38d046d091e0c981911a8d08ce000878883ab004c4ab41ab879a052c2be858707ce0d6c1b285ff0382050c0a28353035607541df819b80fe03e40cd41d580020f2c0158cd6829b05240a1814c8357053c0a5835b06ca17fc306860703aa07040d58232846f000466b42338b060d842c390bd0b4a0e5c65d41d586ca0d6c0e0843d03570574526419ba1ea0b7a0bfc001212905ee236809e829f0e4c1c68dbc829b2c0c0a6899b00c225da0a6c1490286315a0a5c14b07c236120a5c3cd0bfe1834307814b00020e842c1857506c2161c2ca85a70b5a16ac371840b095646e400491a7029a363484a8cd708b6117c1c986931bb905360008ce908a9052e2be858707420f9c0de81ad079a46aa06bc75f0da5033e000882510421d8c3f988810b1a0864377868281170af403ac205035101a619582e48003022c0348075000209142da80d70dba1b840cf9140800301a4045814b029a3d8406791d502963d9c03480cf00ea052c7b98d4f1a9605347b086c901160004220814f08f605ec33982230e5a096476e84950d522be449288b1218e1e8484f8a7b016e02d42268449095a106c29b82a30a0e21cc3fd823682f7033c03a86e101af12ec60a40cf80ea052c7b9800101160ae41248f7118a61b8425d8f6708f6117c49f407580ea052c045814d1ec207541174075811609e489882450b6a0894111832501c20cf437284bb014101a6034807501ae0534045814b1ec20914112827904460c94067910681c3166c07040d7829a022c0a58f61048a16d47ce8f9f0d963e642cd914102d2067c111814d0116052c7b0817f019f05340a58f612262246203ac07501160914111808b048a447c0ca808b048a475414181ab21f901d6034808b000211040a58233045e3dcc03a858f0b4e033c111872d1eda3d9c24a8bed1ee205ec76e89130d3216e422d8a7c80eb052c0458233045e3dcc000844101ae3dc411282230e5a0c9413a8edd08fe01d42cc8c33073212541c9893280eb052c045872d1dba000489886990d2a116c180844906d621248388375070a066c2ee8f6d00ea3d9a0cdc14b03360b1c7b6423b80123b72119c14b011607561248f7101af00240a58edd00022aa47b340cf8296169c2d68f6d0d963dca034c08b029605340348927048a3d84067800901ad06c61c781118b7e440c1c040d78116091408888ff029a052c7b080d714e616b4362411182963b74495814d1ec202a4486800701ae04d482b40cf8116249c122814b029a3d8414280d680d308a403480a3013a033c05e82b121ed033e1148223011501a6114808b00d208bc06780d782963dcc0008441001212545f68942819f022c114806923aa16d40888949045e033c04b89410cea3fec0d881950fc6245447c80110e5a035c49a41b18002110404591310356087c17f836b0656455c0048494819f022c11485b50222252417980690296053c47f80a1054608cc3fd81b1019e075411d8275032e0b0211dc08b226206ac10f892b05fe02a41b58329121907560ca87e3048d06ae421808a819f149c2da80010882034424d846c80d308a404580010296053c0a68f610b6a3e7408889490cea0bcc4a0809711fe0a8c11987f50ff619dc0d880692192034408c84a31f3e112442588ab0d521a9c18e826c80d305347ce8f9315520006045814b029a00047b080690476159c1114069829a00040a58f6101160914000814d02963d8489880690116167c13b4069829a052c0008f61011601a400081ab052a07540d580cf029a052c0008f61011614b4898824521f216d404e80a105fe116c23186e504de11640798f8705ca244438281690b1e1afa137c14d0002033c7cc846f1f26080e1c588a483ab14b48fe90f283a70f4c53f41ab829a052c0008f61011601a40a6800102963d84045817f864a43e2067c14d029600047b0808b21f2000406790c9029a052c7b0859b011644c413b808b029a052c00082451ec104be25e80ca81c326748a040cf819e0534000808b02963d84122869d014e05340a580011ec2022c1118325052a0abc8ce40cf800205340a58f610b36022c067821d1f3e0a048899131123205a2067c08b029a)) (q (ReplayFast.packedGroup 6 0x1fc01584c703920d841ad836506a6369469e82cd04ea3454685800722010c560c583148a1b416c18043c38c32185c2cb867087830f4c0bf41e3828605140f180f8873b000c412424789f21fda0e4c0331a5506063bf8426829b45640b8413988de210a01ac0dd02dd00ce0198035020e46ec67b4033800a00ca06ed05f087900ce6858139006a041c01980a706c205240a1814506b60d941a9800903be06848808d4d031201f44c6895f12e226144c1850d05ea037429b81c90f6104e687a81808207168c8704035830243d42c18587000a00cc03f835306b6050c0a280f905ca17d41e58575082647941ce836100120d940d481df029e040c01a82471ad1040e0a1814515da29ac5cc810301ba3412081c14902862db45768057130d032641688af160900e65bc8bad00c22bea01ac18903223552019c005006a06041ad8353006613e427b82e5044e35f408180c90071040e0048d5e807313e41a9835b09ee0b94112845508b608a435790f51a9900ce0a38143030200cc23780cb050e36346d0847b1af900ce6be8009006a051c2c18575028600cc12c89ab06ca0d4c0ef810302720e041c28038827300ac09c41038056344c1c6815c80670604004803500660a1c68585830b0e0e5c1b2835303be053401cc039029e0f0c081414d8292050c4d38bdf00ae2c3a081c5830afa1dec0814039829a053c2d2907507824422019c14b06ca06041ad803321ea0702019c1470b0615d40a189ab06ca0d4c00481df006a05240a181450192342c67b803300fa2e2c4b48999139600e41df89c4806705240a28a85134600cc5e64035830215d40a181450afa00d4280915b09fd014684c82c0806b361408380090056131c1b0814902860d6c2c3836506a6051c6be9101000a291c0ef8d0b07e200d41db8791106a11bc832905f01960dfc12c81710022004c4aa4035829205141e6803500a233da441d065052106060c08d7483c713e427e81e2829705240a291bb0296012a421c425089906066be83610302220c004814f108600ac108814306a6051c47b846f01960a3c6d6845b000620941ba48f79106053c421802b02b923d613b8c229107210c0c08143028a051c4418009030208441b0835304b20a3c6d685a504220d841ad8467149a08a412b859b0b2a178c30448b1820e0142441c7e30195210e108835b06a601fc16f87f78286051407c47a595561faa3c8c3f1119e41cc1db470780ce1e440b746b18312191e3c48158842b117c10a418183020b8a1dcc201170507961f783b8830308442c185750286051c0f28181028605141b280f701f2191c383870309fa1dec083859d0ac64282323c21103c5060610885830aea050c0a3818103cb191c4d54181842206042c1857506c2161c1b283530d620e540048005029e06a42ce85630ce2104c0f2814d1a0e347c68e819117362db43148b928d6308442d28599030237643d2464786c20d4c004828e8c3717b41b344258006214a205c70719710b8e2c1857d0205080613b87f083c746fc0c0c57505c5057600186b0806b05240a1815d006a060401c897300c226520c0c149028605144b0806112b900d60a18145006e016401a8a4882bb057401a861a82bb05240a289970072259a083c1e3020e10942d687f70b0615d41b0840b1162158c4218883050a06042ca822f0d8a1b040ae8647040122c608384250b5a1644458488391d21fee2ba8143028a15f4366c4ff01f1102e21287f70b36078c2b190f51085078e08384250b5a1fdc1b2835311ea078c20581990aba220c421440b8d9a160c3fb8587073a15d420588f5237205240a28d191a3a347c3ca8d130ff60e3c0de83b913662ab401a8cee8d9b0d941a988f503c61b346be48f5800e041a476c143028e22dc50c89f5015e289a45bc8b7186a02ac58748b7815a02a45974425820e001c45b8424900316ac4774425820e00246be8d2b237210946d58d111b620fc42408282884b46e43fb81071b420994240842508791b363668d92884b419445586a90d9220041c08385071e109468e4801919e0e041c2838f084a3732366c5830aea161c1c7840d073a053231ac38f03c31b2c2e6419b915e0b02083c107000a357c6be87f7028605140cd81e101ee34ac31a90f511d907860f088e90be222c42d185a91a56364c8e68da083371fdc0a1814506b60d4c0cd46358586131c4008d8d12fa35d230dc143028a2a0402b8a56838b0dfc09cc0031061041e2ba8587081a0d4c08381e10fee0d841ad83651b0a44046be8d0b11ea186c0de8d7d07e205240a181c5039233dc09c83d312f104e626c8d930bd605140a4896719ce160c2ba8361028604e41a9860f0c0e273c32a865305f214642d487450dc6368437386350e3a1b346ed461b91ea0fc430e8575028605141a9805714ae06f467b85eb006a2cec3078607168e1954329861b168523d61f881bd0292267c0a28a810c3a15d41a98cf70bd600d45fe860f0c0e301c32a86531806186e17c85190b52145c3a288970dce476a0f0c7f70aea0d840a4814506b6161c1b283530816078425581bd1b0a365c8808d0b19ee1fec0e58a81133e00d41b2835303c215d42c3840b06c205241ad81471b0a365c8808d7d1a16179c3fd81cb0c362844007899e91d315d41ad857d06a623a2477c5eb21791e962ba835b0afa) (q (ReplayFast.packedGroup 6 0x4fc0a0838d127a005a5f6c2490231149e293846c8f37092411140b39af604fc0a0813b08fa0e3405980170efe1e6a5f2c45f0d6d2f7e122834497af09241174bcd8b5a21ea5ccc5450a090cbe192832f01ed0cce491833301ed24361c5890c971b09441234b8b84ca3b0a5c0cc551bbd2d9e1c58d36969b17ac2cf8b7507c206f48c88409073618525a1c19d02c92cf62f18294967715fc8954b2b804a179c8a34b19803a01f45a6843c960b179414a40d1853a02b406843db85f60f6a581c547085a0b8a57cc4bf0dc124c63cf87ef126115f62cd910a855f0c940b48167055e15f2574c4bb23492aae2d28e649543109422449138b52244a0b9c15502e63642546c45708aa138452ac48505c52936011811508fa4482525c55119b51a6e124859d0e4211a434d4a498d9632741484a47843a343a4b9c97302dd290e1318cea90830e3c4208bea8dab1b5400c4a21871a0e4c7a442ab85560282503c18b04c62c2a502c39313b927ce07c893501f927be085897d118527a61c9819302b242c42df49dd84c607824e5c58f091e1b124e2c46f137b36dc1ba49b18bd23ff24d5c35906be095a37cc38d03121be24d3c3ef21be1a9a4d1c18b02b1267e1e68d32933b431c3b1887d86fe32441b945cd99d617343eb867910f926661f48b1c91d313e44748458932f370458249958d0221c40b0498d879a13b24c2c4671bdd260e834809e92fb29cc04f497987a613b2474c59109f223a225bc4b7013d25ce02d80189253042c219490588b223a64748456839317cc1e48d790391031e48280c7212504ce19b81328cbf14ec494430d822e197c18680a292271cdc2f88650920f17d44834271853605b41384867827e144c433477d8a860184318877c81bf037c030831f1225258620e8d7287fb107431480df219e0ff24aec31b0a8204824a5c3350e89252615e82468f6b0be43da4947827a1464857837a8b9f173c4de4943841e473a4a0c0250b1924fe36d82e2860f0d5c183441f8276107c02c893b8a822b8a49bc2bf098643ca49ac329026d04ce2ab8132926710e4049492b89860afc37049298d4a1cc2493c9271252281c0578a04925302a40558b80924f2bcc4f780ad15d10d2629c8348924b1d4c5f247b18a7a02bc3d8430786b20c1c1858169034106a637281a50352081443c492385f60c9c12349218146027c0048a72923f198c83b491b82b22a841ba4919910634da37ec6fd05811c1e1fb81cb0e0d245e2d18597212d245625f842f05c5244e65981209223113c34d423585ce08d2487c39320052436441837e92170a44832871f074e0dfa3b5c15b0ed60dd2484c45f2025241e27283c8894f13ec8b284a717112416849848f02f603d422c42ff81f20bfc17049038a96154422c49018be22fba47fc357056a3e1a47ec4d10b1923ee1f8835c86df0e2c1b748f9a17e05ba47bc2fb048d23b60c891a08b0b161422a46418b2e3db2015c02b0c8123a60158a5490d300ac43448ad80563c7243ac02b1d050f6e01583da81c300ac07043e580560f923e4c02b10e908c601582308c2f00ac5214589805624422c3c02b1231160e0158d388afb00ac89c4041805601022bac02b194914de0158c1a86e300ac5ff436b805622b21a9c02b22a90b8e0158588848f00ac1b541e3804a000a0e4c02b0796431422c84050f9105ee143822681270114049414f86ee052e8388160828f179c2c641458e6e16a432c41438bda05e2087c3f122c502964f48a9480ff220c54f40338be61652015c5870b0605ec1ca80330aea052c0878247092601fc0a1814503c603e4015915b0c2e0f340e48147029e23b410e80a508b60e741b8417b82f6043c0f18143028a03e42d1915b00560d4a0bdc57d02960514087824705c6160c0a385950b3a05ea171c5ef0295078e0a581e3021f043c03f83cd05c506ae1c58236821f34f400f814b00fe06ac2c185750b0e043c67b43c3879a05fa0a5c07f0afa161c0a583e6820f119c124869a80ff01fc0838d331a7a14dc00f807f020e17d41fc83c707d20f0c6dc88b180061fee4188aa4878707241e1847d1af90f0e083807f0bea0f242638537003e210a0a4c47d0505041e0a4810723620b8e0a28147200205fa083c107078601fc0a1814507a635041b28aff05c512ae0d683648787448c0a48761104a116c1bb83d31b090d962ce911c80ff01fc29b4149829205144588cf680ff01fc474802900fe1fec6c283d323660d94263807f1b0a0f4c6d285e9005246cc276436588ae0d8622d817e80ff07240a1814500fe091c6c680f9098e00ac6be835b88fa210a1a9cda51b2e17942dc407f86c201fc04684ab07d20f0c015836503920d6c1a982e51afa089c1418285090236821b2c07f09560fa469e876110620d945528d6486cb01fc25583e906ca1d743eb81710ec220c41b088f7235a0dfa47bd0f50312354a1b2c36106b60d4c12c89b080ff34f41b281c906b60d4c1728d0b00fe131c13a47f788fe210a1e1c35b06a601fc3fb82e486cb0d841618225045201fc0158575028605141ad857d06ca03dc2828249236e43d439381c11a9a09dc3e58159032617bc1e191e51b250f0e2c3836507851e4608a91c70821185e03f8575028605142be80f70a050d861ad835305c2050c0a280f706c114de8db8cf686c30d6c1a982e11aea) (ReplayFast.packedGroup 6 0x1f363e6853d10ca02bc18d811d0f7e1f043ff88e30cbe2edc1388c1090cb2a4c29a8c4e8f9b296429a8b508c731d3c28886388c7b010c0db859d0e421a4c2f684550b2a18f43568c288f730d4439e477d8aee15fc1f34323864610d4478473d849232a231ec51d0a0215c41f34639902a230438b40d1893a03422e7c56d0a3a397a2b2c0af01bd09b614d816d063209b22b0c3350081130e2f68721041214dc123870f0e161cfc3a0873b09d2130c2bf866b0dc5130e49f8670872b17b4390870b185214742a580f50a010ce628e854505c50c8e25f839483e730a485d874111ed010e2f6859d0e42184c34980430b82329a021cc630492010a054c9c901522682056c88712aa253c0308950814b02944f180af015a277a021c36503e630a428e80430bda16743908613086e0b8c3498c6305721b8c27a85630e160bec66b4253958e2b945318a8915360c743be40438b3a1c84349836503e630a42f6870b008611042f68613086e130c2b7851d04a614041f0898283e70d942f6859d0e42184c21b869318c60ae4191851d03e50c8e1b285ed0b3a1c843098437057242ec17d832b048e19b433383230212397a021c5ed0b3a010c2ca43238ade1cf2129c4f501e60b8c261809e83e7152417186db0db207cc39f866704a6091a0f9d0d70ce1010e2f6859d0e42184c34985c100861c3c38586ad0671010e2ce87210d2617b430985c106ca10dc63182fb0492010c26182bf0d5a219461483510a3a0b8c27a82de8087010c237845518c6095412482fb0b3a1c8434985ed0c2617041b28437057208a437381f306a20cac16d83290ce2219431d8c290b561b8c28e856f0a020f848e2832508de032c1918eff1dca3c3c7888a071dd507ce631824905f6167439086930bda184c2e082b9048e199c2b081f31851158631c82de8647126c25f8323015e02b44fb89f513be0834500432393c60bdc29e80ab1406286450d8a1d0e9a106c4a342f796222c3c58b820d8a72106c3a7894683e71ab4371856f1cbd010e2f6859d0e42184c3498c630572094c106849b008630a485d832b048e19b408486e2808708342b0855b0936318c12983650bda16743908613086e1a4c15c86730dce147417185490a9615140218ccb1696333438b85951196170446c86e30d3a0c8a021c4370936147417184f10a8a152c27a8b030aca158415c86730dce129425485cf0e2e234c46a87bb0f720f9c01487cd05ee02540218a0f13f628c44ac805903e6021217bc2f71561173e15c8c9b05ef2fbc2e7420d98c609241298cc304190a9e14d89a8841b318c12a824904a60d942f6859d0e42184c21b8693057219cc3738cc50a3a0b8c36d84c3096a1b6422a859506721c2c31c850119ae0f8430e85ab0cce18f48e2820d048e0c3c19482a705ee2156289851115a50bde42a8460854f302c6418ccb169633345d88a3917b207ac17b8543054e26a242ac8550eea236446a871716ae2f0c66c4cd7a3de19c231cc0f3013d0ce62f6859d0e42184c19c86392199331663182530bda167439086130d260ae461490bb0656091c33381090e91330e1b285ed0b3a1c8430984370d26318c15c856f198630a43a0873d0cda091a661c56f06ca17b42ce87210c2610dc3498c63057213d42a4870b0b2a170437191ef10c90e0e1fb85e511060e0a65dc4ef05c532ce111845908aa30d436385a5068d25f639b8068848725f422a423f847e090c1234ca58492119c0504c9d871a0fbc0e24c99904a416c40e905f143f05c448dc36302b120be1e984ac84cf042c024401b8efe41fc838801b019a246a12ec191071e11f453d85e1104e099c12e877f20fe21bc00c8beb02b216f40f9882f05de468a45ac721116900fe3c39071007e0ddc0808dc49407287c0578a02992b2a4c56486a5159d320e09d813f13f12eae0ec86588e7b1ce439e86e306be19c25bdc31f0ef9083610681a296d7220c08d49d5857e02824d4c74d1a69255e29c853b175d0afe26182bf0dc50c865b5831d06322dea0eac32103aa26d2190c011001a2892054c9d512f6255c4d4832101521df2472cf6b08be3dc233fc22d02c221c433f43178e9a0c5c5d588e498fb30bc393432386461cc2249c5710afe124a3fcc92f0ff230f2639c02109d9318e2ce9004855f43e412282af0445317e0c58b0a98af12ec1a3906f04450cee6eb856b23da0cec8724c35844e1b1436185a9010530a62f68c98984717bc5f8491f8b46247a045c25510f2063404586988d4f431c35348638716057219dc5970b22163c19d886298371b14360832b0e8d157e120855e982b13dc56e49118e062442601c28522c92ffe2c7869897fb0d3c1ab823d05c12fbe3fe839494a708bc1428221044e020c75e49bd8716271461e445188a235ea03bc55500ee294a49ec3e91549114602f8d8b127a04fc0a0838d002e1e0440e89bc877b0e34679837d077a11bc263845106e924d62a88934927b11bc49e40eb827a04ec07548fd8bd223f2059c5e907e223f202fc0b31a52017c0048d5c80bf02cc694813f02822fbc6cd805f1a96062400a87810efe207421e88271af60e34552837305220fa41e683a70bc60f1c6c1405f827e05040c68185002a1e0421e8d7b027e050400a877f104e1e0c3eb816f154a017c0028d0897df04fc0a0845f1af60e348c18016927b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb6403c820d174e2bcc5b88bb9128a094c06f420d827e0aa453b86a514cd04fe5e586a5170d04ce02389170b3a1c842f6861112d603d463186930572010c61490bb1cbe0cac2b8861707cd03d62f685ce8157011c39085ed0b3a18444488455072902a65238d0f064a0a3a049c3270081018601483e6808f1c842f6859d0c22318c02183030d260ae433986e701521b8c15f8de91d6615fc2b7849b01ea1584153804707c22c74406809300c24454106861d0e920d444114061901a0184009801105ed0186406806105ee28945158a271452288c0a082f880c304fc406830500c204cc0028ea080c3018464789b5191a32046498bf3165a1d4c28c80aa80c3144c03089bb192e32846428bf516661d3c055c31f0156107a030c753001a266c4d98977083a0c7c03089b7027e14e40558ae2860b259455a8aad15622adc55782f9885614e40fe420d863608344c38b9f172e2e6c5c9851905f10836106830508521d3c3da894711a6430c28b8bb90a722ea2106c98b131208344c9431b94da29ac4af8a6f14e229d429c841b028218e2182cbb5177a2eb45e2851305f314e42fe42f792b225344aa8953041a256a153c59d0e4202a46318693057e0ae437185ed0c220a9c38783bf008f010c3be8047013d0a9e07a859d0e421a4c63182b901521b8c2b7832b0e921924617427195221a9455c425384ca32ba0fdc0f3101903d639085ed0e1630a42ce869318c60ae405486e30afe15dc6f48611008603d41a881b70e7a13f41f340f58e4217b43858c290ade15dc631859d0d260ae429b80f507c2042622a850081eb318c0218303104502a639085ed0b3a1844631804306061a4c36c810901ea02a4090c3e5104502a6631859d0e421a4c15c80430bda05e430886d9021203d48b38303048e1cec38582db101a30a428e8b030652248c1ed830f0d3a19cc373852f0a8a02a40d181fb0526034409080a7126d048624e8253027a144c138812116d2308467080610ea6107449d41218e9a1cc446f88e310c21f04439848307da10740908b6284e3311c6638c070e621a5c13840d1893a144446588d90f7a19dc42f8731054e034409d80af024218e4241827107da3022068c74f14ca2d940688b48854f1d3c6248a9d01a23172149c3030572091c1878673126e029c1498511119623643de8731197e2d6460c806102410a4e60b8b5719b22dec65e40858a220aa44698ac1150a25a452d8ab10f7601840f58429010907ee18182b9048e0c3c339820503f62d2c6658cc918962b2409d874f0f6a07e414d82f91bb50816102829b05261cc45678c1119a2333c17c82710ffe04f4492429391ba237c46087ff04e22a0c1bd8c0e840b31445898be316f631020fdc3030572091c187867304aa0704014804503f62a4c1548c4e83f702bc14d897b14b22d445a781fb1109068e0d18bb116fe2bc405782048347057c39888dd11c623043e08511177a2e1c57d8039175a02bc4ae415f977e2f2c5d78bc714ee12743a780d1883a251a054cc630b3a1c84349804306060ae42f686110db2042407a82470e7630a438582db0a8a14bc2b8817922ce203428e8b030652248c1ed830f0d3a19cc373815f015208140688731177e28345e58baf178e128c09f81a281a3237446f88c10f4e14445de8a0b01a22e1a102cbb715e22dbc5bd8ba481531a743738293027e004c0068bef126626dc4d989bf1376081405442938526277c4f089e716f627b2149c2a70526284c51d8b7b13f10a4e09e851305260c1417b849d147a2dec50a42a7827a28d451b8a11143628cc17c862703d60a9a182c41d14822dec50b42f78c7217245224293852627ea0afcc630b3a1c84349804306060ae42f686110db2042407a82470e7630a42a2857102f2024c0af4293940227fc4fb8205883a07f20d1c41d0c71057e0218c630606167439086930572091c2f6870b06520f6c614851d1606248c10280ad0346057c1a583e68347068c4938323002622da102cc630b3a1c8434982b90bda1c2c49180430606091c194807907b609540d18927060a39c2084c3d907ba0b8c27887391851015e52b896700ae2a0207ac59d0e421a4c2f680f502121c2a0fec49d0c7103d62ce85ed0b2a03d417b8043040a07f40db859d0e421a4c36c869d0bda184433986e70d5a1ad43598c29064618f427480f3160603641f384170526332c64d8cd910aa12942e44293827614d45388ab115822a545648ad1150a2b5414d84a50a820c6c314829281eb0bdc02181b70b3a1c8434986d90bda1844373861b0d5a1acc61483230c7a13a407a80f316060f9c5aa8b3f14b62d645978b571696105c3a9853f068712944a342f78b3a1c8434985ed0c2211bc31e81090086167439086931bde0364103820503fa079c36c85ed0d3a184433986e718520e5427484f501e60b8c5818371082e0bdc35a859485ef1f3424e83430a761ec417b831d0cbe237447088c1108e144459b8b09168e260402d8631069114ee24e813b0a7a02bc31c8c3b170e311c5f48c5b135a31841bc863100ae16dc4b04343893a0d0c17b813b0a7a18e46238be916f6318217bc2f7149d0d0e1a187b1063a197c29d849d11ba237c46088610906144459b8379168d144628887168f632da429a8a648687127409d853d063618e408e82530f7a144c3d883431025) (ReplayFast.packedGroup 6 0x10c006859d18c60c0c3908693057208241238057065630a42f6804709860164007801080b3318c02183030b3a1c8434982b9001a08241238057065630a42e0840a80af17b42ce87210e161cec39f80570b82165202bc6710afe1b8a023c335064e1c2a007cb390b521b8c6f485770ade003a008c043001a167463183030e421a4c15c8209048e130c2f685950b8219c42bc85710afe1b8c39d86b31852003e181825508aa07045ba8500801b1c8463185ed0b3a1a4c023896b23ca184436d800d02761c3c38589c106a2010c1818120801b011c8f2872112d617b402b800d1852153c72f400d80ae1674390869318c60ae402183030bda184402386db12d6023c01c8093126616542d391e50152171407a800f0b6219cc37383390a8a1c140fd84170922125c2208def014e0214030815f0022144c02c80bb00b6118442d90c3014a27640068a3e80b712a42528a2a80b301e402c4011992600444e94059827a19cc289805903f204cc44f877508c212945fc805b137d01665b18ca113b23074670831f00b212943a6893a80c3029c28c837b1196234446987bd0cee216486180ab014a0184230855b094a26ec5fa90a51665018665b8b4f189a01844e840ab814e02ec194824703ce19846548211015630341368c4c8157118425484a5145102160538673010a02ec194824703ce02ac0568ab48157198444a889711b223040ea851102be2b9454d831d0a7e189439940858ce601e404280ab02be25bc56f805b151102ae38b85110ab22b3455f8a8301be2962042c8cb11a61ef48618085014b07e43304085958a2a6452f896d00c301644ae40578b3a1c843498c630572010c2f68611008e25ac0478093126616542d391e5015216c433986e700c2021420b857107b20f8c72f870503f6015c0528c950a22234c86181090a6e079c3308ae115321a9456840a58e4217b42ce8611008e25ac04780431266479404283d90ae2397c03086730149015e39085ed0b3a184434980470db625ac0478039008624cc8f280ab00f2397c2ca85a701ea003c1e68673015e3e7c02b80a58a6a0364084405780f2015c75a9027206a072c1fa8a8080af01e405290491da60fc402b40a5814a3afc2f383ef004207940088966815f0aa472a8e211c8e37dc052c1cb07ee2a02042c0430e4217b42ce8611027e07ec023896b011e1a4c36d82e309e21524057852f18c60ae401c8093126601842ca85a723ca02a42e280f5001e1b9c1f380290c2e06dc1878673014a029c0658085040a0344149408585523254288808511a609c48618b77015b00444b640a5855201e449b80a503aa396404280d1015a004c138413f8e4217b42ce86110d26011c36d896b011e318c15c804305c630a40f98741036e0f9c39085ed0b3a184434980470db625ac047803918c6010c1818b1d04920b7a057d1e51122152c614406198c6167439086930572010c04985ed008e25ac2ca85c50c221b6c047803901ea003c0af80af05c614bc03040af8e4217b42ce86110d26011c36d896b011e00e4631804301ea003c2ca85c50572169c8f280a90126057c2b883d91cbe02ac3828079027e335460e8c5b16c6338405786a516f504fe0a0813f00b718a402d8e8904aa062473d415f991200444e74061808e167439086930bda16542e286110db625ac047803901ea003c0308ca100222762030c72118c617b42ce86930572011c4b585950b4e479405485c50c221b6c047803901ea003c2d88061028326fc4eb89ad134a0de40b686291f5101860fc8133112a2114030813f80222fe2030c41d0c52016c1fd81750742018209dc70f0a921c2a099c41d0cc103d62f6859d0b8e1652047d1e501e900e62168b0306a630a2007c59d0e421a4c02386db12d616c42f6861118c6010c18182b90ce61b9c01c859523ca169c2e280a901ea04cc3858c29012607ec19c8545082e10e424b80a7011e02ec194824703ce003c09d8bb517962e7c5c38a7514161d34252829d175a14fc433413b8a221ed4537400f91a6430c3308b9b1412003c4c741338b621b9c44885610a9e2f9c17184971bde105c21c80a7101a023e0998559011e225c4608717175a150457d408f811e15044c488291751023e57b808f15cd04ce0998a6d172626245d48ba5175a14642528604826704ec0998bc516f2037c57d413b95e22dbc06f8bb2826704ec2888639119612943de8aed16da42944c34039808e167439086930bda00e42e28594807316743908693008e1b6c4b585ed0c22010c63182b9122e03d401c83d9163a0b8c27881f30f7242ea01cc72118c617b42ce86930572011c4b58289122e02a42d88611008619cc37380ab041a105c21c81330ac204ec01c8ba715e62e5c5d88bbd0a82094a01cc0390a7214f45774039827e07f45d68bc5173e2de401c837907f904fe5bf8af116de2e942b28bb2827704ec0a089708267083420b8133008e245c2ce80ab0e42318c2f68693057225ac14480a90b62184402186730dce1c2c04981fb06420a3c4ab81a3027e1d3c0af86a514ce2df41a18b7e82bf057c5db428f974e2efc5cb8bb1177a2ee419f853f04a7129431c420d808e245c2ce80ab02661c842f6861112d603d4631869305720a2405486db0b62010c33986e705c614bc2a484f50e162034049832103460f9c0148617008a)) (q (ReplayFast.packedGroup 6 0xf1c1e483ff054d12d617184b510b915ee7dc8ca31e6115962bd85128ac30ae4629455b8f923f22271c4e319c515663f98d908a9f0b8c2ba848d08b1150622d89308a7f3a543198f348a7b089c17d82228a772ca45ed8512854f13ac153453587ba0f64171452584d6321c6a186aa8a33052c1b945159e5e3b6479a80e71e45144e0c885bc8a232d0c123450f83120562285c195032e091a280c01d00fa1c1a211cf0908be3c0a097c4b1025d015e211805689c311ec46744c392c612e417144b783160fea251c26b090203260648c3c893b163c2c890bd026a3842248c91b0f851116437907f0726064c3db91a0866b0e4c19a89e887f70584180907f2182287a1a0c393066a29420d8c45f08fe2a8209ac491026a06c41a08db31b3a117c2c8859707f62a5c23e8c6707d214b42ea8a8b1c910a7e10286bd187906c614f8135092216741c581b11ca200247028c71104e064c00d41b1853e06c409a8491088a127471d8cfd19f6394c14282230452081483f905b03b7076c0b0449d871616c422f8aa7093a00246fe449d8012381c14282230452127214fc1b1026a12442228e371c8e39042ce82851c8a088c22f822914a106c609a8491088a0a7c71b8e410b3a00247228dff0d96117c23f8dd310962124455907f0d5209640d8429f826a12442ce838b053e0bac0048e0102eb1b2c0ba429f87161644728800908f638143fc80ad0c1a2acc1e683ad098e0f2472541358b3a38c409a8e330b2e124414f83fb001237fc1c584a30953431c3b189c50701128e1c586cb1116227214fc5971c5a1b2c7138175890205d20d8c223045208120d1c6cb02eb064c0d841358946111409a829f1c6e0e4c0c982c7117220743c08877003216f430586bb00aa18840ba4135894612441178229000e04d42cb81a3095229446fa44a98046191c0c98e2c893b294470141a394a2383a09ac491045e127404d82850b1e2ba4003859d0012165c0d18811026a26bc36244a388b6127622a84570b3a12442cb849d09460a141178177044e068c195874712fa03cc49044a3888a389224ec45508de115c2ce84451bde24e45298e391c1a0a7c71b84938716176a248c49d0922307c2228e150b3a387c2518e1b1c2e0e2c2498e210d96227444588890ec622bc4cb83748927111470a859d0b6209e42498df904d21b942544493888a38542ce82790b62124c22d84630dca12da249c38b08aa11bc1c085d90ff220c41e684c31c12124c1d186cf1c4638646f885e5011a3872261c8e9094e130a25bc38b19e233d42c8858f0d760dd445c81db103a419461e846f08aa116435f8463115a12dc00144c38852388a25bc3e9076638641ec83c689530a1c4e544a39c2e0e2c22f8a7d1bf216c40a881a50732064c8d08b7d050e388224ece270922307c3e187cf10de41fc3eb87632182062c2ce838b02b20dd42de85bf0ea619e467f81db060112462488c1e89370dc441844918922384a249c455127211bc2ed8e18892311142ce82590316124c1118e3f1c6e0e2c24887c7103a05645d183751c7619e48a889bc8927062c11481590f8e389c248d05f02de070c43b90650b22163c1c58c3d06fe16fc2de846f07d21b24351865b0c521b143298e548833009413b41db904a20c41c5837f070224bc67983750a7210640ed850f093a20fa230c02507e20712222c59d1c62389c22285971c5a08b423081930ead118622285971c5a0e2c230837508b61d6c1168259032605643e3906510ee16fc36486cb0906163c36284551ca5120e2378c3c88c311142cb8e2d104a416c14e44458b1e164485e8e10887707d4420442b88de195a214c5e91c51107e12091c888370fc4222441788f62b0a1fec4fd01fd0fee0048e02879f0cec39b850b090a193c33285748683165c727429f8b2e38f206bc68106220a7c06b42f387da0f3c43588152266230417986d306820a9438e868285e71a0433e82f30e390fb63a787510cf90f6e01283bf87e222c21cac443076d0dee3c48c9e86e3430482d8a1e86a70d8c0b8434987c22e421a1c47f17750cfe15a892286731c140344335845234842e64333804611ca194c5eb0b2e337a191c3e101190c86405829c856f0ac415b431d872645ea18dc079000a31e4077804a861f43141e483dd05c50c3620382e282e70b0c0b943058cf21aa217cc40505c5078e0f1872a85bf098c16f42f788fe099405b42f1840a11cc3e542df96ba310a15fc26316190aa626880508487090c05142a789c20b8a14ec22d04090a4e0118e94851f21dc17842719c1638941668e3484db153420642538dae16642d281a70bba10ec1cb420d80420f4c3964205832605620fec68b0cf507ee28f830c83f30d4419941f388be23ea0f3c0230f2107968e0800c83ab11a462a41a9857a06a20d1c2851d79057e2f58524828317b472f40eb804e03aa09fc2d71f5504f665a8c328277168c75841338a8e4492090c5a71e3504262cc8e6681bf147458140d18aae421205dc05f1b1502be8ac816e815b11f42ec40ab892621d2028c051089902a639b916e814b12c425b408f845a0852042c46900190186390869480b71af40ab40118a72004202cc9ab21f9015e28a8753215e1c72021c0251f75004624f83790836003e7558812801b1c842ce85ed0d26010c0068209001e16542e0863a801f) (ReplayFast.packedGroup 6 0x62c18a82630e0e17a47a8838b0c7a37042f043fb8e2e3c5c0c585850e9e3ccc33e85e91ebe3d441c583fb119a1a8c3658edb103a3d746df8504874b0ecc1d68d6a862b062c7a28f41062a0e2c3e3881d05220dcc0ab83a503e9161679980c11e2e16143a78f311e6e177479185ab0f221aea2eecf2f1e6e1f342d48f3d0de6281c2ee800c8b0b3ccc06085850b5216b478b87170f9a3c8a38bc74f1e6d16167988f170e9e030479987170b0a3cda35dc2950d76431c38dc45b090611522c2c38b1e7a3cec36583fb1e4616ac3c88f39052a1aec1f790c708b616121fdc38b03160fec2df871b11151c5e78b8f310e9e03047998f370e2e3c8c2d58f3907de217238bc38b03161c5a42ec8bb00191c8e0c48dce83ef11ec0fb4107820e2b7432b872317312166233800c8e9f3ccc0608f170e9e3c5c2d38f230b461e4433e474f90b2168c3c885a50b4e2174794874f1eb121762d1879107de216e4418aa490b3168c3c885a50b4e3c943a78f4e90ab008470548498dc2340c15c8222908f11ec42148458cc6184a41fc4811057224c14a48298d9622723bec22d0c111d061168646846b000c418842720e20e2c67985b881833ccc0608741046a001c30040c18efa0302411c3cd138d03060608f34895322e41bf845b1056115c41b8c6e8183030411a8f331e2e12a40038a7889531d046b840c1818212a240ac2830ff345d42c647df871635c42ecc1c5074a08da060cca71e6608d478b8f310bda05e430d80c10f223cdc19d83cf08de0fa414183ad0ff114162ce8455091a1412254c5d9046a3ccc79b8f31071611843ed40c194420a4418082950952030443b905b1e921edc7a6464f87d20e1432745d9994e08d42ec8f3c8fb7001c73145d99e661d0400480070bb11ec61c68b6a8bb33cc476c82950bb2431c0aa47a788320a5211ac2351e451d4682f90650e6e17c40b8816f04b2070c8728c250cb11436286829c8e9b15242e446d184b21b423a1c38f134d1c7613b8b408dfb0fbc03f460194f216e219acc1b044d08d630087db0e861d4411a8f330e9a1e9c19a85e902c20c0438e9071231e24341d3892e866b062c7a38f5d1ea2117c11687b1138d08d619a87db0c021d0c7998f171e7e17a42688161058241fc84c8f370316268c0ab90a308de0bbc0c585e9052a20e456c829120be19cc0be8b3503d209640d786c70fbe1ca488882350df91d362208f331e42135c3a68f1e8ea31d0c3008f330ea23c5a406c5e90b7102ce01280b28f7b062c3de47db8c023c5c3a18f351e661d043ed880d185e1c7479b8813871620462548294901b1f3479b47db9e661d463a087508f9b062c7988f390f7b0e2c1f7837f03ea016a3a1c3350c02165c8f687428f77119c6d647b984521d2488c47439e661d0414890650e851ed611481188c031df430047b187161ec41d288b88f631aec38e47a78e663d5a3c8c5e71e711df679987310eeb116c22f800d1e7518063008f348e2f003464c8dbe8e131cdc19d83cf08de12141f488f90aea070c4894601866a329c78b90ad0c361c5c39b833b08de12141e785751226070c79b877d0eea05f22bac5910c0210c42ba87088efb062c798849b893630f238bc61b0e2d1c76286871c8e2f3ccc38b8f368eeb1f5c3e790c70ec641fc4de871c8e2f062c7988f3907160fbc1bf849b1e763cbc116838d0e2e143a380c5990ffa119c56e870112d51d963c088be8e9f0a4482f874e855317a4154475389b2462c8f34751896e3cda3a7c1891b9e3cba154c47b05511d362f486dc866b0cd479e466f8716242c337474b835a245c5a98328840b0e4c10281930e8f08a48da431590ee3d0c18a8f40866b0cd43a38f228e9306b40ad47479e661d0478b86d904c63cbc3a0867c8e873ce479883ef15491d062f48f3e8e7b08a462f43359e7a329c30d8f171e461bcc79b8f3b0d960cd239cc3d3004206aa399c45f0e631d942ea817f076a42a2395c441001a079422d82c304f51c767a48f4d1e8208b44d146f38de63cea38bc4a90f951c1e0c58b348de73cbc79b8263045a062c3ab46e5845a0afa36cc18916691b461148b0c8d7f116c00646bd84ca24c441646b586020584060905b10de116c57e81588713117c1c446b388f630020b1c91702c607ba357c74323cd1ab623e82610bc11a9623e826117b91a5e8a98d368d2b11ec1c7915318790c1623f826b1b862c2c3eb87d5213e22bc1828dd28d27098c47a827704521f5c56b8caa8d171d6c4758d6e8d030d5c87e42eb871a0baa33ec18907f519ee22c8455044e32cc2a480830e6e419a33cc18911361abc40e822920be34ec1114013845a09942408cb117161d5c3f580130fb519de37986aa8ce335bc85881588a0b37b422b800d0a09198660086bd0a1d197e12c879a8a3f0b1c5178b288a0b147c282464f8276247c364892c8a770fa429d46498b521cdc6eb84bb0b9118f60b8838b0e9518e663a81708c63134463942ff85fe03fa312c35106b20b82302c2fb05c117f63a8822d04561b422eec22d08ce3cea2ecce6307e23cca2e7c38f21962ca22e5c5ab185d07f62e581fc828330a42a981408b9b117c4ca45c98d7e31ec36344eb951a13ac22b42f987fe0be22e3c7130c2110061668218861b1004186430b8c2a184418581168b8b3a4c0e58f948b83416c10245b78be6))) (q (q (ReplayFast.packedGroup 6 0x3f6246ecfc900460da484c85ff08b600346168fd08e47401c391903691b3040c7e748c18bce16e23a0c18b0e81225e61b916122fd18be2f38d708527098436740e58f920a4c0728f6a8c5701f41c781910b07461c213452583123a1a28ac62b0c5e1492149c51511120a4c07287c91e691456072851509fa2c7469985831f9514561498f3081cb14546c080e4911334cc1e68b1d07d22c1a3bac37306ee0e1422d84c481cb039428a8f3116ea0fa42fa91dd0eea131c45c90b71181145628a8889112e232c7b288d781ce0e0246ac2611709225e0728f170a2b145458e8d3307d2225c469c3cd160d234623e9088912f222444b8514919713f458e82dd1cf1225e3688005112d1b465c486d122c9225e77780e71f711b6e82d8b008a2b222407286db088205ac00285148db7225c36d4363831618f41b186ea917f461c41348899112039470588cb111334cc1e68b1d07d22c1c44440c389fa2c742fa80c3117d232e44480e51cc600740018853104a17d43ba915f06ea230679e838b1e6e2c943fe488991121b6a45fc2dd117e154c38848bfa2ca0b7460280fe91133a44713801d1a660f342fa800302fe08e434d46db81ca3cc2061c4fd22ca0b7406180fe827b007400140e5888204f414988890db6039476e48b7871e144a444c00511111d66545874f871a2a3a36dc0b11dc11a6664881c48c4f064418e413d852604f47b24407a13e431c23d87588703001476e413d827a0a4c7b54339871a267209ec38111120a4c06c813d080e0e640b581a50bea3db41c58191133a1f5c4458b2919d6144c0e182590cb6089c29e86271ede102419c91e28c4f0e2c3138ba10e0a4772203c13d116e0e0209ec38111120a4c45f84070b6217d41c686991ee61ff43bd813d11ca2a3c3a74699871a16c423d82eb185604f47b8845b0db6092434c48bf87020a4c2d885f51c221d8420b8f730ffa08e409e4889852639c41c085f5004622222e7c3f70396173a45bc2931c223db43b0838b104a0dd4456c45b001a2392450c3f715490e061498f66860b08fc33388b485271f24450829307020c142fa800503120e344ce87d715963bca450c7c907020c1444b8fbc91130e341378c912395101e2fa8407078e0f2c2788230880f101c1868231120d0a4e3e4830507020a4c4444819903216fa155c35f05550e0618288b7115a00142fa80e50dce06241c688a1133a006c3eb8295104e05bc0b88381154a0964237862f18ed22b645b83050bea22b40c4838d0036209c3e7842702c20e04552816f02e2008c237862f04b23a748728e98916f0c1445b847d03120e3460088bb8036209a45bc8b7060a001444b8eec916f22ec18288b70bea2c0444b8fbe91770c142fa88b7082e225c7e282390ef63f0a45bc633112e3a3a458c113019522b60c488a09157098c47a489f800a37ea44ec00d1c61225e2fa889583120e344ce87cb0fae287a449c43d0f0206241c6837b13ca09ba39ec2590e7922463eb88869113463c13b843d10621f5c3c08e95110f0624442caa5071a25ca43ac18906a521ce2d4875090d73a3c35c8e9a90bf00347f747db88b6117c0068e9a8d471f5c6e74341803e008c6f943058fb60c14351861b0682217c7dc43419fa23f3422f83409017202c0ad4867845a1ac2432c61b1fa11f6e1828ca68f9b000c11c474f88be2a2a38bc5a50b4640d2212c42508950c161828717003e389a38bc6a3000617d411c884d0d37116c3ed43058d460c1434d816b0f9a06941cc844110c23f347e78189014e16a41c984951fa611fc5cb469b8d461d3c18287cd184e18ee7e684e583160d4e13b86470fae0d4a182c6a3060a16947e6839323ba0f845ba863b098e235c7e843058e2e1d3c7e9818923ba2dd4272830d000a1a6c77783051fa11c5e38b874f184e18742c785f523ba0f845ba84f1082619ac30a852b035a1c0c11282290cd11d3e3a78fb9016221860028eee90bf3f347e8822d08be294242ec45b08be1f6e0068fd08e9f1d3c3e68fb91f9e16a461382770fae3f340c58dcf1fa51f362d18fce8e9f1d3c38bcfcd0e2e3a423a7c61d184e17d42c791dd07c22dd427884130cd618540d6837a8cab02c477743398672195238bc0231b2918ee39083650a5606dc31d40dd81ba05c2383c1890de7037486e46a38f923f2a24dc18b093517763798f590b563caa16fc0c10dfa0b7c35d43fb9e4e16ac7aa42df862a3ccc06083fb0dfa1c5c78b86a31e5e062c79a85dd0f2216a479e82df0e563cea2eec291187e177479e46a38dfa1c5c060831507f63c5c0c58f411e9616a47a782df1e9a373c3ea87ef0d4621fa37ecf330e2e1d0c79846a3858607921fdc3fb01823ccc35185e70d751a8e06083fb0d461aea379c5ad0b523ca235dcf230b563ce2351c0c107f61a8c2d68f228d471d3c060861d0b5e3ccc18a829120ca3cc479a8f3d09c21f6a2c2c5e70df90fee18a874f01823c5c1fd8f370b0a17762d48f388b0b062c2c78f3d1e623cd42828f3b14421a5a282c721001a315c83643fb9e2e3ccc2f384b70e2d0c562c28f3301820c542d48c7f0b5a1c5c1fd8f251e520fbc48643fb8b0a3ccc06083150b5231fc38b866f1e610c5679980c10b0a0c541fd85e918fe16ac79643fb8e2e3c5c35d8f30862b1c5c78b85850e9e3ccc1fd83151ebe3d3c2f4866e862b) (ReplayFast.packedGroup 6 0x1bc41498660875b0ecc1d68b068a0f058c7dc8189171208a4124850f0f96191c1d5845f1fa10d8e0b180e506c5141609f861719ba091a1e1c6d11f790e8e4398fc0870f0f94159c4f5025603e2149c45b0ea9058e07282df0566009c0b1871705250ace0b1829301ca0b7c02782b30e2e367c0c4838d070e3f7c00287010e96006c3f443878312466c1c342d3803e38a2159c163052607960c4838d003619e422d882710a211520edc38d031216040b78229236a1f5a0b1c16301ca0b7c0ed8fd7004e165c7de81e501da198c11683a31fcd07968438d7082c7039416f81db1fae009c13b87d703ca0acc076866302c50ace0138277210e0a520f2c59703ca1c841d182d905a619b411f82470566088a0b1c2290446096482c817103860614489816281db000c412866901da191a1d1c5ed001a1c8422d83c30c210a4e07282df074616c41498dd502050a4e1498fce87a3000c41d83d315b237440bf4387800a3bc20edc38701ca0b7c1e881db0bfe44fc26ec027231e209441d883109a61c7c8a58cf283b70f441c380e505be13742f881db09a63f44116845f2156165c3318c69079a171a0edc5f109a61664331800d0e42076a26ec4dd004e18bc4338ff489bb19cc2698fcf0bce1a6c2d943d187460e1c07283d1088f3f74116818904290f4639587b31fbd0ed6116880a874703947e4438781ca0b7c1b0838709a6009c1d1818708b6117c00685f91df10e8e26980271dde0e8c3fb88531fa630b42d28864870f3eec7788fc906db11f41b68aa91fb90db63cd825919150d86002804e83b7116c5438610830f42a48c785d50b1a214c412844706f20dd20a9c47d0b6903ae1da83b3216d016e13b86a2809f016c02780e501d60b7c0a9818708c23a520c3cdf31d2a00841e983611bdd054e3ed873080b71414027c0e501d60b7c02d83d102a6076c20c87cb030e00942838229045a042c461845b02fe0f3402781ad02ae062c7f189851fdd076e26e86e71b06361c7ec818b03b608a4461845b06da1f2c3eb815702fa373c86e81ad03863f7c7ed82670736244a0edcfd91b0e360c014838720fe416c0ed8fc882a7016c1e880e501d60b7c0a98025084e1dfc001883108321f5c0c38507110e08b47e589851fa1141e01286b0830f009420c87f100521b9c0c3822909bf230c22d8730830f19a432388f50432061c12f82e9035e45cc167415380b6039407582df02a613767eb8461821613ec6d78aff0fca031449a415381ca03ac16f805b07a21b9c6c18d8708c208a4461845b06da1f2c3eb815286db1d8c84f837706ea11241b6844a82a7327c1168fdd0452230c234846b035a054c5c8826702de43746e7843903863f6c7ef86af05c511867e4850f0f8e41943c0905f110d110e6c38804872b044c698438793463f621b6c5310a12127c21084de80b70394075844300b504d61f880250e62000c23085b510760db41ca405b9c5204d4716805b1c4d04d601283871c5604d40818e2f0c76389a1c3c0250dce110471384610e620db41c344a5831221ca221c0e50f2e007421387870efe0f4c0bf845b031201f43588015007608a4656438781761294001883b07e216d41c383b70a62110c28384dd1b1e434a3cbc01d084e1dfc3b787d7000620c44438fc887a31e5c1e88e8e8b93230c8de89fc87a317243cb83d100b63ee21e8c7971f7e1e5c2e491eb0f5d0bce1e882f28f5f1ebc74740478bda1c8402347af804a42cc2dc479781ca03ac3a0c6d105bd1c8e23d81f289c3220c270471ba28a058a2e4c0e501d60b7c1b1c6d11f75051e1f781468527009c46042138426431c1b140eb852603ac2e480270e2f0e34383c00302ba20942378db711351bd6013887486c71c6c1b1463b87de179c40a429385263a422e4c0e505263a4a25acadd0cae16745b0824912210a4e0118003087a20c43c0905f110e18ec0758717004610f482f81891b9e1c1c10882770f96138c3a085f105260a740be8ceb038609642e485a90e6e158c48990e50dea196424584310969172642c8722852740c42d482930e6e09a424786570b911d06816903515ea0a7478387bb20651c5e31d8023087a417c0c48dcf0e0e1c5c653463b804610f482f8781000620c444380e50e8218ea3a8c8df1f751d063a08fc88d133f146e18eec8527008c1b487ef1e0a40b414987970e6e16a42b1846f0d1240ba3a5cef10f2e3f7202dc18b07e20e2c0fa805b0fe918ee011863b1f711d0601185970c5e2362282c0e51d2512461f8912881d703ac4488e9484b71674282421383161f2c3eb849081db06143a540eb91ba03944488e9310d603ac0768027231e214c21e85ff0e3e116c2f3800d042616a43a8818b11c1084e7658ea50e823b42076c8dd11220394749886b01d6009c2728027231e214c2fc88db0e3e396c23785e7050e439476540eb804e0da43d780eb04ee1f5c3e5918f10a6134c4238ecf1a46062c27287c302fa191c0ab8ea904b6097c0f4822b042617e446d87d901da11dc896486b9d2623ac47885a5004e09dc3f8918f1152214c2ff845b001a21aa478c8eb1d261694013918f10a617e446d871f08de298472c873721a923ae749802709a6211c74e489191222372182c5ed06092246011843d0f0218cc418865d112123767e588dd1d2123866168ecc91bb039446e48df89ca)) (q (ReplayFast.packedGroup 6 0x19a283c0051ce10cf603e87ab08790c360108e10850f0c3473741a587ee00740a4417b87ee3792077cf671ed23d842b28f6510aa069407786731ed63db4636838b0ad63dcc23d8b67185620b422d88af0f36092412c8de281df21540d280e51ed63db47b888e5071630ac553846f08f63b747b98119050e05ec2d482fb0d8e1b140348347067a032c077809e834b06943398c6d227a141a0d2c5e30df23db478b838b034a20f428941a59eda0e2c7b88f730d96128c76e826910923db40d2839910a121567b080e5108d21460c88b9c908f3dd42f28f6e907b1c541f084eb08c616da283c4670a0e47f4652453b871e14ea40ac2a71017118c275470787161c1a29dc53b06fd15962b28f688fbb0fdc01181c48f7b2acc1c045659eda1ef47b344b58aca33aa083c4b5020d1f6e00f80348deb064437a47d98bde0c343eac535078d144e708801f0e0d00d60c8838f231e472c01a888d0a251ef61c78295233e2672289c6290a251eee4ce82948f67134401287f68f5f00842dc4517804e09da0f6c19307262fac8bf80190b7a07b43ee85168a53198c29483288f2f0f4c44b454184ca11fc1b4854115411e1e37e8f388a4f0284293809c890711fc241435580020d5447a477783161ad23b2c7f323e50c5e2f485e7209507ae0f583168eaf0b347f047558bce3e6a3a8c0211c251d2e73b83688e8310a471a473d89b2252c48f44ab89563f62395c5ff1ed1045e30a86110376045a384c01d1c151c0600e8e1284030b3410046f989f22412100c20110fd1bd60e585e5171d01de03b80fe8d5f008c16686ae8da317946b8401b83260e4c00d46b189f22b72357c2011b211a8e31983008d13008c74946798416036a098d08d02621162336c263166a0d54304437584c63402045c467011501d60b3807502d10c4e0a583748543092c8a041d183d60c4c17382a103a119862f385e91ff119262f48ffe8bab0e842ea462f907a0a52315c021078117fe2f48f748bab17a4760458d8b3e0aba2c0c021004a37ca283c59d0f3609243bb44df971a05a226ec19307261ad2269c5e91f4112ae2f48ff2894b17a47e344878c921152241c265126109362cd8255049a119c5c04447833a35121d1c01d0c55041e2ce810683f30d3c0fc4361857623fa187c5ef061d0cfe61a84588527009c42a426d8bda22d2055c44f01550976217826c8187232c06141e183fe0cfa016c1510059022e2d0808a830f009c269858c82c7091c0eb8667122505160728f6880bf3dac016c02d02c603947ec8145030e017c6d78def03b711bc22d8532830f0514016825d02c6039416f8027087a017c31d81db1156061a0edc05f04ba00b40b1822d10b23fba0c3cff1094a3fb20a2c02d0525017e0c3802d86c200b402f80e51de1013e12c85e0805b013c00283a3005a017c0c5825d071e051477d826303c217842158ef8828b017c1d187bd0876076c77b83e9038605121d1c36100be3bba016c04f000a017c0168ef2870f00347f3405f8316097407280a717f62d6c57a87d70faa1fbc1c3805f088e0e8c16f444789f62b743a543a3a18e36647e484830cad017e02f838784ba2bd43eb87a104c2317c1148aeb035a062c5fd8b5b005a013c072802700420b7c1c38daf08de02dc0898aff0216261471843879fce38ac4618b91021611a41c3425d8746111c12e858102c603947dd8fbf03160e2c3de88cd1f823f143848562828b17c40a243a38746111e072825d088e129c16f81630426121a1e7c3cf23d9121e37a8fd8888f00b40b180e51fae13747f1425d84ba3ee21d1c02d1f790976072829309ba3f22106c45b1135061e01681631fc5017e01680e51fad00c60068fdc805b08340c58031005a039402f818707161cc416f845b08be2274461822902b21f1c3e5907f20ca1d8c679816080bf08340c58031005a017c072844704c202c43988b5b0eae0b7c22d822909be2272106c03102c61cc422d845f10bd00c602f816301ca141c7ec8af50fae431c6388fc8805b00b402f820d0042058c1e9886702fe1afc7f7402d890e017c0c580e507260974016847502ae00bc36a402d806200b48bc837284bb1cb4433837b079a12ac7ee405f8b02058c02780e50baa014c02f8d771f7e3eec0c58fb90746008412e43a388fa029c13b843d05061f5c1f783a30d11175607285d510ea009c3a045d580be16040b1804f00a603947ec8d870ea21b4416f801f04ba3f222c0c5070b02013c2e3c0051dd9160626e858080a311ec0284599800a3bd20c3c4d3030d139623d8fc489bb03942cc802709c9061e013818709ba210a2ccc2df17121cf48b2458182c60d8477a450781ca0d84778448782c603947ec444790c2013a149c1631f9907465e081d082c7058c1498daf1bde11bc22d84470a6626146d78fd1045a0afc58a8fd3091e3bba223c29302c636bc2538def08b611bc2998fb886c747841d842938526058c0728363088e06247e5838d0b0238ac2cc83cd0df20dcc114881d0eca27f2223c163088e0e34398845b08be160444e859911860f3411486f8888f217439843c387a621740bf43639fae06247e4838d088e2af47ef8721001a27c422d84868527058c1e1816306c60a4c28345998312042c5c8804b035a01ec36a8c9e85271b4402782931c4a1606010889285271b440028eed08fa) (q (ReplayFast.packedGroup 6 0x3f747eb816b01ad110e373822d01b21f2c3f8815b02b22e0c62181f106220ba414d82cf08a2110a026c01300ee01343b6c3b5042b0e345f886e907d20f346ab404d80ee01340b58e9501ae3a6a076c1211a89013603b80130f461fa440a85ef02d6035c1168feb1c5621d400e804d1fca03b47f140d7871a08b410a894508be2aa4175876d0326209441084710fe622045c180d718851fa603b80130fd220561f0892916e9203e0048ef88fd317bc718801d0d311e8e009888900ed1c5627988c4877f4044359901c859340344a290088027004c79780131d1e004c03b82c900460efc7dd46858c660ef227bc38f10510b261648076877325d46b743b58bc6217a190c38d1062209443e42c9804617bc34c42ab873a1d6a0e2c7a3203101361c789308027004c731801300ee01347498a79038a3a6c64e82aa838b109c83f83690fde08b414e84011d2e1b1474f404d802601dc02681c5182a3a7c1c688110bca0aae2e58e98838b004c0e2404d80ee004c0e28e9b045a0e341648e9f059a10041dc8321076a1fac3f887e906823a5c0d687810ec641fc036889b06e6056422d83cd030a013403d839b002e0a2406682ab23310b2634283410c8e064c3628e96838b3a5405889b8802701dc00982df0d76071403b801305911266763829485930b7c2e1883b09ee0b2424c81351fd513de16f86730b86209427b8387826a226c22d838689ef0b7c164cfd701620b160048ef0838b01dc00982df0d7607120e4c0091ded071603b801305be19743f885c3104a008c228801b045a2e0c62186690c8e0b2416281f1053625147eb8d8f071a203c8c48da880370efc7ee4013927e006c03b80130b960712009c93f003601dc79d81c50be6002476c80131e7a07243e984f70e121c5440a44f7845a0bc459241c5871a3ce41fb88a1038a4194384829123ba13dc465493f80ee006c35dc0230e2d00ce2d580328037006c79a801b00ee05ac0048ed908fa1bc4554845b1e7610cc35d86a68d7b1bc422d847d0d7a1aca322c26f0c8a0d6a219c383001a3cfa00dc0770012006c0f3c0231de60e3413781150fba0f347f285f307920f1c26383e903ce2c6408084331c55006e00485c31062008c2138947127e02c41c686b30fba3bec77b85f300361dec77a49478b8620944a2c45f113524fe0588ef88bbb3bd434f8efc85bf05ac16f80c11e660c5437e85ab0bba0fec735841b1eb512661f8849880ef3d9c03b8fb89277116c121493587be3984461407780ee3a421e1d1050b7101de1e180771f9211ce88287a6834f056c0ac81ad030a069c133407788e601dc2338add098e13e4004824302023cc40f38eee80ef01dc1e183e116ea47742a389290a06148421941a78736069a3e6c0f9149627ca239c07708e60f845ba89291e6101661af805888e70f0c651802307723f4203bce270f9a007449a85a707420f0c7e580771fa245c42a0407788e61fc411683b91886191c00482c30af609640c284f90bde060c03b83ca8f9b24d400e85a7074245c43e68bd0926b389c7e68181803a0602017c3930f061d8c00c802f22fd24c60c988a7803a229a25ec8c3097a27f2453c07d0b05219643b8d6e87870f0c7dc41e383c63f3a1e1c3c31ecd1ae600e8e2a8a83169c65c43c392620f0c7488fcb1c4e002477780b11e62042c2a08fc90bf713f458e80f90aaa27ca2a0c0091dde009420c80030a821fc445388531fa616b435c8864878724c47488fcb003a10f40018781186e3f341e18fc90bea1a7c2fd43c3803a0f0a0c0c181186d24c62ad8927125f109c00d86c51f9924b60048eee924f00947484925871a46223bcc3ef0ef110a62148e4c9247048c07b49219d1a3bda46fc8df1f81246e7ff85e51fed24467fe85e51fe9241e2d590e08297052c8bf4061849e01820cdc19b0d55241614f8fd891ff218c7f648fb95523dc2018c45b08be00c2278c6b31fed0a1e006846908d61f6427882868db71b6c5f54699871a1a6413748f99e7a0bac79d48f791963ce2169c02705a51ec63d88fde91eb0f34478d17f1f990c5e18b90450bca40fa475c4a51f7523867e18aa91dd9237e2f28fc691bb198475c48db825613fa340c2e105f61a0246cc5071ecd0fee37e83fb018123361c6811a9197179479f48c78b3e161c30a48b588fe1d2c1ca87f68c9718cc325489d8cb6446243ac38d0f472674582417382e621d217bc4170f460bda449c05f1ec522462bb856f09fd0cf600e833c90eb44a41ca8b3090d7008c14145078a0e3dba1dec831107620941de45078a0e21ac3e48f690bce217a435c507108e217e1c688108a9b0fdc42d449789f2115c22c84b1092e1534611485d84ee1fc46c8826509020b0c6ad874a8f770e343dd485589f2042c07c80c519b521265f68f70847f08fc111428387ee0a0a353c5ef06cd141e7b78f6b0a0e3b74353838d14f620b43cf86f108b62aa47b8847d1ed221247b282490f36096446380b490932aa47b886f108b621541c68a7b20ca02c403f8f1707d2212242ac00d108d212658e88470521141e28386a787de1a9c5524507871a212478b87dd0a0d21267b4838d10922a94413906520e20a444238851933e0dca424c3f70a0d20f61c687dc8f5716942f791088aa3123c22c40ab8156125c2a880f88d8b169c653456584ce01ac8c94513a1d2) (ReplayFast.packedGroup 6 0x13543cd90388923004c49680c30922008c79844919fa60da484c81b10d36374a1cac3f109220e5446845f78242091a0bdc17b0c6620c22eacfe90a7e20c408d403980723f8a0bac1751fcd15660048ef281db00243d38ef11fb211f40768862859f20c445982ce8a9b429c77845418c923f7a286ce971cb211f414f43ef80123bea0c3c01300123a647498e5907de061c87382df18063a7a254cfdb01663fe21edc28311fd0ef62da82831fb50bc641582f086fb17d4319841686c7152c09b43119faa3f4c7e487b31ddd0bde38d875282e7007471340d783c63f2203bc6a31e6101761c584a88027004c7b280131ce2004c0b9805d00ee035c7b4417380ee004c28385f300ba085403b801300ba3c5c28380330b8610ac320405d8026017403b83bd1ed5017603b801306220f6c7b5823b0a0e17cc02e877b11f5017628385f306c63dcc1be817305ee0994161805d116913ce24087a51b210f6e03b801307b5126645c844387d22a2a1edcf6b0476141c2f991d31ed90d8e053836286fb156420b43118d8a0df403b801307b6110c6d7846f0621110e1be807700260f6c16f85c31eda10ae412883113790f6e3e4837c877f42dc7b9437d80ee004c1be85070b56329a1bec37d00ee004c1de8f891f0606bc11a43bd826a3da21bec07700260df458e8d3307d20f346b58f6c86fb004c03b8f170b8620c41be823a870f3dac5b38f6c86fb3dac6388f6c86c73dd47b58f171dba0b3452643118b6a3da2178c295218e3f6c7ef817b1fad0b2671485e71c5d0a267498e9f05523a72105c5d51d82179475d41f198e22f8480b41c59e761a7c79b41af804a3f5a0d3c0231e6905e68598fba82870d04731401b9fbe15ac7ee401380363a3c03b83db0025036e68b8fbc802701dc00d801301b6050c7dd85eb0429050e00980db00ee006c1c6876d1d46402c45088b9218e116c6f781a70529036e00d80db1f7601dc00d80130bd620547128fbd003a191482e40db8036004c03b80db028607c480441438bde1eea06dc0770bc60e340d7859d01b6069c19c81790f96050c1e68373103a419445083be82870e341e383c909e6104c21784310c2a06b436d8157030a0a240e2901481b700340a180da835f0e340d7820b2022406c55480091e01082e1fb85e51172242480f41af871a050c552882720e2214416441a7a0161794807414387d22c74751404d8d2e3f1201cc0ed0b71006e01c804d0036004c03b8143130a0e3440885cb0ba9050e0a18719052a1d8c86385b9071a2a941d3837282873a5435f87308073013400d80391d263a642d586a68073013403b80391d263a7c2f788748073013400d80130c3a00e4749404d80ee0f6c026414187e200943fc882a809b006c026801300ee05042e581430eda3f6a0a1c42b070505064c2814307ee05047f04143930a3f8427c8b2108ad05067fc810991d200ca02cc59d09fa2c7401981430281015676b820a809b01dc00d804d0742106402a813509310156012842720e219cc1c3404d80ee006c009804d00b23f5c0d785b901da3f6417882c5071a0074714847d0de2116c084810b0452027c0d380cd00aa1f1a178cfdf05d30e3448c41af80ee013402c801b1fae06bc2f1859d05d23f5c35e82c485d31f4c7ef42cf88f637943278d36835f3f6c75c81ae8537007471441f1871a0a5486388a114f6002478540598036004c03b805903e217cc3dd40ed852a431c3c180ec80ab41943c0837d00aa005a0f8c05903e2082e2a68fe483e301640f885ad0d4d07c614a90c703e222847fb41f182f613c202cc1cd003a016440a8e2a80b300742f181cf00b21dec40a85e31c6611ec1c686b3104e20b4838909915b60dca02cc61d0ad600742f181f104163fc40c98059035a16745ba83e10c2a0fa432d910e841711ec45141f18bc638b4719838f080e105c23d8d370f96222c3c2829f104e08ac83881ec839f178c2ce8179039e2dd48ee83e9098e42dc48d41cf9c6a179471741cd8bc61a62026c0770036004c02687a31fae16e414a90c70f0603b47ec81af1b6a3f6a0d7c3f700fe0b12076c193071e006402a837e80732c742fa84fd218a34cc209856d0ade00e2026c59d009a178c2a085e31fb20e3c07685ab0b29056e6a2820b04cd03b67ed83f7001a036e22d88b880b321045f58193071e015436a404d8ce62c7469983e9079a01346b58d9c809b2c7427e85e302f200cc0a0401b80b2006c026801300ee3a6c749822d01b2036c0b085f70c1241fc188825902b605640d681f105d20a6c0d781cd0a1a16e474c8e9701da16020e6c22d0c12058483f8159053617dc0ad82e903e20c4414890650546223c0b583ef08a2343474f87d10ee2143445e87e70ed20dfc0e6849f0c6e1de436986ed0cfd06be37382cf08a2343440240db845a17a474f8daf08de1b1414f8e9680b301dc02c801b01af0fc4012800307790166009801b009a01dc06b822d035e073c00e8e29071a042c004805901b606b449d876a839f08b41788fdb23ca3f620d7c0770026013406b861d11424194863829108863ae206bc04d1fb9006e00d8e95003626e400d8077009a0d8c749401b80ee013400980d902d6035c01283f108321fc400d822d0f4e2e0c62186690c8e23042f4831103e20ba416788070fc21f9c0d781cf0679006e012801a81af))))) (q (q (q (ReplayFast.packedGroup 6 0x60e441827c82f7072401180090c763bc2098c0eb00123bdc02a8039026211bc22a845b02930fdc55141318072015407581c90f9209f4863800902432c1477e40ed8d9e096411182270a7a08a416182e50c8e09d41938185098e21a40c140eb814e0154009803901d608bc142822701da020c5398121062a032407987e282430a1411382c304ea18cc2638825041a115a041c285044e1164041909081db004c01c80eb050a089c117822902ee029c02a87c901da01a41729091064e11bc2ae818502b21f1c3e5906504fa0ccc79c40ed89f20322075c055002600e407580ed0242129c7ef88dd028103b601c80ed024303ac02a80390d763cf2075c0550072120407583a107e2233c416879f02421204330882a8243103c24080a70026129c88d813105be481408a8b1f16922cfc12c86a10446089c5a28de90ac21a342d3840b08ad03ae02a8481007203ac0e784810026129c16f8023077903ae02a80390f9203ac076c5ef0df103ae24080eb07061aec79c40eb89023cfc4358ff881af0a14113822102ee08bc084803305ca25f40ec909120ae07f42ae405581ae004c01c8055001203b40e28fd3045e08a407591ed1baa29443cb845b0242389a076c0ed0dce3f2408480ea81db06c407682211fa903b63e4903a81af03b400980390742035c239412193de1152076c03900aa3f2401981091e62008c2138dd5088a349a06bc4a70f920c54011892e80ab078c4968fc900aa029c06b8039002603ac27c8fd30193032422b40eb9fa63cc41178177050a008c11482270c8e0b940c283270ab9015606b80391f9243ac34e80a700aa13e422b858b08b629a41e240d78ab600e2064c22f015b453403bc09b13e501568758076807302b474a80c9015a015406b80eb1d8e479401c40eb80aa02b406b8fd7062e1e9a06bc0d7019202b402a801302d63f5c07583fb18063fa2075c3f10c661fea06bc0d7019212042da80ad00aa3f5a06bc0ad0ab103267e580ad815a03244dc40ad81ae03b406480550292004c0758e9f0bd217e405682df05123a5c1428121044e0b5c55481a481d703ac10581870b0a3b4a0a4c0ed01ae03ac06480130292088474e414981da035c07580c900aa3a743ca818681d70ec407587f7075e0522076c0c91d21035e06480551d250326064817b02a6009446080550026035c00481c10952429c8f280ec838300241108ef681af03240bd815301ae0fba0bdc05500123bc402a80d7019207040bd8013050a089c1618223045211f40f381b1149a241416f8aa902420b5c11f8fdc83cf11f40e7cfe107063f6a0bdc01302f6300c7ed883d05bd070606b80551fbd03260e080d700aa004c0648473038b08847e941c180aa3f220d8cfe102f708847ef40d781ae11ec2da817b01ae01541628aa90b5606c20bdc0d708f61a7402a8fdb05e20fdc46e803106b9035e02a817b01ae24b20d8cc2f1fb905ee0048eef002601540bd916505ba09647e48025116905ee009800902f5035e053869d0621032602a80d680ff048413c824680ab004c03f80551f9617cc0648fe9050a44f4111822918ca05d62e08b00819301fc2ac801300fe01547e5869d0362032424085f30b5630bc0ba8fe318ca0484331838d18021754452882708b641fc83887b906e6087c46183cd05a2070419440c9836216ac12c84810d3a30bc17b8fe701923f8a0d8c0c3001214fc77988311199015603f8e9500aa01fc2ac405580fe004c0d880550186029c0f38f34836301fc7e541a5847e3a6a03fc1a500fe004c0d881c508be073c0048efb050a088c1148a510f563bd20e7c47b0be618fa0e2c5ab185e203a0d8c1a500fe17cc23e863f034a01fc2f991d31b3a00ca0d2ce91034a01fc49680130c923f4c2f985ab0c6e3cc40d8801d1c4e30bc7e8845f06862a2c1e689288363000c3fb81b1104a131c7e883c9197223d20d2c07f0be616ac009822121c200240d281c50026030c7318e9d1cb2474c74b869f1d3601b41a081b0838b08842f9800901861b9c0e28ed91df618cc23d883110a62d9c5e485dd1df10716061847d039e474c31f81c4839f18cc1be883110a631c45f08ff10d3e3fea0d2ce91018608840048fd302f73cc47778023022a11fc0d886410e9501fe0bd8491002601fc0d285ad00120a14111833504523964554850d0dae3a6a0d2c97f05d23a7203fc17b0922004c03f8009034a3bdc5548bd71fe9069600483f7034a3bf42f2885a834b11f40d2828280ff05ec24881cf00fe07220e7c49102f601fc0e7801d050611ec1f7428387ee0e0c85a8ed51c69073e248817b050611ec327407f80fe0c8400e8ff705d60e347fa81cf16d50c86001883109e101fe1fb807f08fa178c85a84c711a60f220bdc491002605ec142822304520024190850d1cb21a7c5548e9a864300242fa80c307b63b64319832087b717d4061847d086618cc011823905060f6c34f8ff488672aa45eb8f3a82f712440bd89b90bea1b148e98e9682f7004c21981c90186002477d817b1db110ce06184331fee0df479c443388fa0fdc1418a9f004620b484c844911f2116c219449180261244324c64917ae3f42324c285044608a422f8a510f563f32248ce910922004c49686491fa5193e3688ffe8c933f3c23f90eb1faa1d9c3af86418cbe3f4231bc47f00461b3c42181b104b2) (ReplayFast.packedGroup 6 0x58414a883710e2106474d8e951d32117c3b3847708e20eac1798de684773f242f6859b0ffa08be7ef8fdd1fae089622f8c38844319b47e9421f8bce3974430421b9dee1d0c77a40359fb600d47ec4097812e032a106cfd90b9e3f6a105c46f002908067318e990fb637ca0fec5cf074638ba0fdce3307463fc20f3cfd9074638a20f1c185114d07662c3851083a7362442541cfa17243720e4c0d30141071626c855323cd070603e88bf0fe906c67ed90dd1d2506960b685b883473bb40028e8e830f00147794183800a3a720bdc00502d905de16982931e6505b62c0829b1d25057e7e08e8f0dea3efa0a9c00500a905160028e9482873fc43b28fbe82833ffc7e38a431fe504c67dc853b1f7d04563eb87f119a5044e2238164821300840e940f381e6050a083c7511f29038606680e081e7008c38440ed804e1a22066c19f054100e60a880388107001c009407f854a17f2031c761085501567388f6700aa3dac0098f61026a051402a80631ed201fc04185070436000c1678f7280ff01fc041d1dd16ea131c1f483be80ff086c7b9800310620e1a031c06300fe141c2d486a680c7015400980631126004c0418f60818f20945d14083826a0514031c0551ed601fc02a85070be623943ac401788de0964213877f082211e403e801506f2006400b816d019a22c4031401584b20074213877f00fa0cf458c816d022647dc00a407f9ed20fc401288fd1ee901de20286630b2e17cc0f78917097e245429a8ec5061d01b600e8aa500fa144a02ec38f13b901567b3801300aa01740728f6080bb3da402a805d00da0fc428387370ac6004c7b083cf06762cec2ba846f091e244c76e81c311a901b67b4802507e2141c39b85631eca0f3c8f280c7094e2cec2ba8f6d1dba0c54489838b022a2d7a02ec05d0026141c7b08f731ed247947b6838b0fea20c48608a4280bb015400985071ec23dcc7b48f6523ca129c7b6838b0fea209c083886f1ee206446b7405580fe004c02e850723ca47b4395806d1eda23a402a8f1680bb3dcc03f807701060172075d0c10855020e2f18f6501061caa06bc66307c247740af81fb0c21020e0418f750193008c10040ad87e2216a041c6f91e2d01fe28391e510263db203bc0130a0e084442f806d8bfe01a68f280ee80bb004c7b040558b8610aa009c0391ce201dc01c823b0072141c02e801300aa01fc0368f690be61f247b98f17004618cc21e88310f3a01a2036c07f0a0e16ac1d0802500da030203fc507094e04243958f73107e3da2034c5ab02aa2c7c1f48259044e14f40348bab05c901b61f8868480ab00e402a8f6a80bb00e47388077002600e4283822100aa3dac06b872b1ed20fc4012805d1eda165c8f640558072004c02a800900da395c7398aa917ae39f2036c8d904763d9c2d681531ed217cc03f4055807239c401c8f73010601542d58013007201dc036847b047602b48708c2f1ee22a9c0f9838b188902b62d580c10046110426b835a80db01b48b2825905ba08ec1ca8f6880db01b40a98f68810700e411d807700aa17cc2d5803900ff23ec8e98cb91ed901de01c8f6680db00247708ee708363b8a02ac8d90073004c01c806d045e05dc142822700aa020c16b807f00da00e4009822f018e020c2458285044e02b403b4083802601b402a82210072035c1428227045e16b40bb867b00d20b9436081d90aba07f48f64055802600e40368285044e031c0418055019202b622780ac80ab01b400982850072089c075822f010605dc878855d030a0154237822902b21f1c8328c011d2103ae01c80550f920c5474c8e911d26009c31d406d80aa004c01c806d094e03ac52e885f1d2103ae004849680db01544dc803900da0c5402a8e9101d63a7474984810926479474b40eb9d263a6453c863a80db015407585ab00663a4474e8481185e47940368e970286218a075c05501d600e4748897f10bd03ae3e48038815b03cc1214055802600e40768285044e05dc11780eb02620b5c02a846f00ff115419f82b90bee0d1a03bc07708ad015602a8013007203ac0768177045e08a406b8285044e04c416b807f001208840a0886d098e02b422b407f850a01fc482414184524794255829f08de11541a3833e8263004c01c80eb01da035c1428227045e08a4110817700aa0b9416f81d9004615740c2864681db004c01c80eb0012015407684a7021204c42a681411de104c607580ed0072042402a813102f612047ef802507e201748f28ff082f704c402a882b026203ac076803902121ec402a4131802603ac07680390212129c02a85410902172c8f28eb7034612aa076c0ed007203ac098846f08aa116c0048efb0b96479477c89cd1de904c602a80ed01d600240988efa81db05ec0758055007203b416f818308de120422c84c71fbe150433a4183804616d48f287071fb103b60bd80eb00aa004c01c803301da11bc240845508b23cf47ff845b098e18cc13a865d11520b0c11282290d223fec34186ef052903b602a8013007203ac0bd803301da3cf42e58b2503463cea076c02301d905ee01c80550f921aec16f41318012172c8f28ef903463bd2075c00901d63bdc07580550072004c09884a702f63a2c0c1846f08b2131c7788025028d05ee27c845900123bdc237827d218e0482098c03900aa03ac098817b05bd)) (q (ReplayFast.packedGroup 6 0x1f5c3f891a88087217c018c031008609141118259055e166c7f191c30b3602a47f14031808600c47de403f807e0582021c58d008503d677a806d1df1010e01880431f7103a61238537009b04a48c9404381ea00c40218fbf0716269c7e0804d0e723892026c38b068a0d2c12a81851f86044402640438086069c7e085850b8d010e06683a102d63a3c02185b9216607140d780471f8603a427281f281eb00c407a8fbb050e00140a1c8e11f7103d601880f502d63a3c7dd8fbf1f72015c1c58e25003a050c1558fc281eb00c407a41a9922e2be40f740f58b3e17b47dc87fd1f8a0bac07a8fc283071ae474a413587a61272054c191072646d204ecf851cb1024e1e98035804200fc213403182d6024c01a81430062086a01ac59f012605ac01a818d04aa1c840ea81a913b500d60188fcb1fa2117c01a81dd0e623f2201ac0311f963f4422f80931f9a167c00291ed1d223f3c0e5851e8063024c018803480db117c1c5849880af2d3405a403582d6050c0ef816b0286167c2f680350716015c114806d013a2e2c5538ffa813b3bec1128ef880db167c03681bd1a02098c7fd845f0eb21cc4117406d806a064401a838b157a07ec0c140578716167c0b38345030a1ab455e8efb1ff6117c3988ba3117208bc41283e9000a463c58e80f2806b3fbc1128ff08063024c0b5814300ae024c01a822900623f8c1c5806d1de6098426d90551c561fac3f890650ec61d74679837f1e6a26647eb406d9fc606440888fe5025e0512018c22900da027407386a523c200c204ec5ed1dea3be41c5845f0e6222e42218ef080db092c2cf809d030a0d2c0b28587051602a43d681911c5a001474b83f7039601b204ec24b045217b410b8259015202747fa845f15461cc41f48a8b1fb5027612580a9013a00142f380b50f2a04bc7ec40b596ea46448cb91dc813b001404e838b016a04bc74d845f11720fa458e8200825f073c87740b58bce079c3ca409d9c5a3a5c00e86f2806b015c2cf85ed0126059c0c280351fc60e2c0888fe5210e3f5c04e826102e226743eb409d868a38ac2cf8167030a3bcc00285011d2900d62cf8167030a015c0498035016a3bd477c838b0222117c45c8ef7174618846e4881c806b0d142cf816702d601d42b38361057a0aec04e8527014215fc2b78abb025e001407884131cde05ec3ca8135006902d613081710fae1e8484f847d016a1a1c479405782d6024c0e381430b3e1b9c22880568287063412a8721001a276c23481a880af0844148830102c2419482f88770fe6050c8388871187a243429c821f045206441c58dcf0b7e16f47f48ffb0942086422f8d6d06de0bb402b421f82ce06146e78fe917463fea054c5a90151071e2cf85ed0126114410f822904aa092c18081610fe621c40e3818502ca161c692873b0e161c4c0c88fef1ada3f8a0e3c29110ee2cd45c78873038e24341c585bd0c523fd47f2845f0c5d071e0b0887106021fcc7f78fe31fda117c6b685cd0432071c29682ed229d087e2cf8167030a0a4472e8873043d04461c585a90e6e088412c90e50d8211bc3648110844305c42f087cf08de21bc40c421f971e087c7f681cb0b323a5a10fc295071646d210dcfd31f9a07865028fd083bf3fa47f1805d1fcd07767e580e71ddd075e002821b1de1074e713876f1d21024e04980f5831a095439080f513b502b61c68abc812702b40d3809282ab3a447e98e2704c600741aa4093815a168c2cd8dd902aa3f2c05680cd02d607140e18093035e133c1968b3b03ae240487284c708de097422681d3122d075e370813b085e0e5a0d7c59b0b0e2d0c0ef41a7819a166c0eb873f0b0e05940b4819d171905560568155034e07747f48263019a166c68081d70e7e161a0d3c0ad02aa3a540f08fe9035e098c066859b1a02087c35c81a70b120b6c48e421f8be21a620d7c0ad02aa07847f482631d2a166c0d741c58cc617c48f381c509b21cfc206842d118d06be0d78d01037a0d5471541e19d2a168c2cd87371bb23f5c0d783f10cc6479c48f81c3012637ac4808835098e270c1db832907a606f471541558b46166c0aa8dd90b3607840ee8ffb04c611ec3b288b30d561ca40eb41e18b36117c61c81dd0e623f7a0eec73703af05248f341558b46166c6ec859b02aa3f7474d83f1004a198c0eb8ffb0eca0b3a0ebc5a30b36244c0e18deb087905562cd845f187205547ef81351d3905562d185f10e6e05543a7865882ab1cdc2d1859b0386024c4808663123e131c1f4844b1bd6212a049c0cd0b360c9c07081e1012605920a4c0cd0b3607740eb858709bd03a62cd8562815b03a40568fcb1f9e05247e480e710c105262cd821e81d302b42cd80e90bda05247f28fe904c600147798e5d090214540aa8b85105a18b469f41498442052407380051df607de3b28416829308bc2f383011cba1d940028efa81d317b440140ad8b3602b42fa87fd02923a447e78fd304c634040de80e91c4d05262cd85f50ffa166c0a48e9b1d2a089474e414983ee05247f28fe907ee072c131838d16e505262cd845f187205247fb41f79ff63f9c7fa826303ed08867fa82251fed02b62f6823b015a166c7e785e70ffa0882056c23b08a208fc0568e9b1d2a1e541c48e9c815b02b42f390871fea1c8c7fb423f8dce1a7411f8a61026a421a11fc5b10546) (q (ReplayFast.packedGroup 6 0x6140a6807d085104860b6871e81eb05ac018800f012e03d208bc46704aa195c05f80a081eb00c446e81a4812f13e40058809061e13e42468a4b08a60bfc07f80f9064a025a073c24b039102ee130863880af015c7c340ad84960d840b340a98ade15143a6400f8b1a003a037c339024100fe22f864a801f003c7de800f007e00c47e5806f1d2a001477980a90be60ce43eb87f10b3e334a054cfeb1fca3b5c43a85911cb901be0078fcb007e00d400786b91c560e343b783a302ba1f5c3f88c6519a60d5400b8ef280db17cc736400f801e06340c288790b4200fc018806d00de237c0de913d1c4a3ee47e286b3071a466c4138eed0efe0014473406f807e039c0c681850b4200c40378efd0bca3bdc89e81dd015a3bea037c18d030a09542d08031000a02a41a2806e815325fc89e8e91015a3a72037c005031a06142d0803100de05cc3498fd3227a43aa037c5a1017647d42d881fb227a07f2036c00f031a061412a806f052a01b48da406f807e01bc180829501ce09542d080a90eca3bd489b8efa817702ec0018277087a20c43eb8781110902ee2f785a1003a07dc71691371c6501be0028255031a06141a282950b7205cc1c691b4801f00fc00780db1f8600c403785e311be167c5a68fb902863894175838d154600147e2875b07d23a3c2d4881d00fa41943c0905f10ee00640988185019a133c26c816700820592037c31300db0e347dc401186b20d5c12881b91645003e0078035007d003e008806f0bc600fc07380bb001e03d40ee400f8bc6039c018800500da05cc1b4843d084e1fbc84c888120be41c47e8845f17921d6c1bb844b07da108424f85310a12003c34e887f0dee0502036c117128a01b44128e2d027a3a5a08bce311d360e8c7f74093871a229a037c03f01ce0a543b1806f08be1b7426385ef012500560a4915c802300fc2cd80bb0062039c08b8da71c6a3ff477e845f000a3a7c00e8355000605fc1318853104a0f545e4875b08de004400a4117807e17bc0bd80e7006206c408b81c11ddd045e22f85ef02f617940188005038205cc001817f104a0f3408b875a82e705cc74841c188be17bc3ac41178bde166c1c683c91f9e198c08b41b19222168c477417b81ce0a543b1806f08be1b7426380938c860dda037ce311df21dbc0028e9a807f01bc015806f10f206f401880931d8e05ec0378879035a095401f8e2a812701bc0bd809309a217a40d88e25004225e20d8c17b00de024c0c68185101a00840b68e27071a1ab444f409390f206b412a8031012638d20bdcfbb1fae01bc0c68185036205ec7e48ef1071a1ab20d8c67304ee2fec34987d71de2006c00281b082b709140a2c223021627f405e82b721f9033e0d78b91098e2632037c06f17be01bc01881c1019e3b1c7eb8fbd068a08a40de84db05460c0477988370fe6100479a8b91079a3f2c0878144819f070403780cf09a217a40ad86dd1f85056e1a28229069606f426885e909b61b7477c83010fe6100479d800502b5033e0e0806f1fba3eec22f83450452187c799806f037a2e441e6834504523f740678376838300c47f58fe10e663ff20d7c10b10361f920c3c251037205a2037c59f00dd00fe1e98021007d01be157806e82131344084406f80de3f0c0188fc71f762f947de406f80de00c40c38031035e3b1c71587af1fad06be3998fc880df00c403781879d6e3ff47f38fdd1c620f4c318406f806201bc0d78ec71cba061a0d7c45f00de1cc40028aa91de101be018816d00de3b1c7158e951fae0fc4417406f82da00c40378df31c6a02cc714406f88be00c41e0871f231e213c74988530a9a0d5400b8bc880af1bec87e403580ae2dd40379190806300c43e4803482ab05547dc40358b1a00d2075c0eb19d5038601083d0806b167c01a40638322070201ac063006a3ee401881031f9a158c7e9816b01160782021c1bd06e900d60188063020605ac2b1808b008600d47dd8fc31f7e3f14251838b01c2209c3fa81a281c341c443791891ade3abc71240358062040c0b58563011600d46f78daf08b611bc070820309f63fc40d780051dea0eb442e41af9b5e11bc6f7845b08c23a5c0e38e2c81c33f647ee8fdf187a1b2c1318990806b05ac01881030ac6022c07081af006a3cdc79d8f3d0946001476c4035804e08d40138ff106ea06b40de80351c5906be01881030ac6038453c81af1d2e3a741ba8739037a37ca0d7c0310206158c07081af07161fd4413882d106241c43f790c12312334c6ac856309c63bec71982690a9e06f433283e3222d06be7f882631a020d540de8e2c81c305ac0458fd91fba01747ef4063806205ac2f6887b00c63ee47e78fc90bce0a5472e88391dde03842d78551098e2cac0d5c0051d2103862f3829120be1ff47e98f8d10c23a42031c03101c2010c0bc80631bde36bc22d846f04063f642f38fec80c706bc0e281770592018c2f383d303563fb2031cf3300c63f620e2c4db03ad06be3ca820d0bce29e411a8fec81c300c42f687fd008605e40d78def1b5e13ec23181c5000a45f4055812b013603fc16d80e0838b36bc2378def08b611843ca82c9038a071e46783d323d107160b58fdb0b8a3f7c1fb8572835f06bc3c885e7004e3fdc1ba81ad037a0b2401ac3d3006a08a445541af9e663f7c1318375037a05dc164875d1156) (ReplayFast.packedGroup 6 0x16fc3648bfe81f70ba402f805d0b46164c07d8105801e00b47b640fb801e12ac7b684070fae06246e781710cbe3efa076c00f1ece00b47ea40978b26126202fc5ab1f26025c02f85ab0b52168c2c98f9f1f3211ec5b3882d2132113426390e307920fa41e68d6a80bf16ac7ca80970b5216ac02e85a31f3e3e6416582a908b600347d0405d80ba017c04bc5ab1f2d017e02e805f0b563e742d185ab1f3216a42d588991f3d017e2d58f9300bb01747f3805d1fa2003c2d485a30b56017c7b88097071600b40c59053157a11ec24d901e812f003c7c7802d209d017e7f7800f0b26163c7fd82a900be062c7b8405f96ce209c437907120fe0e2c0078abd01de055c1b985bd035a3ab202ec5a901da017422f805f0316025c1c586eb0d2e18f4114822d04b2088c7e240978b523f4c22f88ec80bf117c00785a900be23b47c0405f801e16a41c591f923e101762d1800f01da16a42d5805f1f96025c7c5805d01dd025e2c9818b012e3fa41c58d6f133a222a04bc18b0716410c04b867104b2098c11482232011017e007805f01f63df4814902b031617a41c98a4881f7003c02f80fb218e0e2c3b18cf30cdd03ee1d0888b052a17a476484f7209903b607685a31fc503d62f4810881db168c2d48fcd05d63fc206bcf971e4602c477440cf89d6202c23280cf05c503461e49195078d033e153914c819b19341e440c9801a3ed2027c67d001e05ac03480c9019e003c7b380d10b52033439b838d0e663dc436b804f15561b0476e846f07ae1bc42ed845b07be3c5a066c00f1eea13441c68be515660332068c00f061a16e2067c0c9001e3db47b38191019e04447ba40cf801e0e3c02a84d10f7903364248edc8193003c7b5800f10be3d9a05dc5eb0a5101b622f806c816b042c42a84f90f9902be0358089197603e2056c189071a1d1c28740718abe09e43b98162808709e427c8043083e042c22c87e5229a091c07c8485010e01c403982310635013e36b85a515761cdc6eb82530d8211bc0c2804e8153116c1f88aa28143389c00f8f30812f410c82086352079022e16c827f044d01be2f790bc80c702a48a6404385020b5c113403b9fbe179c7fb40318e22034407d40239d9e0014789401b8036237200cc5e30fa643aa00bcfd1226e3f3200ac38d1715003e2c6800e8023168408b846704aa06340ea839f0141003e00b85e3002a0044007803111d6237c01a8042802f00547dc80150022014c00b834b030a0c041488b350f0a41940d1838d19f2300200bc01500460a543b18e25124a3eea00ac59f002a005c00c803109b6429c01a8ef0802b005c00c85e30022003c018801500764414875840917e215ec77780bb03223f3201dc01502d6003c01d8031020a178c007803100c60ce408a40638bc62484021c409011a478c1ec83dd054e118c5f891fd130500560188043220a005487540438bc6200c0188043022a431c03188cd0a81018e2f183388087429c77885e3002a01bc77b403b849a022a00bc0170b36003c00c83012182217c7e68b1b1ddd008e3dd83b5001d00660028010802f003c00880051cba217c77740118b3e05ac00780190116005c00880311e5e3f1c7478fbf1f86057c4878191004616e4475803523da38947e283b90c4d0066066801700623ee4747838d0076178c47588df100600d42d18e2521a201f40d48185015e00640e1877f09b2209c49e403b9d1e003c7dc83b510b60fc43dd8fba802f05ac007801701160044018803b1f9a3cc42bd8e911fa2008c2e183930322182c38e888d0f3100ee018816b001e005c04580110076010c04b802300c60e8411a84aa812f25fc74d8e97140a47b474e40638062003c008801702d6022c01d80430bc6018c06485950b5202d446e4063804600c40b580ad00ea197421e82290fe21e0410c840104e2189c7f940439e6e3cec47b8a0523da3cf201dc00f0022180401d4017801e0484008806314f2005c2dc80310bc617a440180431ffd018e008801700c600d47e440638062018c2f18803012e03244bf80d714b903260188023039a3f840648540812f00d47994063801e00ee2dc803b004a03b201dcf33004b0ed43dd40178022005c0aa81d3167a200a00bc0f3006200942f18803002e398c6f98e9f1d3a1d7416687f110fd005e2f188030062005c7058e35019238ca00bc5e3100603341c6801703c606a200bc03111ee0d540ae87dd04c2005c77b402581e616e2008c0f502d6003c018803b002206bc27c80251f7623ac26380971f71009607a803b001e00c40b58011035e13e403184c70116041404b8e91004a06f406741058bc63adc46e84ab0fa628142a0409782d6003c04580310522041443b8e97037a0d1445b83b51139018e0b5800f01163f247498fd91fba0ed40c88a05025e3f7c3e98fda807705ac018800f012e03d406c811302da00ec8828a5d071a1d0403184aa82273f240f38e9281eb03d40de8112820b0fc44a040f5801e048406c803102d6025c07a8031020a23ac0b68fbb007704f401d4121822e0932082c16d006204841e1403b88a23a447138d7f1faa0f4c03e84ed095a0c0414a84c9099a0fac3c68763007a00ec8c482f507220412090c1310062048452e83f10e820f4c583413d871a216c14a83f10ec646246f94131819a00c40908a5d071a47b42a082630352)))) (q (q (ReplayFast.packedGroup 6 0x11c0418149008e020c00081ad23d63e4c7cc884117d60ecc3c44001808e01f4041800100fe02a40a180db1d8e44140c4805f071a2af4047801a81b70624882838d01ce116c6d6854104c60afc06d85e081cf44141c6818918b214cc06dc22d08de195c75b40a9808e01f4000808300a23e540028e7f01b63e5c7c980a91bdd036e028808b81661cc203fc72b00a2025a000c04700022364023807f00eb045c041807480ff011c03e8451000243ac2f18083018e3c540c4808b06720e3476b87cb0fae222c55e8093193e143c0b8816f1236117c22e81e904be244403f877b0b7e0422000c07d000a011c02a808301b6187422880e7079a0f840008111000206242f18339071a2c1c3eb837307d205bc40e81c320ca1e0426c88871d2d00060c48e911c4e225c000801d04c6005e43380171fa5039e002804700aa020c06d85e3078e0ca41f480e702323f340c08b911c4d0466002804700aa020c06d85e3078e0fa40c4838d11762a92073ce9108763a5a06dcf931cfe178c34c83490e01031e08b80748117178c10a90ea80fb011c04580c700fa211c46f80091e2a06242f186f91dae036c08487ab123643ac23d82eb071a178432f891081b706242f1839301b624442ce82490446096425a8ead031d036e1c9868b08be246c3da8c5880fb011c04585e3000a015403e80130df2017461780db23ca039c7cc8f971f3a064c34a8f9f023208a40ba40e7a3ca1144617861d0bc6062419c81110f963fbc7f1815905d61ed47f840db985e3e4c7e58fd101b6062422f839311da31643da8fd281b7178c6ea859480fb011c045800500aa020c7c880db1f7206247478fc500fa38945ba83e107d20ca421d8fbe80fb3ee42f1807d042a0e347de88bf1a6d036e7dc8f9100aa06242f185a90d4e1be41a48e251d1e01f406d838d22f2226a063c1170186039a045c08b11ba05e45e780c7005a0522063c0470229022e0238153008e03ac063802d0115031e02380eb0012050c0c49105029a3b1c02e80c706520f341c68c9906e5031e88284ab031230bc75b8371018d0536004814323ca084c255414188f63484645408b979e2e24253808b0c463e5c1828f9f1f3a0bac7c941399cd23e52075c8eb1eca00b4073c0831f2103160ca8164808f002402340938bc61d62023c00f0bc6011c01a80051f2639fc380869880eb22247c9404781ce003c0a18075008e06f41a5819d0a6e042c4918d44808f01d4007814301ce041c04981b50b0e14dc09280ff01ee131c27a852109f63e5c02382e3018a133c0d38b3a808f003c0a180e70126161c0da8537024a03fc27d8f9700ea131c083859f0afe19ac07585a3099e1cfc0d391e7085e175c67280470dc204e487240eb801e050c07380930b0e06d429b812501fe13ec7cb84c7020e031616491d704de05042124093801e041c03a814301ce167c2f1816902ca06140ce853704a2076409280ff01ee131c27a852109f6026c04a8f97018a19ac30986150dfe15a4002891f1cfe475c04982c8818b167c1f382e3222e174c2e88139098901d6007814301ce167c00280751cfe03140a180eb1f2d03166d78def018a026c57f40eb9f2a3e647c980b301d505263aa8f9481df167c07740e78292001415a8345033e065c0c2800f01ce116c7098f991cfe0c748b082c68293167c696414389a63e520a0c3d3019104f600380f282630544041412f871a1762060c31500ba0302090c5e30c89045e00780e4822b141c7bf4113805a003c7b981050946096c7b84051805a003c07280511ed104461c5818b0bc62c044ce905b2182222c4d1815702fa05c42dd85bd053207d417781e9063210748e841099fda17947f940338b3e00ca077c50b0b0e304a064c45b08be0322076d1e508563e62075c38b0fea209c41690712132112c1d4836e8167116c22f800d1f39025e0418f6080c7017c1c6890b0a31014602f8063005a003c04b8f6b0a0e353c228861d00aa014c373829100a23dcc43980b304c20e02059c29120be215c059860880a30b043f7829120be098c028847b2116373c6b39059099607ac0cd40b383a2416204bc05f10be018e37380ec80bf17a4076809700be00b4007850700aa3dac8f284e310b202cc7b985a9079e121c031840314a902ce0078f6d04c603aa04bc05f088200b400788ad0e61017e33085e900be3fcc2d185970742003c39585e30fa632e47ff86e51361017e1d0800f0e5617a47ea83a50fbd01762d180231fc6025c02f818b005a008c02e858f01663b1c35a838b1f9502ce2d4805f0046025c7e5838b03163fa405989a3051e1f1a059c18b045202cc3eb87c31b9e09641118fbc81670e2c059409780be003c7b5802381de017c00785a91ee60444077805f00ba16a42d1858f00463fc41c5809708b602cc3e5888b021102ce2c9899c804700b42a0802307161dda011d051208e02cc2f483b10045044607785a91fa503be02f805d0b52168c30e80ef01f63f340c581111f72281c6e7822b0fae1f3c3c1876320fe21bc0f641118cbe3f3425b802d220a062c2c98c5f02e208a4860884d08b627545ff40fb801e3d9a077c05f001e01742d185ab08f60ba407d838b16ce30ac413882d08b641fc43787ef115e042408882291ace03bc00685fe8223003c5ff86c90d52096413182231ec904264d1818b0452) (ReplayFast.packedGroup 6 0x47b42a0405980023bc201fc083004500de019803700023f247eb838d0c1a3bc201bc03300461b146d78def1fb211bc7e4845b040500ce0118037007e073487580070066004a01fc5e30d321f240418bcd1a660f3402c805f007e00f202fc001084605fa01fc5e300060da40bf823908b6120c81b40378bc61a647dc4023806e00fc011404780363e4a01fc01b00ed00de00d8f950036000400f8f91006e36041f083f901ad00de00f801b006d007e00d8f150002178c7748f93003e3c8c02387011cfe10248f18bf1098e00fc7cb40478036178c5ba83e123ba0fa437484c722523e5a00fc01b003e038c1918e12807f006c0008ee91d023e4a01bce13003e031c79140239f2a006e01b8023005a00fc023805f0bd2006c0f2836d1d8d006e02f85e9008e00fc01b8fbb004606248cd8037005a2c54116801a80bf00dc011802d1fc2017c023803f006e008c01688eb071a0eb40f2860d1d8d011e01b8023005a441201fc037004600b4000803f214e3c3201fc0370002418a01bc047006e008c016806921d63a448f18409011a0f340368fd304d6063c01f8fcc80db02341ec856b019e3f440368fca80d3011c0118189005a178c19c87cb0fae143c0b8822904b20984034822311bd01a602380230312178c19c87d702e2098412c87cb0a1e08a4228861d23ca04441118fbe808f1144011802d00022484777861d0222479477a403782d60004029800a8047003c02a803701ca211c04683cd0046011c130818f23ca3db2023c037001e039442383a102d601a201bc00f00aa00dc02f811500461cac7b28f6700e247940894037801e3da2011c00f00023b72008c3ad025d00060088009000223740a4802d001e0452000c0470116008c03a801100fe00b43a084ab031200040bb83930e5a00dc2c1408b808e06b403a80090022178c2cb86630652211405d8569086a13642678917027607fc183894880ff00240088f95001200440a191eb001201d470983d30022050c02381ad00463e643cb8193072645fc73f881d104a21dc82d85bd0cb609b47ce829d1ade3e440388f9e808f01d4004801100fe008c023814301163e6470983d308e9022e0088fb10726064c5f582970f8e116c0648877001a3ebc7da8dad1ade3eda023c011000201fc011807502ee0dea011c0110046003c7b480230022002404781050322003c02a807500be384407583d3072601c48bf8f7304b620744328f70804700440048075000205dc0118e1307a6011a03fc011001201fc0458f95001e054a047c72b001e050a045c07f001200448f5872b001e134a03fc59700fe040c004808f09a501fe0048011000201d40bb837b1f2901d6004809f1f26002403f809f002201d47b0814902860e340458f9710b200148f280ed1f3a39fc7cc905b07e2081445c888b0f6d027e03f807502a6023e02f85e9000200b40c48f3f094a009c1a9407f802201d40048f951ed200b47f090ed002200247ca802d1fc206240008f33071a01fc7eb868f1fba023c7dd8abd0035023e008807f1fae00247ca8bed049205047ef407f802200247ca802d01b607947dd4075801200440078f950022003c0048345037a167c8c0814902860d2c0008f2300ea040c7cc4075804e003c0a485e30b6234bc1a88667118e0f34023c26f1f25008e00880091f2900460088023011a01fc02e804700de0152023c011004602342f183c707fe0f2403a800100fe03342908d6101e6002426383e9008e06240e68fcb1d22389c06e820b108501fe011801104d216da011c00507c20f3400880750002178c079802300fe3f2c001823702fe20941c2845b11e204ec48b8dad0b460af41b386e118a615bc22981330e7901fe1f0800101e60f34137403f8bc6165c48f84cf0a921ff43a2402380ea00441ee83cd0002178c220807f00462c1c1f483cb164e247a011c59707c2110401183dd079a178c7488f311c4e3f54119803f035a3f44422872518f901fe1f0800101e60f34137839d11e1004603a90eb00ea001400085e306721f5c03f83c7079203441f484310a8e15e4551850308b636b40088013108e3c540c4889502e2237c131891a8023178c2cf8011061501fe2f183390fae0e3403a8005079a0dcc40e807f001e002478a407f8f0241944bf8013108e221c78a4075801201d203ec0ef02c900f62f1803c80eb000408b8f2300ea384c00f80778bc61a647c94075800a045c01a80830002011e2f18f231f26038c34c403d8d323f2a000c07d0002011c03a400180fe01f40238083011e1c540008185032606247cc85e30b2e198c48b8a2d00ee12fc3ea4001800206b403f81570f9601f400285e3007a0ce4748403d800206b403f81570f9601f402380830bc600f419c8f92807b01f440a8001035a01fc0ab87c720be1f2c3c5878120ca027c1e6803d110e389a04fc07d011e00040d6807f0a4a09640ab87c720be05bc0e187cb0ec61c5402385e3078e0f2437483ff09ce017417c80a901aa027c18480f106a20824065865109121d12054c5e30986417c3c0906508b612ec09d88872319023e002807f008e020c00081ad12fe3c5464f87c720ca1e0482f888721d501fe023815280fb011c0a9807d000206b464f87c720be1e04832802d00fe001452e407f805a221c882407d808e020c7b080470106050c02380831f2a)) (q (ReplayFast.packedGroup 6 0xb8c22d808908da012c12783cd085a10dc0208073021a2362039c5f100e501fe03080490106010c0268817060608a40858617010a0ae449a845b097201fc043c06b009501fe0d6800b0092010c1e686070bbe01fc26387e505860434012805f218e427c3f982191ef23ddc0f88ede80ff007c03dc08300ee224a039c05d0ca50186095800b0086013418181af09fe01cc5ba404d8086042c46189fd097a0134235800521fa24dc1ab859d00c20b848c9807b02561f62026c0050016042c02680570b910136085804b1186002c25e846d0a3601ac07c40498016010c085807f00921f9407c812902461a0402681b30b122f5412589fd097a43ec655846d00d6148c025404d80921f94085807f01f204a402181230d020b540058b9119ba21e402b824704961722024c07f0016042c024856f037a2e44002809c809301fc08580490aee146c0028d50809302ac5c8807f014e021c0248035001613fc17184bd049614dc0268588815701fc0538087006a002c28e859f126613fc0c3918101d1029e08584c0809301fc005810b0af215fc044804b000a10b46a8804908da27f487d818c8093042c024807f0496162409481f900f1027602b912f1aa101fe08581bd069619e4133407b80161f948c9851b11b5015e2bb85231aa1002e08580bf08ca118c00580af0096015c09583e480af042c05f846508c6002c057804b000a010c8c98aff01f2037c03c83270d01004e3f282fb035d002e00980bf00161184233846308ca116c021810b00ae06b40de81bf036e01540d7872709de113c1f2804b07364664295807b069e049419781a12326032c19586c71256177c02f802520b61d8c0ab81930312226c7d3407b837a019e02a81b7037e06b412380d313fa0196114801e80af11840218b911a8a0f941a884ef024e0bfa009c013007a06f41a88d4480a7099c21c8b90802b3e4c7c88ee9002a3e7a021c15b0156014c02b80431f2a3da40f28fc88087015c27c804308ad015e02980ab02b6042c0a28229047a090412488151f2a04fc7b48fd71fba091c22f80e30312208a029c05700a627f4085841f027e088c158824680af014c111835f13fa042c05e90fc80a7042c11e8241027e091c0718351013a01fc1d0810b00a615bc06a8057026e06dc66e40578ade15dc8ad86cc80a701fc04c8053021603e408580b880a70f3426380df07ca14bc2a58549232608741d0809d00fe026405580e50452056c108810b01b23544053800502720154038883510661e3c83f80530e920122029ce7f074204e403d894300a60194033831f023a015c7cb87bf0f8202cc3ff88e3028e09cc39a8c48813b01fc04c80b480ff090411e810b07be01fc231813f048e038c1f2890309de03e203fc3df00fe08f40858523172204fc30b407f848208f4085850507be0924236810b0afe35841e683df097612c407280ab1cfe0e8409c845b00521dd403f881f106e02740688fa481cb0514085841f027e08f412380e519ba056c04f805481cb107c085813f047a06dc12340e38216012c1038b9081c301f402a40b98172354205fc3df016b230c22a80bf14e502ae0ad80828087118c08584f9016a215422c80430155037617d856481b7117c04740d782160cbc14682b1055a27f2068c4c71c2e33048ee8fad09a23e52000c0010f5d033e000814a819b000407040c9800218ba063c00109b902ee0008312816f00044f540b380021382058c0010b9902a600086d8813f000433e409d8002043a049c0011231023e000814e811b000484d408b80021b7203fc00114fd01f60008b9480ef00042d9407580020b02038c001077501b6000885a80d300043be405f80020c0202cc0fd06c603da02bc4151f51014e0298fa307ea3ea2029c3f707e23eca027c0011ae1011e000872e807f0004108804e807b167c87f858700f900ee19b80fe806f000428c403380020582012c0010529008e0008024803f00043e2401b8b1a015200cc00110bd0046007802d00a9000e2dc8001800600042f3801100463f3a008c04700070044000c0330032000c041801b0002007c0598092803f000c041801b1f26000c041801b1f2e0064000893903b64522000c0190006020c00d801f0066000438b8f968067000c04180468003000400180190106007c09040018006020c00040038b1a000a000c01b00023ba2011c80101050066001801b1f2a163404140038066000c01f8f330b3e006446e910511d601641c6875709e6017a00cc003007e167c0118001003200dc36289071fb23f240bc803b071e2e2c77840378452008c01f8033068a167c000816702d2065c0dd8056803300fc5e68022800700cc0118019010600dc01a800101423bbc7dc8f310162000c01e88250d8a23d41fc40198046020c2cf80330002001c0298eef1f723cc47ea8e910d5e00647e94053804600cc0418037806a04f40e64033804600cc01b8053000e004c01a817280a7020c01a80070002178c04e838d042a2f4c0c1403780b23f2401b803f0046014c5e68fde80a70e3401b86e70066036408d882d115e1e7c240803f1f762e2c13284f3045202dc35582e7068a150c0b68053023d00de01f910511d601641c680370902046c13284f3105a22bc33b8fe0806f150446e859f23d900ce019803f0b3e00dc46e9105071a01640ae848100bf) (q (ReplayFast.packedGroup 6 0x117c03a90990f263cc400086b71fa9003600a80091f923f2c00d845b001a3f5412a887921b6028c26881ad22da389c08083d30059006e00d80c91f99006e00a8fcb001e3e4c0048fc90b4e066430d834b1faa03d47134009801e3e4c00480070036000a004c0151f96007401080090caa3ee200ec02b002a3f447e5845f01b601dc1e684c709aa372c7ea4017801e3d9c0c4802f1d2200cc7138029003a16c40118fb900b6005a019c0250cba0014798402f801e3d9c05480231f7209844304023801e008a014c00f1ece06247e68025000600bc7134027804a003c7bd80050a2e3c6200dce91003a3cc40028e26803302dc7e440158032006c00780150047027c7b3401b9f26001c00a80390035005600c8023002a00860078f92802b00640118fb900423e4c7b380150b2e00940138fd30ffa45c420c81aa802b3f340c58015045a3f4469380c6804700640118fb8804f098c05440238012008600c80211c4e008c01a80268047008c0018fc9000e249a013c0830045008601380030042156a013c027005200447e440278046009c00e88c8804f009c1d091710df1009e13b87f1004e3d9c0118037042215ec6c88fd30b5a01ba013c131004700dc013803304c2008c07d803d022e00ea01ec03d00d23f4201ec04f0d620282011c023004d00ce01380231f25009e0138f931f9200cc02880370077084404680050af5002e002800a804f00dc01e803b00061d4401380051e4500f601b8f950077098410880a9002500de01b8ef100463bba01bceef071a01b400183a7006d00ce0668e2680631bf40608f28805b3784038401f81063e4a00ac7a90065004e0078f6900c63d92005c0c10f0d0006005801500262224000800b805a002c028800f1ec9005600f84fd163a34cc1ec80830b3e005487f803d000e14dc1fe8555066e104c386860307e5007e003800502da000a00ac1b50189004e0028107000500067c98083000217b42cf803d05b6004c00a8169179a007c01d8def120e026c018403b807a0b6c00984af0b3e43fc5e686df02d208a41cc803b07fa002407e812d092a025404d84c5061d00ee8129023204e408436580b0802b000400a401f89f6131c27e90250116408200ac03d002a007c27e8fc8803f0b6c01d870c802b183c6998fc88027167c87f803d0bda0034390825508d215f44ed870b0e761b8a000c001010606f4008d16d00050006000800500220f3424e8083019e44d4721401186ca001472280130106390422f84af0021004e6f786c508b600460648e428017030c16e800521f2129c005802d1c2222b43158f688017004425382dd21f2020c5fb8f9d01863e5400980051712459411483d3026a386c0058713002a35b2005c5ed0e1e1c2c0058611066208241b54015910201d2008c4a705ba43e40418bf71f3a17b40084013894e0b7487c808317ee17b41e680151f3a00460418b8904520b7400884c70e1e1c4c0094015805a22b404740139f2e117c6358d6c8023020c8558f9680171864309843722750016021801104ce014c00a8041001627f400f91930c4a0244002834f18610016005801104ce042c00f8053008600548c9862501220014340400b8082005400880531722099c02180130a3a0b8c2a5919317fa18141a8800b18620242005c0150086004c008805300822e4428e82e30a96464c0248bfd05f6095c00583cd07be116c0258c2f0089012e02e804580fa2362020c4bd0082004e00a8043002501060058011002a2e441f08890802b00445c883cd002a116c04740158092010c00880531722005428e84f505c6021402084bd01ba24d2020c0111722012400a80530a3a13d417184bd008602144d58d44802b042c07c8015003f00440298b9104ce230c4fe84bd0a460b8c095812701220d7c8794015802a1f9416d82d50022099c0248043003e091c12b820f04d9007e008835f1a89005608580f9002201ac1334011808600441a680150fca0b6c0d74015809200440d680410a96151c8c98327002a011403c805500ca0124020854b232600541e68011064e151c02280791186116c0704015802201042a59193058615142a4856f0ae22054024810b065e0d3c0058043009600544fe8c311ac1005622d81ad010608a488680990d1a032c361804d002a007c7b280631ecd00560418014809b3e547dd8fd71f9209ec7ef4041808215dc2bc851b0a3a012e0858d51000a3582020c81500220d3402682db0bda464c19b84b3069e0d34024800b0086095c2e440118086042c020805700b20bf417085fb00ae042c020804300160124041805905860bf4170801100960f347ca813900c2131c4f9856f0ada03e42ab81b7185211b45ea404b809601040858d608097010400580490106010c085805700b20bf41708011058615e42b8857f13e6131c040870309fa3e5409c8061079a012c21f86111aa21674236406180e220dc7c887ed1f2d015e024804100cd0136005804309fe06ba020c0050216015c07c804323261a0427482b30e0a002c024808301ae0134114804105c601840528617005a0ae43618014808315fc0448d51009611b4216824f008201e2030c10b00ae03e402191930d0213a415984c700160124026830305c6021449a845b00f5015e085806100ae021a030c12b001601240268229035a042c030807f1aa2) (ReplayFast.packedGroup 3 0x4001818d04aa0614004800a80030004002800d071a001a006c001071a000c0078f9d000a00948638a7b101d001e22f80ba8007001c0018055012e00040028f6511ae004a003c00100060e34002800701263dca003c00311b200fc04b4005802a000c7b5800f1f2e017c0128277000e3a5429f80050d71002e8da802480070544041800300be416c01280ad0001000e0a8800b1f2a000c02380308007000c0058f95000a1d42005c001004a17bc19c4009871a000600080831f26002c00880088017003400b83a1004e005c1d080010032002a00bc009001b000400f4009802e3f22000c01500123f247e5800d1fa2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35206 : (runProg 6 (evenMask 217) (s35206,get4 s35206 0) p35206).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4585 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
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
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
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
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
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
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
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
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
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
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 36] [15] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6163 := (m.poolC false [6, 58] [63] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h4 h9 h21 h34 h50 h51 h57 h67 h74 h85 h99 h118 h121
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u2 := (R u34 (R u4 (R u1 Z39 1) 4) 34)
  have u68 := (R u4 Z141 4)
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u98 := (R u34 Z1712 34)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s35206 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3577,(R Z7697 u99 99),(R u1 Z13 1)⟩,⟨(R u96 Z1235 96),Z4935,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2007,Z5560,Z2007,Z2007⟩,⟨(R u118 Z2771 118),Z6925,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨(R u4 Z365 4),Z3773,(R u4 Z365 4),(R u4 Z365 4)⟩,⟨Z1399,Z5107,Z1399,Z1399⟩,⟨Z2209,Z5761,Z2209,Z2209⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7098 u99 99),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z671,Z4197,Z671,Z671⟩,⟨(R u96 Z1549 96),Z5224,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2343,Z6090,Z2343,Z2343⟩,⟨Z3139,Z7349,Z3139,Z3139⟩⟩,⟨⟨(R u67 Z982 67),Z4782,(R u67 Z982 67),(R u67 Z982 67)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5357,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2482 112),(R (R (R Z6460 u21 21) u85 85) u99 99),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3352,(R Z7537 u99 99),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3637,(R Z7769 u99 99),(R u1 Z201 1)⟩,⟨(R (R Z1302 u81 81) u121 121),Z5007,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u48 Z2041 48),Z5586,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2790,Z6969,Z2790,Z2790⟩⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z3832,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1424 32),Z5139,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2248 48),Z5784,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3006,(R Z7119 u99 99),Z3006,Z3006⟩⟩,⟨⟨Z749,Z4405,Z749,Z749⟩,⟨(R u32 Z1581 32),Z5263,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2378 112),Z6160,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u118 Z3189 118),Z7410,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R Z1036 u68 68),Z4819,(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1871,Z5381,Z1871,Z1871⟩,⟨(R u113 Z2557 113),(R (R Z6486 u21 21) u85 85),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3428,(R (R Z7577 u21 21) u85 85),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z287,Z3677,Z7800,Z287⟩,⟨(R u74 Z1339 74),Z5053,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2083,Z5680,Z2083,Z2083⟩,⟨Z2822,(R Z7002 u99 99),Z2822,Z2822⟩⟩,⟨⟨Z548,Z3867,Z548,Z548⟩,⟨Z1463,Z5166,Z1463,Z1463⟩,⟨(R u112 Z2286 112),Z5831,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3047 u121 121),Z7151,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4661,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1632 32),Z5287,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2410 48),Z6318,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3253,(R Z7435 u99 99),Z3253,Z3253⟩⟩,⟨⟨(R Z1142 u85 85),Z4867,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1905,Z5408,Z1905,Z1905⟩,⟨Z2659,(R Z6588 u99 99),Z2659,Z2659⟩,⟨Z3465,(R (R Z7639 u21 21) u85 85),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z320,Z3719,Z320,Z320⟩,⟨Z1374,Z5070,Z1374,Z1374⟩,⟨(R Z2159 u10 10),Z5707,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z2866 u54 54),Z7068,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z628,Z3884,Z628,Z628⟩,⟨(R Z1514 u85 85),Z5189,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2326,Z5871,Z2326,Z2326⟩,⟨Z3101,(R Z7311 u99 99),Z3101,Z3101⟩⟩,⟨⟨Z927,Z4754,Z927,Z927⟩,⟨(R u96 Z1653 96),Z5306,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2461 48),(R (R Z6404 u21 21) u85 85),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3319,(R (R Z7489 u21 21) u85 85),Z3319,Z3319⟩⟩,⟨⟨(R Z1196 u85 85),Z4907,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u118 Z1960 118),Z5524,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z2680,Z6668,Z2680,Z2680⟩,⟨Z3531,(R (R Z7666 u21 21) u85 85),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z3595,Z7705,(R u67 (R u65 Z128 65) 67)⟩,⟨(R u96 Z1242 96),Z4948,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2019,Z5565,Z2019,Z2019⟩,⟨(R u118 Z2777 118),Z6933,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨Z383,Z3797,Z383,Z383⟩,⟨Z1404,Z5113,Z1404,Z1404⟩,⟨Z2225,Z5766,Z2225,Z2225⟩,⟨Z2986,Z7103,Z2986,Z2986⟩⟩,⟨⟨(R Z697 u10 10),Z4229,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1559 96),Z5233,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2350 48),(R (R Z6121 u21 21) u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3152 u121 121),(R Z7367 u99 99),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨(R u4 Z992 4),Z4791,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨(R u34 Z1820 34),Z5362,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u112 Z2487 112),(R (R Z6464 u21 21) u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3375,Z7546,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z247,Z3644,(R Z7780 u99 99),Z247⟩,⟨Z1307,Z5017,Z1307,Z1307⟩,⟨(R u48 Z2048 48),Z5624,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2797,(R (R Z6974 u21 21) u85 85),Z2797,Z2797⟩⟩,⟨⟨Z518,Z3849,Z518,Z518⟩,⟨(R u32 Z1431 32),Z5146,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2255 48),Z5788,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3023 u51 51) u57 57),Z7126,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z764,Z4481,Z764,Z764⟩,⟨(R u96 Z1601 96),Z5267,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2388 112),(R (R Z6245 u21 21) u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3211,Z7419,Z3211,Z3211⟩⟩,⟨⟨(R Z1040 u68 68),Z4842,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨Z1879,Z5393,Z1879,Z1879⟩,⟨(R u113 Z2612 113),(R (R Z6492 u21 21) u85 85),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3437,(R Z7601 u99 99),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3697,Z7813,(R (R Z294 u66 66) u69 69)⟩,⟨(R u74 Z1343 74),Z5058,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5686,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2830,Z7010,Z2830,Z2830⟩⟩,⟨⟨(R u67 Z558 67),Z3872,(R u67 Z558 67),(R u67 Z558 67)⟩,⟨Z1478,Z5172,Z1478,Z1478⟩,⟨Z2303,Z5839,Z2303,Z2303⟩,⟨Z3052,Z7156,Z3052,Z3052⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4721,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1639 32),Z5291,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2430 112),Z6352,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3262,(R Z7455 u99 99),Z3262,Z3262⟩⟩,⟨⟨Z1165,Z4876,Z1165,Z1165⟩,⟨(R (R Z1922 u69 69) u97 97),Z5416,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2664,(R Z6598 u99 99),Z2664,Z2664⟩,⟨Z3493,(R (R (R Z7652 u21 21) u85 85) u99 99),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z326 u3 3),Z3756,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1378,Z5077,Z1378,Z1378⟩,⟨(R u74 Z2178 74),Z5715,(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z2873,Z7076,Z2873,Z2873⟩⟩,⟨⟨Z638,Z3981,Z638,Z638⟩,⟨(R u32 Z1521 32),Z5196,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2331,Z5930,Z2331,Z2331⟩,⟨Z3107,(R (R Z7320 u21 21) u85 85),Z3107,Z3107⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z4762,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u96 Z1657 96),Z5312,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2469 48),Z6426,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3323,(R (R Z7504 u21 21) u85 85),Z3323,Z3323⟩⟩,⟨⟨(R u32 Z1203 32),Z4915,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1977,Z5530,Z1977,Z1977⟩,⟨(R u49 Z2698 49),Z6704,(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3553,(R (R Z7671 u21 21) u85 85),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z160 4),Z3616,Z7714,(R u4 Z160 4)⟩,⟨Z1254,Z4971,Z1254,Z1254⟩,⟨Z2027,Z5571,Z2027,Z2027⟩,⟨(R u118 Z2781 118),(R (R Z6947 u21 21) u85 85),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R Z404 u68 68),Z3823,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨Z1409,Z5128,Z1409,Z1409⟩,⟨(R Z2236 u99 99),Z5771,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z2992,(R (R (R Z7109 u21 21) u85 85) u99 99),Z2992,Z2992⟩⟩,⟨⟨Z721,Z4257,Z721,Z721⟩,⟨(R u32 Z1573 32),Z5250,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2360 48),Z6126,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3157 u121 121),Z7381,(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R u4 Z999 4),Z4796,(R u4 Z999 4),(R u4 Z999 4)⟩,⟨(R u34 (R u4 Z1833 4) 34),Z5370,(R u34 (R u4 Z1833 4) 34),(R u34 (R u4 Z1833 4) 34)⟩,⟨(R u113 Z2507 113),(R (R Z6468 u21 21) u85 85),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3385,(R (R Z7567 u21 21) u85 85),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z257,Z3651,(R Z7785 u99 99),Z257⟩,⟨Z1325,Z5030,Z1325,Z1325⟩,⟨(R u112 Z2064 112),Z5662,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2807,(R (R Z6979 u21 21) u85 85),Z2807,Z2807⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3856,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1445 96),Z5151,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2269 112),Z5813,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3032,(R Z7141 u99 99),Z3032,Z3032⟩⟩,⟨⟨Z772,Z4557,Z772,Z772⟩,⟨(R u96 Z1605 96),Z5272,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2402 48),(R Z6258 u99 99),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3234,(R (R (R Z7425 u21 21) u85 85) u99 99),Z3234,Z3234⟩⟩,⟨⟨(R Z1121 u54 54),Z4854,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1886,Z5397,Z1886,Z1886⟩,⟨Z2628,Z6526,Z2628,Z2628⟩,⟨Z3451,Z7606,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3704,Z7842,(R Z299 u66 66)⟩,⟨(R u74 Z1350 74),Z5062,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R (R Z2130 u97 97) u121 121),Z5692,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z2835,Z7019,Z2835,Z2835⟩⟩,⟨⟨(R Z588 u10 10),Z3876,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1498,Z5179,Z1498,Z1498⟩,⟨Z2312,Z5852,Z2312,Z2312⟩,⟨Z3075,Z7167,Z3075,Z3075⟩⟩,⟨⟨Z883,Z4737,Z883,Z883⟩,⟨(R u96 Z1645 96),Z5296,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2434 112),(R (R Z6356 u21 21) u85 85),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7460 u99 99),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z1172 u21 21),Z4885,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u34 Z1929 34),Z5459,(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨Z2672,Z6616,Z2672,Z2672⟩,⟨Z3500,(R (R (R Z7657 u21 21) u85 85) u99 99),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u67 Z343 67),Z3761,(R u67 Z343 67),(R u67 Z343 67)⟩,⟨Z1385,Z5082,Z1385,Z1385⟩,⟨Z2191,Z5727,Z2191,Z2191⟩,⟨Z2891,(R (R Z7083 u21 21) u85 85),Z2891,Z2891⟩⟩,⟨⟨Z648,Z4009,Z648,Z648⟩,⟨(R u32 Z1531 32),Z5201,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2335,Z6049,Z2335,Z2335⟩,⟨Z3115,(R (R Z7335 u21 21) u85 85),Z3115,Z3115⟩⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z4768,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),Z5334,(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,⟨(R u112 Z2474 112),Z6444,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3327,(R (R Z7509 u21 21) u85 85),Z3327,Z3327⟩⟩,⟨⟨(R u32 Z1212 32),Z4923,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1990,Z5543,Z1990,Z1990⟩,⟨(R u113 Z2718 113),Z6888,(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3560,(R (R Z7676 u21 21) u85 85),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z164 u2 2) u3 3) 4),Z3620,Z7722,(R u4 (R (R Z164 u2 2) u3 3) 4)⟩,⟨(R (R Z1279 u9 9) u57 57),Z4992,(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R u48 Z2032 48),Z5576,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u118 Z2785 118),Z6963,(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨(R u74 Z501 74),Z3828,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1414 32),Z5134,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2241 u99 99),Z5776,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R Z2996 u121 121),(R (R Z7114 u21 21) u85 85),(R Z2996 u121 121),(R Z2996 u121 121)⟩⟩,⟨⟨Z737,Z4373,Z737,Z737⟩,⟨(R u32 Z1577 32),Z5257,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2364 48),Z6138,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R Z3180 u54 54),(R Z7402 u99 99),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z1019,Z4807,Z1019,Z1019⟩,⟨(R (R (R Z1867 u68 68) u98 98) u99 99),Z5377,(R (R (R Z1867 u68 68) u98 98) u99 99),(R (R (R Z1867 u68 68) u98 98) u99 99)⟩,⟨(R u113 Z2550 113),(R (R Z6480 u21 21) u85 85),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3397,(R (R Z7572 u21 21) u85 85),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z267,Z3668,(R Z7795 u99 99),Z267⟩,⟨(R Z1333 u10 10),Z5036,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2071 112),Z5669,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2818,Z6984,Z2818,Z2818⟩⟩,⟨⟨(R u67 Z543 67),Z3861,(R u67 Z543 67),(R u67 Z543 67)⟩,⟨(R u96 Z1452 96),Z5156,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2279 112),Z5824,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3042,Z7146,Z3042,Z3042⟩⟩,⟨⟨Z777,Z4633,Z777,Z777⟩,⟨(R u32 Z1627 32),Z5276,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2406 48),Z6286,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3249,(R (R Z7430 u21 21) u85 85),Z3249,Z3249⟩⟩,⟨⟨Z1138,Z4863,Z1138,Z1138⟩,⟨(R Z1894 u33 33),Z5404,(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨Z2648,(R Z6574 u99 99),Z2648,Z2648⟩,⟨Z3456,(R (R (R Z7634 u21 21) u85 85) u99 99),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z309,Z3710,Z309,Z309⟩,⟨Z1360,Z5066,Z1360,Z1360⟩,⟨(R (R (R Z2135 u73 73) u97 97) u121 121),Z5702,(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R (R Z2135 u73 73) u97 97) u121 121)⟩,⟨Z2839,(R (R Z7056 u21 21) u85 85),Z2839,Z2839⟩⟩,⟨⟨Z618,Z3880,Z618,Z618⟩,⟨Z1505,Z5184,Z1505,Z1505⟩,⟨Z2316,Z5862,Z2316,Z2316⟩,⟨Z3081,(R (R Z7295 u21 21) u85 85),Z3081,Z3081⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z4745,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u96 Z1649 96),Z5302,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2456 48),Z6392,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7484,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1192,Z4899,Z1192,Z1192⟩,⟨(R u118 Z1953 118),Z5488,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2676,Z6648,Z2676,Z2676⟩,⟨Z3506,(R (R Z7661 u21 21) u85 85),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),Z3765,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1390,Z5091,Z1390,Z1390⟩,⟨Z2202,Z5745,Z2202,Z2202⟩,⟨Z2962,Z7089,Z2962,Z2962⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4037,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1535 32),Z5205,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2339,(R Z6066 u99 99),Z2339,Z2339⟩,⟨(R Z3128 u57 57),(R (R Z7340 u21 21) u85 85),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨(R u67 Z970 67),Z4775,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨Z1770,Z5338,Z1770,Z1770⟩,⟨(R u112 Z2478 112),(R (R Z6452 u21 21) u85 85),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3335,Z7515,Z3335,Z3335⟩⟩,⟨⟨(R u32 Z1219 32),Z4930,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1997,Z5549,Z1997,Z1997⟩,⟨(R u118 Z2764 118),Z6919,(R u118 Z2764 118),(R u118 Z2764 118)⟩,⟨Z3566,(R (R Z7684 u21 21) u85 85),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3579,(R Z7699 u99 99),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨(R u96 Z1236 96),Z4936,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2013,Z5562,Z2013,Z2013⟩,⟨(R u118 Z2774 118),Z6926,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R u4 Z372 4),Z3774,(R u4 Z372 4),(R u4 Z372 4)⟩,⟨Z1400,Z5108,Z1400,Z1400⟩,⟨Z2214,Z5762,Z2214,Z2214⟩,⟨(R (R Z2971 u50 50) u57 57),Z7099,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z680,Z4205,Z680,Z680⟩,⟨(R u96 Z1556 96),Z5225,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2344,Z6092,Z2344,Z2344⟩,⟨Z3141,(R Z7363 u99 99),Z3141,Z3141⟩⟩,⟨⟨(R Z984 u81 81),Z4784,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5359,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2483 112),(R (R Z6461 u21 21) u85 85),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3357,Z7539,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3639,(R Z7770 u99 99),(R u1 Z205 1)⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z5013,(R (R (R Z1304 u73 73) u81 81) u121 121),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩,⟨(R u48 Z2044 48),Z5597,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2791,Z6970,Z2791,Z2791⟩⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z3842,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1425 32),Z5143,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2249 48),Z5785,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3009,Z7120,Z3009,Z3009⟩⟩,⟨⟨Z761,Z4417,Z761,Z761⟩,⟨(R u32 Z1582 32),Z5264,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2385 112),Z6163,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u118 Z3201 118),(R (R Z7411 u21 21) u85 85),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z1037,Z4820,Z1037,Z1037⟩,⟨Z1873,Z5389,Z1873,Z1873⟩,⟨(R u113 Z2602 113),(R (R Z6488 u21 21) u85 85),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3430,(R Z7597 u99 99),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z288,Z3679,Z7801,Z288⟩,⟨Z1340,Z5055,Z1340,Z1340⟩,⟨Z2084,Z5681,Z2084,Z2084⟩,⟨Z2823,(R Z7003 u99 99),Z2823,Z2823⟩⟩,⟨⟨(R u67 Z555 67),Z3868,(R u67 Z555 67),(R u67 Z555 67)⟩,⟨Z1466,Z5167,Z1466,Z1466⟩,⟨(R u112 Z2287 112),Z5832,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R Z3048 u121 121),Z7152,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4681,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1635 32),Z5288,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u48 Z2411 48),Z6328,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3254,Z7438,Z3254,Z3254⟩⟩,⟨⟨Z1148,Z4868,Z1148,Z1148⟩,⟨Z1911,Z5412,Z1911,Z1911⟩,⟨Z2661,(R Z6592 u99 99),Z2661,Z2661⟩,⟨Z3467,(R (R Z7640 u21 21) u85 85),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R Z321 u3 3),Z3733,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1375,Z5071,Z1375,Z1375⟩,⟨(R u74 Z2166 74),Z5712,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u118 Z2867 118),(R (R Z7070 u21 21) u85 85),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z632,Z3885,Z632,Z632⟩,⟨Z1515,Z5191,Z1515,Z1515⟩,⟨Z2327,Z5872,Z2327,Z2327⟩,⟨Z3103,Z7312,Z3103,Z3103⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z4757,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u96 Z1654 96),Z5308,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2462 48),Z6408,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3320,Z7494,Z3320,Z3320⟩⟩,⟨⟨(R Z1198 u85 85),Z4909,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u118 Z1966 118),Z5525,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2681,Z6672,Z2681,Z2681⟩,⟨Z3534,(R (R Z7667 u21 21) u85 85),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u67 Z139 67) u68 68) u99 99),Z3613,Z7708,(R (R (R u67 Z139 67) u68 68) u99 99)⟩,⟨(R u96 Z1244 96),Z4950,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2024 u99 99),Z5566,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u118 Z2778 118),(R (R Z6934 u21 21) u85 85),(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨(R Z400 u68 68),Z3799,(R Z400 u68 68),(R Z400 u68 68)⟩,⟨Z1405,Z5116,Z1405,Z1405⟩,⟨Z2227,Z5767,Z2227,Z2227⟩,⟨Z2987,Z7104,Z2987,Z2987⟩⟩,⟨⟨(R u74 Z702 74),Z4237,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u96 Z1560 96),Z5242,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2351 48),(R (R Z6122 u21 21) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R Z3153 u121 121),Z7373,(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z993,Z4793,Z993,Z993⟩,⟨(R u34 Z1821 34),Z5363,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u49 Z2501 49),(R (R Z6465 u21 21) u85 85),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3378,Z7550,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z249,Z3645,(R Z7781 u99 99),Z249⟩,⟨Z1312,Z5019,Z1312,Z1312⟩,⟨(R u48 Z2050 48),Z5642,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2801,(R (R Z6975 u21 21) u85 85),Z2801,Z2801⟩⟩,⟨⟨Z519,Z3852,Z519,Z519⟩,⟨(R u32 Z1432 32),Z5147,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2259 48),Z5795,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7137 u99 99),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z765,Z4501,Z765,Z765⟩,⟨(R u96 Z1602 96),Z5269,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2389 112),(R (R Z6246 u21 21) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3222,Z7421,Z3222,Z3222⟩⟩,⟨⟨(R Z1041 u68 68),Z4843,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨Z1880,Z5394,Z1880,Z1880⟩,⟨(R u113 Z2614 113),Z6502,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3443,(R Z7602 u99 99),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3699,Z7829,(R (R Z295 u66 66) u69 69)⟩,⟨(R u74 Z1347 74),Z5059,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5687,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2831,Z7013,Z2831,Z2831⟩⟩,⟨⟨(R Z561 u73 73),Z3873,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1482,Z5173,Z1482,Z1482⟩,⟨Z2306,Z5841,Z2306,Z2306⟩,⟨Z3054,Z7159,Z3054,Z3054⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4725,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u32 Z1642 32),Z5292,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2431 112),(R (R Z6353 u21 21) u85 85),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3264,(R Z7457 u99 99),Z3264,Z3264⟩⟩,⟨⟨Z1167,Z4877,Z1167,Z1167⟩,⟨(R (R Z1923 u69 69) u97 97),Z5417,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2669,(R Z6600 u99 99),Z2669,Z2669⟩,⟨Z3495,(R (R (R Z7653 u21 21) u85 85) u99 99),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u67 Z331 67),Z3758,(R u67 Z331 67),(R u67 Z331 67)⟩,⟨Z1380,Z5078,Z1380,Z1380⟩,⟨(R u74 Z2181 74),Z5716,(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R u118 Z2878 118),Z7078,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R Z640 u9 9),Z3985,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1522 32),Z5197,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2332,Z5942,Z2332,Z2332⟩,⟨Z3108,Z7325,Z3108,Z3108⟩⟩,⟨⟨Z936,Z4763,Z936,Z936⟩,⟨(R u96 Z1658 96),Z5328,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2471 48),Z6428,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3324,(R (R Z7505 u21 21) u85 85),Z3324,Z3324⟩⟩,⟨⟨(R u32 Z1206 32),Z4916,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1981,Z5531,Z1981,Z1981⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6708,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,⟨Z3555,(R (R Z7672 u21 21) u85 85),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z161 4),Z3617,Z7717,(R u4 Z161 4)⟩,⟨Z1255,Z4972,Z1255,Z1255⟩,⟨(R Z2028 u99 99),Z5573,(R Z2028 u99 99),(R Z2028 u99 99)⟩,⟨(R u118 Z2782 118),(R (R Z6959 u21 21) u85 85),(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R Z405 u68 68),Z3825,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨Z1410,Z5131,Z1410,Z1410⟩,⟨(R Z2237 u99 99),Z5772,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R Z2993 u121 121),(R (R Z7110 u21 21) u85 85),(R Z2993 u121 121),(R Z2993 u121 121)⟩⟩,⟨⟨Z724,Z4289,Z724,Z724⟩,⟨(R u32 Z1574 32),Z5251,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2361 48),(R Z6134 u99 99),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3158,Z7386,Z3158,Z3158⟩⟩,⟨⟨(R u4 Z1005 4),Z4797,(R u4 Z1005 4),(R u4 Z1005 4)⟩,⟨(R u34 (R u4 Z1834 4) 34),Z5374,(R u34 (R u4 Z1834 4) 34),(R u34 (R u4 Z1834 4) 34)⟩,⟨(R u113 Z2511 113),(R (R Z6470 u21 21) u85 85),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3393,(R (R (R Z7569 u21 21) u85 85) u99 99),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z261,Z3661,(R Z7791 u99 99),Z261⟩,⟨(R Z1328 u10 10),Z5032,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u112 Z2065 112),Z5665,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2808 u51 51),(R (R Z6980 u21 21) u85 85),(R Z2808 u51 51),(R Z2808 u51 51)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3857,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1446 96),Z5152,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2273 112),Z5815,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3033,(R Z7142 u99 99),Z3033,Z3033⟩⟩,⟨⟨Z773,Z4565,Z773,Z773⟩,⟨(R u96 Z1606 96),Z5273,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2403 48),(R Z6260 u99 99),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3235,(R (R Z7426 u21 21) u85 85),Z3235,Z3235⟩⟩,⟨⟨Z1133,Z4860,Z1133,Z1133⟩,⟨Z1887,Z5399,Z1887,Z1887⟩,⟨Z2645,Z6528,Z2645,Z2645⟩,⟨Z3452,Z7608,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z300,Z3706,Z7852,Z300⟩,⟨(R u74 Z1352 74),Z5063,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R (R Z2131 u73 73) u97 97),Z5694,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2836,Z7020,Z2836,Z2836⟩⟩,⟨⟨(R u74 Z594 74),Z3877,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨Z1499,Z5181,Z1499,Z1499⟩,⟨Z2313,Z5857,Z2313,Z2313⟩,⟨Z3077,Z7168,Z3077,Z3077⟩⟩,⟨⟨Z894,Z4741,Z894,Z894⟩,⟨(R u96 Z1646 96),Z5298,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2435 112),(R Z6366 u99 99),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7467,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1180,Z4887,Z1180,Z1180⟩,⟨(R u34 Z1931 34),Z5467,(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨Z2673,Z6620,Z2673,Z2673⟩,⟨Z3501,(R (R (R Z7658 u21 21) u85 85) u99 99),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u67 Z344 67),Z3762,(R u67 Z344 67),(R u67 Z344 67)⟩,⟨Z1386,Z5083,Z1386,Z1386⟩,⟨Z2193,Z5733,Z2193,Z2193⟩,⟨Z2946,(R Z7086 u99 99),Z2946,Z2946⟩⟩,⟨⟨Z654,Z4017,Z654,Z654⟩,⟨(R u32 Z1532 32),Z5202,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2336,Z6050,Z2336,Z2336⟩,⟨Z3120,(R (R Z7336 u21 21) u85 85),Z3120,Z3120⟩⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z4769,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),Z5335,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨(R u112 Z2475 112),Z6448,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3328,(R (R Z7510 u21 21) u85 85),Z3328,Z3328⟩⟩,⟨⟨(R u32 Z1215 32),Z4926,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z1992,Z5544,Z1992,Z1992⟩,⟨(R u113 Z2719 113),(R (R Z6889 u21 21) u85 85),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3561,(R (R Z7677 u21 21) u85 85),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z165 u2 2) u3 3) 4),Z3632,Z7727,(R u4 (R (R Z165 u2 2) u3 3) 4)⟩,⟨(R (R Z1280 u9 9) u57 57),Z4994,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u48 Z2035 48),Z5581,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u118 Z2786 118),Z6964,(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨(R u74 Z504 74),Z3829,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1418 32),Z5136,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2242,Z5777,Z2242,Z2242⟩,⟨(R Z2997 u121 121),(R (R Z7115 u21 21) u85 85),(R Z2997 u121 121),(R Z2997 u121 121)⟩⟩,⟨⟨Z740,Z4381,Z740,Z740⟩,⟨(R u32 Z1578 32),Z5258,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2375 112),Z6139,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3181,Z7403,Z3181,Z3181⟩⟩,⟨⟨Z1022,Z4816,Z1022,Z1022⟩,⟨(R (R (R Z1868 u68 68) u98 98) u99 99),Z5378,(R (R (R Z1868 u68 68) u98 98) u99 99),(R (R (R Z1868 u68 68) u98 98) u99 99)⟩,⟨(R u113 Z2552 113),(R (R Z6481 u21 21) u85 85),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3422,(R (R Z7574 u21 21) u85 85),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3670,(R Z7796 u99 99),(R Z269 u2 2)⟩,⟨Z1335,Z5041,Z1335,Z1335⟩,⟨(R u112 Z2073 112),Z5670,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2819,Z6985,Z2819,Z2819⟩⟩,⟨⟨Z545,Z3863,Z545,Z545⟩,⟨(R u96 Z1456 96),Z5160,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2280 112),Z5825,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3043,Z7148,Z3043,Z3043⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4637,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1628 32),Z5277,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2407 48),Z6288,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3250,(R (R Z7431 u21 21) u85 85),Z3250,Z3250⟩⟩,⟨⟨(R u118 Z1139 118),Z4864,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R Z1896 u33 33),Z5405,(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6576 u99 99),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3458,(R (R Z7635 u21 21) u85 85),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z310,Z3712,Z310,Z310⟩,⟨Z1362,Z5067,Z1362,Z1362⟩,⟨Z2136,Z5703,Z2136,Z2136⟩,⟨Z2840,Z7062,Z2840,Z2840⟩⟩,⟨⟨Z621,Z3881,Z621,Z621⟩,⟨Z1508,Z5185,Z1508,Z1508⟩,⟨Z2317,Z5867,Z2317,Z2317⟩,⟨Z3092,Z7306,Z3092,Z3092⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4749,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u96 Z1650 96),Z5303,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2457 48),Z6400,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7485,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1193,Z4900,Z1193,Z1193⟩,⟨Z1954,Z5507,Z1954,Z1954⟩,⟨Z2677,Z6660,Z2677,Z2677⟩,⟨Z3527,(R (R Z7663 u21 21) u85 85),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z353,Z3767,Z353,Z353⟩,⟨Z1395,Z5097,Z1395,Z1395⟩,⟨Z2203,Z5746,Z2203,Z2203⟩,⟨Z2965,Z7091,Z2965,Z2965⟩⟩,⟨⟨(R Z668 u69 69),Z4053,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1546 96),Z5206,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2340,Z6073,Z2340,Z2340⟩,⟨(R Z3130 u57 57),(R (R Z7341 u21 21) u85 85),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z971,Z4777,Z971,Z971⟩,⟨(R (R Z1786 u33 33) u51 51),Z5339,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2479 112),(R (R (R Z6457 u21 21) u85 85) u99 99),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3337,(R Z7531 u99 99),Z3337,Z3337⟩⟩,⟨⟨(R u32 Z1221 32),Z4931,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2001,Z5550,Z2001,Z2001⟩,⟨(R u118 Z2768 118),(R (R Z6920 u21 21) u85 85),(R u118 Z2768 118),(R u118 Z2768 118)⟩,⟨Z3569,(R (R Z7685 u21 21) u85 85),Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),Z3591,(R Z7701 u99 99),(R u67 (R u65 Z125 65) 67)⟩,⟨(R u96 Z1238 96),Z4940,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2017,Z5563,Z2017,Z2017⟩,⟨(R u118 Z2775 118),Z6929,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z377,Z3793,Z377,Z377⟩,⟨Z1401,Z5109,Z1401,Z1401⟩,⟨Z2218,Z5764,Z2218,Z2218⟩,⟨Z2984,Z7100,Z2984,Z2984⟩⟩,⟨⟨(R Z694 u10 10),Z4213,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1557 96),Z5227,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2345,Z6110,Z2345,Z2345⟩,⟨Z3147,(R Z7364 u99 99),Z3147,Z3147⟩⟩,⟨⟨Z989,Z4785,Z989,Z989⟩,⟨Z1818,Z5360,Z1818,Z1818⟩,⟨(R u112 Z2484 112),(R (R Z6462 u21 21) u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3359,Z7540,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3641,(R Z7773 u99 99),(R u1 Z207 1)⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z5014,(R (R (R Z1305 u73 73) u81 81) u121 121),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩,⟨(R u48 Z2045 48),Z5603,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2795,(R (R Z6971 u21 21) u85 85),Z2795,Z2795⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3847,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1426 32),Z5144,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2253 48),Z5786,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3018,Z7124,Z3018,Z3018⟩⟩,⟨⟨Z762,Z4445,Z762,Z762⟩,⟨(R u96 Z1599 96),Z5265,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2386 112),Z6242,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u118 Z3202 118),(R Z7414 u99 99),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R Z1038 u68 68),Z4824,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨Z1874,Z5390,Z1874,Z1874⟩,⟨(R u113 Z2603 113),(R (R Z6490 u21 21) u85 85),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3433,(R Z7598 u99 99),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z289,Z3680,Z7802,Z289⟩,⟨(R u74 Z1341 74),Z5056,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R (R Z2104 u33 33) u57 57),Z5683,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z2827,(R Z7006 u99 99),Z2827,Z2827⟩⟩,⟨⟨(R u67 Z556 67),Z3869,(R u67 Z556 67),(R u67 Z556 67)⟩,⟨Z1472,Z5168,Z1472,Z1472⟩,⟨Z2292,Z5836,Z2292,Z2292⟩,⟨(R Z3049 u121 121),Z7154,(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4713,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1636 32),Z5289,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2428 112),Z6348,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3260,Z7442,Z3260,Z3260⟩⟩,⟨⟨Z1154,Z4870,Z1154,Z1154⟩,⟨(R (R Z1919 u69 69) u97 97),Z5413,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2662,(R Z6594 u99 99),Z2662,Z2662⟩,⟨Z3488,(R (R Z7641 u21 21) u85 85),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z322 u3 3),Z3735,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1376,Z5072,Z1376,Z1376⟩,⟨(R u74 Z2169 74),Z5713,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u118 Z2869 118),(R Z7073 u99 99),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z633,Z3886,Z633,Z633⟩,⟨(R Z1516 u85 85),Z5192,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2329,Z5879,Z2329,Z2329⟩,⟨Z3104,Z7313,Z3104,Z3104⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4758,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u96 Z1655 96),Z5309,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2465 48),(R Z6414 u99 99),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3321,(R (R Z7501 u21 21) u85 85),Z3321,Z3321⟩⟩,⟨⟨Z1199,Z4910,Z1199,Z1199⟩,⟨(R u118 Z1970 118),Z5526,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u49 Z2692 49),Z6692,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3536,(R (R Z7669 u21 21) u85 85),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z158 4),Z3614,Z7709,(R u4 Z158 4)⟩,⟨(R u96 Z1245 96),Z4951,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2025 u99 99),Z5568,(R Z2025 u99 99),(R Z2025 u99 99)⟩,⟨(R u118 Z2779 118),Z6935,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R Z401 u68 68),Z3800,(R Z401 u68 68),(R Z401 u68 68)⟩,⟨Z1407,Z5122,Z1407,Z1407⟩,⟨Z2228,Z5768,Z2228,Z2228⟩,⟨Z2988,Z7105,Z2988,Z2988⟩⟩,⟨⟨(R u74 Z714 74),Z4241,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1561 96),Z5247,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2352 48),(R (R Z6123 u21 21) u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R Z3154 u121 121),Z7376,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z996,Z4794,Z996,Z996⟩,⟨(R u34 (R u4 Z1822 4) 34),Z5368,(R u34 (R u4 Z1822 4) 34),(R u34 (R u4 Z1822 4) 34)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R Z6466 u21 21) u85 85),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,⟨Z3380,Z7551,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z250,Z3647,(R Z7783 u99 99),Z250⟩,⟨Z1316,Z5020,Z1316,Z1316⟩,⟨(R u112 Z2058 112),Z5651,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2802,(R (R Z6976 u21 21) u85 85),Z2802,Z2802⟩⟩,⟨⟨Z522,Z3854,Z522,Z522⟩,⟨(R u96 Z1440 96),Z5149,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2260 48),Z5801,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3030,(R Z7138 u99 99),Z3030,Z3030⟩⟩,⟨⟨Z766,Z4509,Z766,Z766⟩,⟨(R u96 Z1603 96),Z5270,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2390 112),(R (R Z6248 u21 21) u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3228,Z7422,Z3228,Z3228⟩⟩,⟨⟨Z1095,Z4847,Z1095,Z1095⟩,⟨Z1881,Z5395,Z1881,Z1881⟩,⟨(R u113 Z2616 113),Z6508,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3445,(R Z7604 u99 99),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3701,Z7832,(R (R Z296 u66 66) u69 69)⟩,⟨Z1348,Z5060,Z1348,Z1348⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5689,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2833,Z7015,Z2833,Z2833⟩⟩,⟨⟨Z565,Z3874,Z565,Z565⟩,⟨Z1485,Z5174,Z1485,Z1485⟩,⟨Z2309,Z5842,Z2309,Z2309⟩,⟨Z3061,Z7160,Z3061,Z3061⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4733,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1643 96),Z5293,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2432 112),(R (R Z6354 u21 21) u85 85),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7458 u99 99),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z1169 u21 21),Z4880,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1924,Z5425,Z1924,Z1924⟩,⟨Z2670,Z6606,Z2670,Z2670⟩,⟨Z3496,(R (R (R Z7654 u21 21) u85 85) u99 99),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u67 Z332 67),Z3759,(R u67 Z332 67),(R u67 Z332 67)⟩,⟨Z1381,Z5080,Z1381,Z1381⟩,⟨(R Z2183 u98 98),Z5720,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R u118 Z2879 118),Z7079,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R Z644 u9 9),Z3993,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1523 32),Z5198,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2333,Z5943,Z2333,Z2333⟩,⟨Z3109,(R (R Z7332 u21 21) u85 85),Z3109,Z3109⟩⟩,⟨⟨Z941,Z4764,Z941,Z941⟩,⟨(R u34 Z1723 34),Z5330,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R u112 Z2472 112),Z6436,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3325,(R (R Z7506 u21 21) u85 85),Z3325,Z3325⟩⟩,⟨⟨(R u32 Z1209 32),Z4920,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1984,Z5534,Z1984,Z1984⟩,⟨(R u118 (R u113 Z2712 113) 118),Z6710,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,⟨Z3557,(R (R Z7674 u21 21) u85 85),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z162 u2 2) u3 3) 4),Z3618,Z7719,(R u4 (R (R Z162 u2 2) u3 3) 4)⟩,⟨(R Z1275 u9 9),Z4973,(R Z1275 u9 9),(R Z1275 u9 9)⟩,⟨(R Z2029 u99 99),Z5574,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u118 Z2783 118),Z6960,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R u74 Z497 74),Z3826,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1411,Z5132,Z1411,Z1411⟩,⟨(R Z2239 u99 99),Z5773,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨(R Z2994 u121 121),(R (R Z7111 u21 21) u85 85),(R Z2994 u121 121),(R Z2994 u121 121)⟩⟩,⟨⟨Z735,Z4301,Z735,Z735⟩,⟨(R u32 Z1575 32),Z5253,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2362 48),(R Z6136 u99 99),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3168,Z7394,Z3168,Z3168⟩⟩,⟨⟨Z1016,Z4799,Z1016,Z1016⟩,⟨(R (R Z1865 u98 98) u99 99),Z5375,(R (R Z1865 u98 98) u99 99),(R (R Z1865 u98 98) u99 99)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R Z6472 u21 21) u85 85),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u121 121)⟩,⟨Z3394,(R (R Z7570 u21 21) u85 85),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z262,Z3663,(R Z7792 u99 99),Z262⟩,⟨(R Z1330 u10 10),Z5034,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 Z2067 112),Z5666,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z2810 u51 51),(R (R Z6981 u21 21) u85 85),(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3859,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1450 96),Z5153,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2274 112),Z5816,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3034,(R Z7143 u99 99),Z3034,Z3034⟩⟩,⟨⟨Z774,Z4577,Z774,Z774⟩,⟨(R u96 Z1607 96),Z5274,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2404 48),Z6268,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3236,(R (R Z7427 u21 21) u85 85),Z3236,Z3236⟩⟩,⟨⟨(R u118 Z1134 118),Z4861,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1891,Z5401,Z1891,Z1891⟩,⟨Z2646,Z6532,Z2646,Z2646⟩,⟨Z3454,Z7609,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z304,Z3707,Z304,Z304⟩,⟨(R u74 Z1353 74),Z5064,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R (R (R Z2133 u73 73) u97 97) u121 121),Z5695,(R (R (R Z2133 u73 73) u97 97) u121 121),(R (R (R Z2133 u73 73) u97 97) u121 121)⟩,⟨Z2837,Z7032,Z2837,Z2837⟩⟩,⟨⟨(R u74 Z595 74),Z3878,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨Z1502,Z5182,Z1502,Z1502⟩,⟨Z2314,Z5858,Z2314,Z2314⟩,⟨Z3078,Z7169,Z3078,Z3078⟩⟩,⟨⟨(R Z905 u50 50),Z4743,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u96 Z1647 96),Z5299,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2436 112),Z6378,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7470,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1181,Z4888,Z1181,Z1181⟩,⟨(R u34 Z1942 34),Z5470,(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨Z2674,Z6632,Z2674,Z2674⟩,⟨Z3503,(R (R (R Z7659 u21 21) u85 85) u99 99),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u67 Z345 67),Z3763,(R u67 Z345 67),(R u67 Z345 67)⟩,⟨Z1388,Z5086,Z1388,Z1388⟩,⟨Z2197,Z5743,Z2197,Z2197⟩,⟨Z2958,Z7087,Z2958,Z2958⟩⟩,⟨⟨Z660,Z4025,Z660,Z660⟩,⟨(R u32 Z1533 32),Z5203,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2337,Z6051,Z2337,Z2337⟩,⟨Z3121,(R (R Z7337 u21 21) u85 85),Z3121,Z3121⟩⟩,⟨⟨Z967,Z4773,Z967,Z967⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),Z5336,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,⟨(R u112 Z2476 112),(R (R Z6450 u21 21) u85 85),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3331,(R (R Z7511 u21 21) u85 85),Z3331,Z3331⟩⟩,⟨⟨(R u32 Z1216 32),Z4927,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1993,Z5547,Z1993,Z1993⟩,⟨(R u113 Z2724 113),Z6895,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3563,(R (R Z7682 u21 21) u85 85),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z195 1),Z3633,Z7728,(R u1 Z195 1)⟩,⟨Z1281,Z5000,Z1281,Z1281⟩,⟨(R u48 Z2038 48),Z5582,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2787,Z6967,Z2787,Z2787⟩⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z3830,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1419 32),Z5137,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2243 48),Z5778,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z2999,(R (R Z7116 u21 21) u85 85),Z2999,Z2999⟩⟩,⟨⟨Z747,Z4389,Z747,Z747⟩,⟨(R u32 Z1579 32),Z5259,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2376 112),Z6146,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R Z3182 u54 54),Z7404,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z1028,Z4817,Z1028,Z1028⟩,⟨(R (R Z1869 u68 68) u99 99),Z5379,(R (R Z1869 u68 68) u99 99),(R (R Z1869 u68 68) u99 99)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R (R Z6482 u21 21) u85 85),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3424,(R (R Z7575 u21 21) u85 85),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3672,Z7797,(R Z270 u2 2)⟩,⟨(R u74 Z1336 74),Z5046,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨(R u112 Z2074 112),Z5671,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2820,Z6986,Z2820,Z2820⟩⟩,⟨⟨(R u67 Z546 67),Z3864,(R u67 Z546 67),(R u67 Z546 67)⟩,⟨(R u96 Z1457 96),Z5164,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2281 112),Z5826,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3045,Z7149,Z3045,Z3045⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4645,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1629 32),Z5280,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2408 48),(R (R Z6302 u21 21) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3251,(R (R Z7432 u21 21) u85 85),Z3251,Z3251⟩⟩,⟨⟨(R u118 Z1140 118),Z4865,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R Z1897 u33 33),Z5406,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6578 u99 99),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3460,(R (R Z7636 u21 21) u85 85),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z315,Z3713,Z315,Z315⟩,⟨Z1368,Z5068,Z1368,Z1368⟩,⟨(R u34 Z2138 34),Z5704,(R u34 Z2138 34),(R u34 Z2138 34)⟩,⟨(R Z2864 u54 54),Z7064,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z622,Z3882,Z622,Z622⟩,⟨Z1511,Z5186,Z1511,Z1511⟩,⟨Z2318,Z5869,Z2318,Z2318⟩,⟨Z3099,(R (R Z7308 u21 21) u85 85),Z3099,Z3099⟩⟩,⟨⟨Z920,Z4751,Z920,Z920⟩,⟨(R u96 Z1651 96),Z5304,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2458 48),(R (R Z6401 u21 21) u85 85),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3317,Z7487,Z3317,Z3317⟩⟩,⟨⟨Z1194,Z4902,Z1194,Z1194⟩,⟨(R u118 Z1958 118),Z5513,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨Z2678,Z6662,Z2678,Z2678⟩,⟨Z3528,(R (R Z7664 u21 21) u85 85),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 Z354 4),Z3769,(R u4 Z354 4),(R u4 Z354 4)⟩,⟨Z1397,Z5100,Z1397,Z1397⟩,⟨Z2204,Z5747,Z2204,Z2204⟩,⟨(R (R Z2967 u50 50) u57 57),Z7092,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4089,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1547 96),Z5211,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2341,Z6075,Z2341,Z2341⟩,⟨(R Z3131 u57 57),(R (R Z7342 u21 21) u85 85),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R u67 Z972 67),Z4778,(R u67 Z972 67),(R u67 Z972 67)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5353,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2480 112),(R (R (R Z6458 u21 21) u85 85) u99 99),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3339,(R Z7532 u99 99),Z3339,Z3339⟩⟩,⟨⟨(R u96 Z1229 96),Z4932,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2002,Z5551,Z2002,Z2002⟩,⟨(R u118 Z2769 118),Z6921,(R u118 Z2769 118),(R u118 Z2769 118)⟩,⟨Z3572,(R (R Z7686 u21 21) u85 85),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z3594,(R Z7702 u99 99),(R u67 (R u65 Z126 65) 67)⟩,⟨(R u96 Z1241 96),Z4946,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2018,Z5564,Z2018,Z2018⟩,⟨(R u118 Z2776 118),Z6930,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z382,Z3794,Z382,Z382⟩,⟨Z1402,Z5110,Z1402,Z1402⟩,⟨Z2219,Z5765,Z2219,Z2219⟩,⟨Z2985,Z7101,Z2985,Z2985⟩⟩,⟨⟨Z695,Z4221,Z695,Z695⟩,⟨(R u96 Z1558 96),Z5230,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2349 48),Z6118,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3151,(R Z7366 u99 99),Z3151,Z3151⟩⟩,⟨⟨Z990,Z4789,Z990,Z990⟩,⟨(R u34 Z1819 34),Z5361,(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R u112 Z2485 112),(R (R Z6463 u21 21) u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3372,Z7545,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3642,(R Z7774 u99 99),(R u1 Z212 1)⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z5015,(R (R (R Z1306 u73 73) u81 81) u121 121),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩,⟨(R u48 Z2047 48),Z5616,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2796,(R (R (R Z6973 u21 21) u85 85) u99 99),Z2796,Z2796⟩⟩,⟨⟨Z512,Z3848,Z512,Z512⟩,⟨(R u32 Z1430 32),Z5145,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2254 48),Z5787,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R Z3020 u51 51) u57 57),Z7125,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z763,Z4457,Z763,Z763⟩,⟨(R u96 Z1600 96),Z5266,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2387 112),Z6244,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3207,Z7416,Z3207,Z3207⟩⟩,⟨⟨(R Z1039 u68 68),Z4839,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨Z1875,Z5391,Z1875,Z1875⟩,⟨(R u113 Z2605 113),(R (R Z6491 u21 21) u85 85),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3434,(R Z7599 u99 99),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z293,Z3684,Z7806,Z293⟩,⟨Z1342,Z5057,Z1342,Z1342⟩,⟨(R (R Z2105 u9 9) u33 33),Z5685,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2828,(R Z7007 u99 99),Z2828,Z2828⟩⟩,⟨⟨Z557,Z3870,Z557,Z557⟩,⟨Z1476,Z5170,Z1476,Z1476⟩,⟨Z2295,Z5837,Z2295,Z2295⟩,⟨(R Z3051 u121 121),Z7155,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4717,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1638 32),Z5290,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2429 112),Z6350,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3261,Z7443,Z3261,Z3261⟩⟩,⟨⟨Z1155,Z4875,Z1155,Z1155⟩,⟨(R (R Z1920 u69 69) u97 97),Z5414,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2663,(R Z6596 u99 99),Z2663,Z2663⟩,⟨Z3489,(R (R Z7642 u21 21) u85 85),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),Z3741,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1377,Z5076,Z1377,Z1377⟩,⟨(R u74 Z2172 74),Z5714,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R u118 Z2870 118),Z7075,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z634,Z3973,Z634,Z634⟩,⟨(R u32 Z1520 32),Z5194,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2330,(R (R Z5907 u21 21) u85 85),Z2330,Z2330⟩,⟨Z3105,Z7319,Z3105,Z3105⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z4760,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u96 Z1656 96),Z5311,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2468 48),Z6424,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3322,(R (R (R Z7503 u21 21) u85 85) u99 99),Z3322,Z3322⟩⟩,⟨⟨Z1201,Z4913,Z1201,Z1201⟩,⟨(R Z1972 u98 98),Z5529,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u49 Z2693 49),Z6696,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3540,(R (R Z7670 u21 21) u85 85),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 Z159 4),Z3615,Z7711,(R u4 Z159 4)⟩,⟨(R u96 Z1247 96),Z4960,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2026 u99 99),Z5570,(R Z2026 u99 99),(R Z2026 u99 99)⟩,⟨(R u118 Z2780 118),Z6940,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z403,Z3821,Z403,Z403⟩,⟨Z1408,Z5127,Z1408,Z1408⟩,⟨Z2231,Z5770,Z2231,Z2231⟩,⟨Z2989,(R (R Z7107 u21 21) u85 85),Z2989,Z2989⟩⟩,⟨⟨(R u74 Z715 74),Z4249,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1572,Z5248,Z1572,Z1572⟩,⟨(R u48 Z2359 48),(R (R Z6124 u21 21) u85 85),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R Z3156 u121 121),Z7377,(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z998,Z4795,Z998,Z998⟩,⟨(R u4 Z1828 4),Z5369,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u113 Z2506 113),(R (R Z6467 u21 21) u85 85),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3384,Z7554,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z251,Z3649,(R Z7784 u99 99),Z251⟩,⟨Z1322,Z5028,Z1322,Z1322⟩,⟨(R u112 Z2061 112),Z5658,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2803,(R (R Z6978 u21 21) u85 85),Z2803,Z2803⟩⟩,⟨⟨Z531,Z3855,Z531,Z531⟩,⟨(R u96 Z1444 96),Z5150,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2261 48),Z5810,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3031,(R Z7139 u99 99),Z3031,Z3031⟩⟩,⟨⟨Z771,Z4537,Z771,Z771⟩,⟨(R u96 Z1604 96),Z5271,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2401,Z6252,Z2401,Z2401⟩,⟨Z3232,(R (R Z7423 u21 21) u85 85),Z3232,Z3232⟩⟩,⟨⟨(R (R Z1119 u21 21) u54 54),Z4848,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨Z1885,Z5396,Z1885,Z1885⟩,⟨(R Z2626 u99 99),Z6512,(R Z2626 u99 99),(R Z2626 u99 99)⟩,⟨Z3446,Z7605,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3703,Z7841,(R (R Z298 u66 66) u69 69)⟩,⟨(R u74 Z1349 74),Z5061,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨Z2110,Z5691,Z2110,Z2110⟩,⟨Z2834,Z7016,Z2834,Z2834⟩⟩,⟨⟨(R u4 Z573 4),Z3875,(R u4 Z573 4),(R u4 Z573 4)⟩,⟨(R Z1490 u21 21),Z5177,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2311,Z5849,Z2311,Z2311⟩,⟨Z3067,Z7161,Z3067,Z3067⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4734,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u96 Z1644 96),Z5294,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2433 112),(R (R Z6355 u21 21) u85 85),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7459 u99 99),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z1170 u21 21),Z4881,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u34 Z1925 34),Z5453,(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨Z2671,Z6608,Z2671,Z2671⟩,⟨Z3498,(R (R (R Z7656 u21 21) u85 85) u99 99),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u67 Z333 67),Z3760,(R u67 Z333 67),(R u67 Z333 67)⟩,⟨Z1382,Z5081,Z1382,Z1382⟩,⟨Z2189,Z5724,Z2189,Z2189⟩,⟨Z2885,Z7082,Z2885,Z2885⟩⟩,⟨⟨Z647,Z4001,Z647,Z647⟩,⟨(R u32 Z1530 32),Z5200,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2334,Z6030,Z2334,Z2334⟩,⟨Z3114,(R (R (R Z7334 u21 21) u85 85) u99 99),Z3114,Z3114⟩⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z4766,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u50 50),Z5333,(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R u34 (R Z1733 u33 33) 34) u50 50)⟩,⟨(R u112 Z2473 112),Z6440,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3326,(R (R Z7508 u21 21) u85 85),Z3326,Z3326⟩⟩,⟨⟨(R u32 Z1210 32),Z4921,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1989,Z5537,Z1989,Z1989⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6712,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,⟨Z3559,(R (R Z7675 u21 21) u85 85),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z163 u2 2) u3 3) 4),Z3619,Z7720,(R u4 (R (R Z163 u2 2) u3 3) 4)⟩,⟨(R (R Z1278 u9 9) u57 57),Z4975,(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨Z2030,Z5575,Z2030,Z2030⟩,⟨(R u118 Z2784 118),(R Z6962 u99 99),(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨(R u74 Z498 74),Z3827,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1412,Z5133,Z1412,Z1412⟩,⟨(R Z2240 u99 99),Z5775,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R Z2995 u121 121),(R (R Z7112 u21 21) u85 85),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z736,Z4309,Z736,Z736⟩,⟨(R u32 Z1576 32),Z5256,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2363 48),Z6137,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R Z3179 u54 54),(R (R Z7399 u21 21) u85 85),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z1017,Z4805,Z1017,Z1017⟩,⟨(R (R (R Z1866 u68 68) u98 98) u99 99),Z5376,(R (R (R Z1866 u68 68) u98 98) u99 99),(R (R (R Z1866 u68 68) u98 98) u99 99)⟩,⟨(R u118 (R u113 Z2549 113) 118),(R (R Z6478 u21 21) u85 85),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3395,(R (R Z7571 u21 21) u85 85),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z263,Z3665,(R Z7794 u99 99),Z263⟩,⟨(R Z1331 u10 10),Z5035,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u112 Z2070 112),Z5668,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z2813 u51 51),(R Z6983 u99 99),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3860,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1451 96),Z5155,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2275 112),Z5819,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3035,Z7145,Z3035,Z3035⟩⟩,⟨⟨Z775,Z4585,Z775,Z775⟩,⟨(R u96 Z1608 96),Z5275,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2405 48),Z6272,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3248,(R (R Z7428 u21 21) u85 85),Z3248,Z3248⟩⟩,⟨⟨(R u118 Z1137 118),Z4862,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R Z1893 u33 33),Z5402,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2647,(R Z6572 u99 99),Z2647,Z2647⟩,⟨Z3455,Z7610,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z308,Z3708,Z308,Z308⟩,⟨Z1355,Z5065,Z1355,Z1355⟩,⟨(R (R (R Z2134 u73 73) u97 97) u121 121),Z5701,(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R (R Z2134 u73 73) u97 97) u121 121)⟩,⟨Z2838,Z7054,Z2838,Z2838⟩⟩,⟨⟨(R Z616 u68 68),Z3879,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨Z1504,Z5183,Z1504,Z1504⟩,⟨Z2315,Z5861,Z2315,Z2315⟩,⟨Z3080,Z7170,Z3080,Z3080⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z4744,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u96 Z1648 96),Z5301,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2437 112),Z6380,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7476,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1184,Z4892,Z1184,Z1184⟩,⟨(R Z1948 u54 54),Z5472,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨Z2675,Z6640,Z2675,Z2675⟩,⟨Z3505,(R (R Z7660 u21 21) u85 85),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z346,Z3764,Z346,Z346⟩,⟨Z1389,Z5087,Z1389,Z1389⟩,⟨Z2200,Z5744,Z2200,Z2200⟩,⟨Z2959,Z7088,Z2959,Z2959⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4033,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1534 32),Z5204,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2338,(R (R Z6054 u21 21) u85 85),Z2338,Z2338⟩,⟨Z3125,(R (R Z7339 u21 21) u85 85),Z3125,Z3125⟩⟩,⟨⟨(R u67 Z968 67),Z4774,(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),Z5337,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,⟨(R u112 Z2477 112),(R (R Z6451 u21 21) u85 85),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3333,(R Z7513 u99 99),Z3333,Z3333⟩⟩,⟨⟨(R u32 Z1218 32),Z4929,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1996,Z5548,Z1996,Z1996⟩,⟨(R u118 Z2763 118),Z6899,(R u118 Z2763 118),(R u118 Z2763 118)⟩,⟨Z3564,(R (R Z7683 u21 21) u85 85),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z199 1),Z3635,Z7731,(R u1 Z199 1)⟩,⟨(R (R Z1301 u73 73) u81 81),Z5001,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u48 Z2039 48),Z5585,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2789,Z6968,Z2789,Z2789⟩⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z3831,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1420 32),Z5138,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2247 48),Z5780,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3005,(R (R Z7117 u21 21) u85 85),Z3005,Z3005⟩⟩,⟨⟨Z748,Z4397,Z748,Z748⟩,⟨(R u32 Z1580 32),Z5260,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2377 112),Z6154,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R Z3184 u54 54),Z7408,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z1030,Z4818,Z1030,Z1030⟩,⟨(R (R Z1870 u68 68) u98 98),Z5380,(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨(R u118 (R u113 Z2555 113) 118),(R (R Z6484 u21 21) u85 85),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3427,(R (R Z7576 u21 21) u85 85),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3675,Z7799,(R Z272 u2 2)⟩,⟨Z1337,Z5052,Z1337,Z1337⟩,⟨(R u112 Z2076 112),Z5679,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2821,Z6989,Z2821,Z2821⟩⟩,⟨⟨(R u67 Z547 67),Z3866,(R u67 Z547 67),(R u67 Z547 67)⟩,⟨(R u96 Z1458 96),Z5165,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2285 112),Z5827,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3046 u121 121),Z7150,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4649,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1630 32),Z5286,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2409 48),(R (R Z6304 u21 21) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3252,(R (R Z7433 u21 21) u85 85),Z3252,Z3252⟩⟩,⟨⟨(R u118 Z1141 118),Z4866,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1899,Z5407,Z1899,Z1899⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6580 u99 99),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3463,(R (R Z7637 u21 21) u85 85),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z316,Z3716,Z316,Z316⟩,⟨Z1371,Z5069,Z1371,Z1371⟩,⟨(R u34 Z2144 34),Z5706,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨Z2865,Z7065,Z2865,Z2865⟩⟩,⟨⟨Z627,Z3883,Z627,Z627⟩,⟨(R Z1513 u85 85),Z5188,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2319,Z5870,Z2319,Z2319⟩,⟨Z3100,Z7309,Z3100,Z3100⟩⟩,⟨⟨Z922,Z4752,Z922,Z922⟩,⟨(R u96 Z1652 96),Z5305,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2460 48),(R (R Z6402 u21 21) u85 85),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3318,Z7488,Z3318,Z3318⟩⟩,⟨⟨(R Z1195 u85 85),Z4904,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1959,Z5522,Z1959,Z1959⟩,⟨Z2679,Z6664,Z2679,Z2679⟩,⟨Z3530,(R (R Z7665 u21 21) u85 85),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z359 4),Z3771,(R u4 Z359 4),(R u4 Z359 4)⟩,⟨Z1398,Z5104,Z1398,Z1398⟩,⟨Z2205,Z5751,Z2205,Z2205⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7095 u21 21) u85 85),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4109,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1548 96),Z5217,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2342,Z6089,Z2342,Z2342⟩,⟨Z3134,Z7346,Z3134,Z3134⟩⟩,⟨⟨(R u67 Z979 67),Z4779,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5356,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2481 112),(R (R (R Z6459 u21 21) u85 85) u99 99),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3351,(R Z7535 u99 99),Z3351,Z3351⟩⟩,⟨⟨(R u96 Z1232 96),Z4933,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2006,Z5558,Z2006,Z2006⟩,⟨(R u118 Z2770 118),(R Z6923 u99 99),(R u118 Z2770 118),(R u118 Z2770 118)⟩,⟨Z3575,(R (R Z7687 u21 21) u85 85),Z3575,Z3575⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35206 ok35206)
