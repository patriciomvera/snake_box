import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s17926 : Store4 := (node (node (node (node (node (node (lf 1204359) (lf 1071941383105658906) (lf 1204359) (lf 1204359)) (lf 16845856947) (lf 1621361844068098120) (lf 3178857)) (node (node (lf 1253401) (lf 137449960325142) (lf 1253401) (lf 1253401)) (lf 1468220762757857351) (lf 2007157) (lf 9150296715071022415900)) (node (node (lf 10920940896786848227366) (lf 8560181054193896308774) (lf 10920940896786848227366) (lf 10920940896786848227366)) (lf 185823237144659) (lf 1144052860663513274) (lf 8043618180232095678508)) (node (lf 1089973376620322962) (lf 14832853205) (lf 3440925) (lf 891810593559330866))) (node (node (node (lf 112160656195725) (lf 1044932979480920114) (lf 112160656195725) (lf 112160656195725)) (lf 12685058221) (lf 16980517069) (lf 3342711)) (node (node (lf 1270064576834289691) (lf 1125990077131866138) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 119310502125705) (lf 69827109511223) (lf 8043618171436002656284)) (node (node (lf 1450157) (lf 9003083092232709718120) (lf 1450157) (lf 1450157)) (lf 1761367) (lf 115457138711704186097745982) (lf 9372026971011221946454)) (node (lf 1499191) (lf 8523603999) (lf 3309875) (lf 91268861460518))) (node (node (node (lf 927837191354310790) (lf 747687707626749966) (lf 927837191354310790) (lf 927837191354310790)) (lf 12819292335) (lf 69826438324303) (lf 3539325)) (node (node (lf 52231030431771) (lf 1107976778805067814) (lf 52231030431771) (lf 52231030431771)) (lf 14027432077) (lf 140204310192311) (lf 6862963501421172195358)) (node (lf 16040468655) (lf 5973401625) (lf 3219847) (lf 11007172748)) (node (lf 855785096552530086) (lf 106390194915959185433296928) (lf 3162439) (lf 1071941382837223450))) (node (node (node (lf 14161240211) (lf 9002902898769591320590) (lf 14161240211) (lf 14161240211)) (lf 1564833) (lf 13577380161132323012656) (lf 8043492068447412797464)) (node (node (lf 98967590600869) (lf 1071972171041849426) (lf 98967590600869) (lf 98967590600869)) (lf 5436465225) (lf 9445854497302006923448) (lf 8855274911780210950174)) (node (lf 11879702697) (lf 67626072694811) (lf 3522833) (lf 945844442769276954)) (node (lf 12416622761) (lf 2007269) (lf 3293523) (lf 1099005861554978920)))) (node (node (node (node (lf 13355786375) (lf 108862658150470) (lf 13355786375) (lf 13355786375)) (lf 4094124077) (lf 128108608430249) (lf 3375473)) (node (node (lf 1261056277933719577) (lf 891810587452260374) (lf 1261056277933719577) (lf 1261056277933719577)) (lf 118211393167559) (lf 1675407238955171892) (lf 8043537106642709839900)) (node (node (lf 128104447402149) (lf 9224263840848648126502) (lf 128104447402149) (lf 128104447402149)) (lf 1089990970954121427) (lf 68727732084829) (lf 7896107283534492270646)) (node (lf 11363716799950966136882) (lf 14832804045) (lf 3211559) (lf 1125997774183022642))) (node (node (node (lf 1171471) (lf 1044943974597197894) (lf 1171471) (lf 1171471)) (lf 4228341807) (lf 16980418733) (lf 3506553)) (node (node (lf 981886983952629915) (lf 9224263834251578359834) (lf 981886983952629915) (lf 981886983952629915)) (lf 14698537165) (lf 1684415537855774774) (lf 9371783744745506291740)) (node (lf 12684992653) (lf 65426780905495) (lf 9445881521099734106302) (lf 10805674120)) (node (lf 34638307680279) (lf 14967070879) (lf 3424567) (lf 135249326571638))) (node (node (node (lf 1225023082331373585) (lf 1044925283033743374) (lf 1225023082331373585) (lf 1225023082331373585)) (lf 17114325151) (lf 13503584176538449985582) (lf 3473791)) (node (node (lf 999903581619609754) (lf 1044932981091532850) (lf 999903581619609754) (lf 999903581619609754)) (lf 12322920488879407095822) (lf 9150697582724241866934) (lf 8043564129339985739806)) (node (lf 12819226767) (lf 14564384981) (lf 3482023) (lf 108862456823878)) (node (lf 1107989974287311014) (lf 1810593) (lf 3293511) (lf 108862658117702))) (node (node (node (lf 12147990675) (lf 90170288455702) (lf 12147990675) (lf 12147990675)) (lf 1548449) (lf 16175194289) (lf 6346391615862070296604)) (node (node (lf 1368103) (lf 1071984265669754984) (lf 1368103) (lf 1368103)) (lf 5436416017) (lf 69827377979451) (lf 8043681222930297585694)) (node (lf 11879686289) (lf 16846151899) (lf 3326231) (lf 130852890878062)) (node (lf 1531963) (lf 16577798375) (lf 3408225) (lf 1126034056389017716)))) (node (node (node (node (lf 891803995215036551) (lf 134151425589364) (lf 891803995215036551) (lf 891803995215036551)) (lf 8389107765) (lf 136904835670185) (lf 3482023)) (node (node (lf 1269787) (lf 747687708432056346) (lf 1269787) (lf 1269787)) (lf 1035941177416278150) (lf 136905641074869) (lf 8043564128240474112028)) (node (node (lf 128104447385737) (lf 9076870032243798425638) (lf 128104447385737) (lf 128104447385737)) (lf 1744981) (lf 14020102025499227422780) (lf 9371909859828724056118)) (node (lf 12685058227) (lf 14832738461) (lf 3326247) (lf 1108000967859552338))) (node (node (node (lf 1216014782356914191) (lf 1126008767890014278) (lf 1216014782356914191) (lf 1216014782356914191)) (lf 8523341879) (lf 131956697825452) (lf 3219847)) (node (node (lf 12684861581) (lf 9224470999834437779482) (lf 12684861581) (lf 12684861581)) (lf 1786062) (lf 140204444672215) (lf 8043735265026314502172)) (node (lf 103915460010125) (lf 122609976631495) (lf 1056895) (lf 97867340513330)) (node (lf 65424633159703) (lf 17114587295) (lf 3408193) (lf 891790800672309262))) (node (node (node (lf 114910844559497) (lf 1125990076326559758) (lf 114910844559497) (lf 114910844559497)) (lf 499769) (lf 132507191861423) (lf 8043483056850111528976)) (node (node (lf 270365) (lf 1125997774384349234) (lf 270365) (lf 270365)) (lf 14966972615) (lf 66528440295481) (lf 7896026205547059920926)) (node (lf 131403384938639) (lf 16711885013) (lf 3244303) (lf 891801246435426318)) (node (lf 3825639465) (lf 2900074) (lf 3457357) (lf 134151425556596))) (node (node (node (lf 116560313417874) (lf 91270471270422) (lf 116560313417874) (lf 116560313417874)) (lf 1450145) (lf 16443662547) (lf 6862900449926877265948)) (node (node (lf 161631833538599) (lf 1108016361223667822) (lf 161631833538599) (lf 161631833538599)) (lf 16174948559) (lf 69827243499579) (lf 9371900839435329765406)) (node (lf 168228903354419) (lf 9224371956933029675162) (lf 3473689) (lf 801732003941990438)) (node (lf 67624193450011) (lf 16040911047) (lf 3514795) (lf 84671790792726)))) (node (node (node (node (lf 900812294652559497) (lf 1098969577939697702) (lf 900812294652559497) (lf 900812294652559497)) (lf 12685107381) (lf 8255299691) (lf 3211639)) (node (node (lf 50031738740763) (lf 1044925283839049754) (lf 50031738740763) (lf 50031738740763)) (lf 5973286983) (lf 9150688575524852891828) (lf 8043600157037493141532)) (node (node (lf 1523886) (lf 9003056051943247773766) (lf 1523886) (lf 1523886)) (lf 14564368595) (lf 2089087) (lf 8855419042361449857082)) (node (lf 16443187381) (lf 6376087583) (lf 3522861) (lf 1126035157578367094))) (node (node (node (lf 783713206245908614) (lf 1108019658147938420) (lf 783713206245908614) (lf 783713206245908614)) (lf 12819325111) (lf 69826572574827) (lf 3416479)) (node (node (lf 34636696870935) (lf 945847192219435046) (lf 34636696870935) (lf 34636696870935)) (lf 14027432077) (lf 136905775308983) (lf 9298140883638609985564)) (node (lf 11142328850567662002190) (lf 1108007568621101266) (lf 2105599) (lf 135250735857782)) (node (lf 135802102669479) (lf 761945) (lf 3522881) (lf 11006967830))) (node (node (node (lf 1269907) (lf 9002758783581515202574) (lf 1269907) (lf 1269907)) (lf 1056817) (lf 1144046262788341966) (lf 5829873772398985314328)) (node (node (lf 1319069) (lf 1098987171736354886) (lf 1319069) (lf 1319069)) (lf 14966972559) (lf 136905775554793) (lf 7600896314765679738910)) (node (lf 3288702993) (lf 1794139) (lf 3408145) (lf 130852689133590)) (node (lf 12416639157) (lf 16242229476) (lf 3162451) (lf 1098969577671262246))) (node (node (node (lf 47832447000599) (lf 127554355527702) (lf 47832447000599) (lf 47832447000599)) (lf 696393) (lf 16577880243) (lf 7822131141761518780444)) (node (node (lf 1035927981128999046) (lf 1126035157779693686) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 16174948553) (lf 140204713140467) (lf 9150566932148176764958)) (node (lf 102816619585683) (lf 6241869853) (lf 3244315) (lf 1071947981584711718)) (node (lf 12819325107) (lf 15503777959) (lf 3228003) (lf 115458116829206))))) (node (node (node (node (node (lf 1196166) (lf 1125984578634203162) (lf 1196166) (lf 1196166)) (lf 16845856923) (lf 1621357445551554600) (lf 3211631)) (node (node (lf 1261038684137005078) (lf 801731996492808214) (lf 1261038684137005078) (lf 1261038684137005078)) (lf 179225630408775) (lf 68727597867061) (lf 9297870667660967264284)) (node (node (lf 1333122668064800809) (lf 8781541983078813581350) (lf 1333122668064800809) (lf 1333122668064800809)) (lf 185823505580115) (lf 1144052860663316666) (lf 8043618181331607306286)) (node (lf 1482805) (lf 14832853197) (lf 3473693) (lf 1044932980890206258))) (node (node (node (lf 112161729937549) (lf 1098976175009464370) (lf 112161729937549) (lf 112161729937549)) (lf 16980091061) (lf 16980517037) (lf 3408249)) (node (node (lf 102814874558611) (lf 7748380193164053757978) (lf 102814874558611) (lf 102814874558611)) (lf 128106595147913) (lf 69826975031351) (lf 8855274910680699322396)) (node (lf 12684992677) (lf 65426781003847) (lf 115457138711701987074490430) (lf 10805674113)) (node (lf 31339772796967) (lf 14967070935) (lf 3326259) (lf 108861047504966))) (node (node (node (lf 1187857) (lf 801730903155294222) (lf 1187857) (lf 1187857)) (lf 17114325175) (lf 69826438324271) (lf 3359103)) (node (node (lf 86441664369572614550765582) (lf 1125991177314582566) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 14832738445) (lf 135805189939383) (lf 8043555122140730982430)) (node (lf 12819226791) (lf 5973385241) (lf 3252619) (lf 17248321676)) (node (lf 9076653869361651925158) (lf 1827033) (lf 3211591) (lf 1125984578365767706))) (node (node (node (lf 14161436819) (lf 9003056021156922195982) (lf 14161436819) (lf 14161436819)) (lf 2105535) (lf 111225898279995991730552880) (lf 8043618169236979400728)) (node (node (lf 125355869667493) (lf 1098993768806121554) (lf 125355869667493) (lf 125355869667493)) (lf 5436465169) (lf 9445854496202495295672) (lf 9150422816960100646942)) (node (lf 11879702673) (lf 14832853203) (lf 3211543) (lf 91270472015910)) (node (lf 16711622837) (lf 1876133) (lf 3342675) (lf 1126027459319251048)))) (node (node (node (node (lf 11208351879) (lf 115459727917138) (lf 11208351879) (lf 11208351879)) (lf 4094124061) (lf 136905372803273) (lf 3408241)) (node (node (lf 12416393353) (lf 945853783786012694) (lf 12416393353) (lf 12416393353)) (lf 127008023109831) (lf 139104664576213) (lf 6862963500321660567580)) (node (node (lf 101716168335497) (lf 8781695105466144456742) (lf 101716168335497) (lf 101716168335497)) (lf 1089988771796639890) (lf 14020102025499227619420) (lf 7896125297933001785398)) (node (lf 1387172460931514421) (lf 16980353237) (lf 3227943) (lf 1098987171535028294))) (node (node (node (lf 25840603766799) (lf 1071965572361470022) (lf 25840603766799) (lf 25840603766799)) (lf 4228341791) (lf 16980222125) (lf 3539321)) (node (node (lf 981886983952621714) (lf 8781596019677272358938) (lf 981886983952621714) (lf 981886983952621714)) (lf 14631420108) (lf 140204444672243) (lf 7896107269240841109532)) (node (lf 1548461) (lf 119311441748167) (lf 9445881521099733975230) (lf 88520216608782)) (node (lf 30239992635415) (lf 14967038159) (lf 3506487) (lf 137448349827194))) (node (node (node (lf 79724190736521) (lf 1071946880798015502) (lf 79724190736521) (lf 79724190736521)) (lf 516157) (lf 132507192058063) (lf 3539327)) (node (node (lf 999903581619609742) (lf 1071954578855804978) (lf 999903581619609742) (lf 999903581619609742)) (lf 14027448519) (lf 9372058511608756486326) (lf 6862999530218191224862)) (node (lf 16040583343) (lf 14564384969) (lf 3514795) (lf 134151224262772)) (node (lf 1107989974220161190) (lf 1777825) (lf 3342663) (lf 115459727884370))) (node (node (node (lf 14295670937) (lf 747682203089190934) (lf 14295670937) (lf 14295670937)) (lf 2105533) (lf 9445818464106941382832) (lf 6420178592157042720796)) (node (node (lf 30239724216359) (lf 1108013062688784488) (lf 30239724216359) (lf 30239724216359)) (lf 7583965201) (lf 68727732002875) (lf 8043699237328807100446)) (node (lf 16174686381) (lf 16846119123) (lf 3375385) (lf 134151425761396)) (node (lf 33539064487963) (lf 15638257863) (lf 3440993) (lf 90169484083214)))) (node (node (node (node (lf 756688309946753158) (lf 135250937217142) (lf 756688309946753158) (lf 756688309946753158)) (lf 4094009373) (lf 9150666052579048063144) (lf 3506545)) (node (node (lf 32437673631771) (lf 801730903960600602) (lf 32437673631771) (lf 32437673631771)) (lf 1035945575462789254) (lf 139104664461525) (lf 8043591149838238384156)) (node (node (lf 8560118009301034123428) (lf 9224471006431507546150) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 5973385299) (lf 14020102025498824769596) (lf 8043699252721969889338)) (node (lf 12148170917) (lf 6376087639) (lf 3408169) (lf 1126015366369067090))) (node (node (node (lf 1216014783430770703) (lf 1108013061078171752) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 4228243487) (lf 138554572898476) (lf 3244411)) (node (node (lf 14832345229) (lf 9224480007033692536858) (lf 14832345229) (lf 14832345229)) (lf 1679437) (lf 140204444672183) (lf 8043744272225569259548)) (node (lf 11611185293) (lf 135804653068499) (lf 1056893) (lf 108862456791110)) (node (lf 93696104730989123407757334) (lf 778333) (lf 3440961) (lf 1044913188003184654))) (node (node (node (lf 7674638256168252850316) (lf 7305658328797149446158) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 499761) (lf 140203773452495) (lf 6862900443329807499280)) (node (node (lf 270361) (lf 945864784405479494) (lf 270361) (lf 270361)) (lf 16040714439) (lf 113643749955258445950812216) (lf 8043600158137004769310)) (node (lf 8781505959783715618958) (lf 14564368537) (lf 3260687) (lf 1098966829294845966)) (node (lf 3825639449) (lf 1892581) (lf 3490125) (lf 135250937184374))) (node (node (node (lf 116560313417880) (lf 97867541135382) (lf 116560313417880) (lf 116560313417880)) (lf 2105521) (lf 16443662515) (lf 7379409283991684235292)) (node (node (lf 100617059377319) (lf 1126030759733182574) (lf 100617059377319) (lf 100617059377319)) (lf 14027448465) (lf 13946306041455445753914) (lf 8043744273325080887326)) (node (lf 168229171789875) (lf 6241869909) (lf 3490073) (lf 891803996489564198)) (node (lf 67623924949019) (lf 16040911015) (lf 3539297) (lf 11007000598)))) (node (node (node (node (lf 112711552868493) (lf 1107976777194455078) (lf 112711552868493) (lf 112711552868493)) (lf 12685107373) (lf 16980517093) (lf 3252619)) (node (node (lf 1270046982769180699) (lf 1071946881603321882) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 7047028807) (lf 9298262528114529304756) (lf 7379535384781250838556)) (node (node (lf 164930771091501) (lf 9003083073541012045894) (lf 164930771091501) (lf 164930771091501)) (lf 14832804051) (lf 69827243729007) (lf 9150566947541339553850)) (node (lf 12685058213) (lf 8523604055) (lf 3457327) (lf 78074721927182))) (node (node (node (lf 927828394321764486) (lf 1126034056657453172) (lf 927828394321764486) (lf 927828394321764486)) (lf 12819325103) (lf 62129856929839) (lf 3441021)) (node (node (lf 52228882915351) (lf 1044926384021766182) (lf 52228882915351) (lf 52228882915351)) (lf 1810637) (lf 140204310421719) (lf 9371927859933582409756)) (node (lf 91277957943850287122137102) (lf 1108004270019068102) (lf 2105597) (lf 137449759113338)) (node (lf 135802505322675) (lf 761937) (lf 3547567) (lf 134149546344470))) (node (node (node (lf 1466515) (lf 9224119712466432475150) (lf 1466515) (lf 1466515)) (lf 96718788214909369626001440) (lf 1144046262788341934) (lf 6862891440528599253016)) (node (node (lf 1319065) (lf 1107994370991112262) (lf 1319065) (lf 1319065)) (lf 16040714383) (lf 136905775554777) (lf 7822257243650597011486)) (node (lf 3288670225) (lf 51133398278171) (lf 3440913) (lf 134151224066070)) (node (lf 12416639145) (lf 1908965) (lf 3195219) (lf 1098987169857306694))) (node (node (node (lf 1252047977422454807) (lf 130852890460182) (lf 1252047977422454807) (lf 1252047977422454807)) (lf 696397) (lf 16846315731) (lf 7895918118056491204636)) (node (node (lf 1035927981531652230) (lf 8781451911086266007590) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 14027399313) (lf 139105067229371) (lf 9298140884738121613342)) (node (lf 1089973376620331187) (lf 8389369933) (lf 3277083) (lf 1098969579348983846)) (node (lf 138001528610995) (lf 1908841) (lf 3260771) (lf 90170289389594))))) (node (node (node (node (node (lf 9597689991) (lf 91270472106022) (lf 9597689991) (lf 9597689991)) (lf 9224227824150620029082) (lf 1621361843598065704) (lf 3244399)) (node (node (lf 10330573028833030774806) (lf 1098969576328445974) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 179226167279687) (lf 1675407239156768852) (lf 9371657643955939688476)) (node (node (lf 101716168335525) (lf 9002902911963730853926) (lf 101716168335525) (lf 101716168335525)) (lf 185823505596499) (lf 1135045111048782010) (lf 8043618184630142189620)) (node (lf 64325255864371) (lf 16980353243) (lf 3490077) (lf 1098976176418750514))) (node (node (node (lf 918828892453732493) (lf 1107983374264221746) (lf 918828892453732493) (lf 918828892453732493)) (lf 12684992669) (lf 16174915757) (lf 3424633)) (node (node (lf 120409073885339) (lf 9224119719063502241818) (lf 120409073885339) (lf 120409073885339)) (lf 1044953874766045382) (lf 1684415537923153974) (lf 9150422815860589019164)) (node (lf 11611185293) (lf 47834326425623) (lf 140204578889951) (lf 134151224172660)) (node (lf 31339772796951) (lf 14967070927) (lf 3391797) (lf 127552745177192))) (node (node (node (lf 10035389090458612408334) (lf 891802895702867982) (lf 10035389090458612408334) (lf 10035389090458612408334)) (lf 12819226783) (lf 61030076637231) (lf 3383707)) (node (node (lf 855771900802187406) (lf 891810593760657458) (lf 855771900802187406) (lf 855771900802187406)) (lf 1695823) (lf 9372063017957968363734) (lf 6862972508620426952734)) (node (lf 11745419407) (lf 5973286937) (lf 3350935) (lf 91270270779430)) (node (lf 1107989974287311026) (lf 1827025) (lf 3227975) (lf 91270472073254))) (node (node (node (lf 10537345171) (lf 9003083042754686468110) (lf 10537345171) (lf 10537345171)) (lf 1548473) (lf 13577380161131920359472) (lf 7896107267041817853976)) (node (node (lf 125356406538405) (lf 1108000968060878930) (lf 125356406538405) (lf 125356406538405)) (lf 7583965261) (lf 2056315) (lf 9297996769550045495326)) (node (lf 16174686383) (lf 16846135515) (lf 3277079) (lf 97867542044722)) (node (lf 16711622825) (lf 16443547813) (lf 3318163) (lf 1099009160089862254)))) (node (node (node (node (lf 13355835527) (lf 127554355822696) (lf 13355835527) (lf 13355835527)) (lf 8389107771) (lf 136905372803241) (lf 3441009)) (node (node (lf 14563877001) (lf 945864778902454294) (lf 14563877001) (lf 14563877001)) (lf 1035945575865450695) (lf 139104933028053) (lf 8043555121041219354652)) (node (node (lf 128104447402121) (lf 9003056034351061729318) (lf 128104447402121) (lf 128104447402121)) (lf 1089990970819895442) (lf 14020102025499227619388) (lf 7896161326730020814902)) (node (lf 12416622771) (lf 14832803997) (lf 3260711) (lf 1107994370789785670))) (node (node (node (lf 43432789811215) (lf 1098987170125742150) (lf 43432789811215) (lf 43432789811215)) (lf 8523341883) (lf 138554573095116) (lf 3187075)) (node (node (lf 1286173) (lf 9224317877447106904090) (lf 1286173) (lf 1286173)) (lf 1687756) (lf 136905775538359) (lf 8043699236229295472668)) (node (lf 1417357) (lf 135804250415315) (lf 9445881521099197104318) (lf 10805641238)) (node (lf 65424633258023) (lf 17114587351) (lf 3350935) (lf 90169484050446))) (node (node (node (lf 97316510998665) (lf 1098968478562287630) (lf 97316510998665) (lf 97316510998665)) (lf 516153) (lf 140203907735759) (lf 5829873768000938803216)) (node (node (lf 1318945) (lf 1098976176620077106) (lf 1318945) (lf 1318945)) (lf 16040730831) (lf 2039929) (lf 8043591150937750011934)) (node (lf 16040452239) (lf 14564384921) (lf 3547567) (lf 90170759168014)) (node (lf 3825655861) (lf 1712289) (lf 3490121) (lf 127554355789928))) (node (node (node (lf 98966516727954) (lf 945840589646282774) (lf 98966516727954) (lf 98966516727954)) (lf 1515681) (lf 16577896691) (lf 6641539521041959993372)) (node (node (lf 161631296618535) (lf 1126027461198299240) (lf 161631296618535) (lf 161631296618535)) (lf 14027448525) (lf 68727731871803) (lf 8043735266125826129950)) (node (lf 1466419) (lf 14698569883) (lf 3408153) (lf 135250937389174)) (node (lf 67624059232283) (lf 15638257831) (lf 3473761) (lf 747675612864626702)))) (node (node (node (node (lf 900803498022609030) (lf 137449960472698) (lf 900803498022609030) (lf 900803498022609030)) (lf 8389107757) (lf 8855486620552901755048) (lf 3539313)) (node (node (lf 50029859676187) (lf 891802896508174362) (lf 50029859676187) (lf 50029859676187)) (lf 1035945575865442438) (lf 139104664330421) (lf 6863008536317934354460)) (node (node (lf 1425580) (lf 8781596032871411892274) (lf 1425580) (lf 1425580)) (lf 6241820755) (lf 16980599029) (lf 8043708259921224646714)) (node (lf 16443154611) (lf 6376087631) (lf 3506473) (lf 1108013062487457896))) (node (node (node (lf 113811198713999) (lf 1099009160358297710) (lf 113811198713999) (lf 113811198713999)) (lf 8523341871) (lf 138553767592108) (lf 3375485)) (node (node (lf 8117414157133615939724) (lf 801732004143317030) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 182525104881741) (lf 136905775440087) (lf 8855419025868775440412)) (node (lf 1433647) (lf 135804116164807) (lf 1056889) (lf 130852689346670)) (node (lf 101717107957927) (lf 778329) (lf 3473729) (lf 1098956383531728910))) (node (node (node (lf 7674638256168252850312) (lf 7748380186566983991310) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 466993) (lf 140203773452463) (lf 8043492064049366286352)) (node (node (lf 270353) (lf 1044943976207810630) (lf 270353) (lf 270353)) (lf 13893165199) (lf 113643749955258445145505848) (lf 7379535385880762466334)) (node (lf 3288719401) (lf 16711885001) (lf 3293455) (lf 11007172630)) (node (lf 3825541145) (lf 1990885) (lf 3408207) (lf 137449960439930))) (node (node (node (lf 30238650343447) (lf 108862657576982) (lf 30238650343447) (lf 30238650343447)) (lf 9445588753034933305504) (lf 16846348531) (lf 7526983236581629083676)) (node (node (lf 96218610196615) (lf 1108019659758551156) (lf 96218610196615) (lf 96218610196615)) (lf 14027432137) (lf 13946297033705294348346) (lf 9150548917749667250206)) (node (lf 168229171806259) (lf 6241869901) (lf 3522841) (lf 945847192018108454)) (node (lf 12685107379) (lf 16577781959) (lf 3162467) (lf 91268860657686)))) (node (node (node (node (lf 112711552966797) (lf 1125991175703969830) (lf 112711552966797) (lf 112711552966797)) (lf 12685107357) (lf 16175112397) (lf 3277175)) (node (node (lf 1270064574955225115) (lf 1098968479367594010) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 12101532535098593321030) (lf 2023543) (lf 7527109337371195686940)) (node (node (lf 11879686309) (lf 9076897071433748742214) (lf 11879686309) (lf 11879686309)) (lf 16443416787) (lf 69826975227999) (lf 9298140900131284402234)) (node (lf 16443154597) (lf 8523604047) (lf 3195187) (lf 84671791693850))) (node (node (node (lf 927837190414786694) (lf 90169483116558) (lf 927837190414786694) (lf 927837190414786694)) (lf 12819325087) (lf 69826572574799) (lf 3473789)) (node (node (lf 34636696870927) (lf 1071947981786038310) (lf 34636696870927) (lf 34636696870927)) (lf 14832738445) (lf 140204310323415) (lf 6862945487022662680606)) (node (lf 11879702695) (lf 1108007568621101254) (lf 2105593) (lf 10805674006)) (node (lf 135801968418983) (lf 1056857) (lf 3178821) (lf 137448081276950))) (node (node (node (lf 1728659) (lf 8781451897892126474254) (lf 1728659) (lf 1728659)) (lf 1564857) (lf 1080995317645164718) (lf 8043483061248158040088)) (node (node (lf 1319057) (lf 1126008769500627014) (lf 1319057) (lf 1319057)) (lf 131406606491847) (lf 136905775456473) (lf 7896044219945569435678)) (node (lf 7583703057) (lf 67626206978075) (lf 3457297) (lf 137449758998550)) (node (lf 12416639129) (lf 16443580645) (lf 3227987) (lf 1107994369112064070))) (node (node (node (lf 1252047979033067543) (lf 134151425392662) (lf 1252047979033067543) (lf 1252047979033067543)) (lf 178126521466952) (lf 16846315699) (lf 8043492070646436053020)) (node (node (lf 1384489) (lf 9076599816266155704358) (lf 1384489) (lf 1384489)) (lf 1728595) (lf 139105067032763) (lf 9371927861033094037534)) (node (lf 1089971177462849682) (lf 6241755165) (lf 3293467) (lf 1107976778603741222)) (node (lf 16845889723) (lf 66528037642313) (lf 3309923) (lf 747682209934393370))))) (node (node (node (node (node (lf 11208302727) (lf 97867541872690) (lf 11208302727) (lf 11208302727)) (lf 4094124085) (lf 132506789404841) (lf 3285391)) (node (node (lf 10330573028833030774806) (lf 1125991174495322134) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 179226167328839) (lf 1675405039931916340) (lf 6862945485923151052828)) (node (node (lf 92919941079177) (lf 9076689888258703278118) (lf 92919941079177) (lf 92919941079177)) (lf 120410953392339) (lf 1144052310303523002) (lf 8043618185729653817398)) (node (lf 64325524299827) (lf 14832853149) (lf 3490079) (lf 1107983375673507890))) (node (node (node (lf 112161730035853) (lf 1125997772773736498) (lf 112161730035853) (lf 112161730035853)) (lf 4228341815) (lf 16980418765) (lf 3449251)) (node (node (lf 120409073901723) (lf 9224173762259030786074) (lf 120409073901723) (lf 120409073901723)) (lf 1044953874766045320) (lf 1684412239320891446) (lf 9297996768450533867548)) (node (lf 1417381) (lf 65426781003799) (lf 140204578889919) (lf 137449759055994)) (node (lf 31339772698647) (lf 17114587355) (lf 3424565) (lf 134149814943860))) (node (node (node (lf 10035389090458612408334) (lf 945846091231412238) (lf 10035389090458612408334) (lf 10035389090458612408334)) (lf 17114325167) (lf 13503521126143666798638) (lf 3441023)) (node (node (lf 999887088878043278) (lf 945853789289201714) (lf 999887088878043278) (lf 999887088878043278)) (lf 61028197523471) (lf 9372063017957968363702) (lf 7822203200455068467230)) (node (lf 16040452263) (lf 8120901657) (lf 3449251) (lf 97867340546098)) (node (lf 1107986675685277862) (lf 1826977) (lf 3260743) (lf 97867541839922))) (node (node (node (lf 12147957907) (lf 9224470993237368012814) (lf 12147957907) (lf 12147957907)) (lf 1548465) (lf 16175194345) (lf 6198817663272125448220)) (node (node (lf 125356406571173) (lf 1126015366570393682) (lf 125356406571173) (lf 125356406571173)) (lf 5436448785) (lf 69827377979483) (lf 9371783745845017919518)) (node (lf 11879686313) (lf 14967070931) (lf 3293463) (lf 115459728089170)) (node (lf 16711622809) (lf 16040927463) (lf 3375457) (lf 1108019657879502964)))) (node (node (node (node (lf 13356032135) (lf 130852890706030) (lf 13356032135) (lf 13356032135)) (lf 4094074909) (lf 132506789159081) (lf 3457393)) (node (node (lf 972878685320454280) (lf 1126015363751493654) (lf 972878685320454280) (lf 972878685320454280)) (lf 963883583378350214) (lf 139104933028021) (lf 9297933718055750565916)) (node (node (lf 101716168319113) (lf 9003083055948826001446) (lf 101716168319113) (lf 101716168319113)) (lf 1089990970954113170) (lf 114852675792889672658288700) (lf 8043744286519220420662)) (node (lf 134702591025331) (lf 16980353229) (lf 3309863) (lf 1126008769299300422))) (node (node (node (lf 43433863667727) (lf 1107994369380499526) (lf 43433863667727) (lf 43433863667727)) (lf 4228309023) (lf 138554573095084) (lf 3195259)) (node (node (lf 1279072875734892573) (lf 9224416956638909235226) (lf 1279072875734892573) (lf 1279072875734892573)) (lf 1786060) (lf 140204444672231) (lf 8043708243428550230044)) (node (lf 97318390243469) (lf 135804250415303) (lf 9445881518900173848766) (lf 91270270746662)) (node (lf 65424633258007) (lf 17114587343) (lf 3375425) (lf 747675612596191246))) (node (node (node (lf 114908697043081) (lf 1107975677817045006) (lf 114908697043081) (lf 114908697043081)) (lf 516145) (lf 140203907735727) (lf 6862891436130552741904)) (node (node (lf 270367) (lf 1107983375874834482) (lf 270367) (lf 270367)) (lf 14027448463) (lf 66528440393833) (lf 6863008537417445982238)) (node (lf 105015105872015) (lf 14564368585) (lf 3211535) (lf 747686058359308302)) (node (lf 3825655833) (lf 9445732885817342951584) (lf 3391821) (lf 130852890673262))) (node (node (node (lf 116560313385106) (lf 1125984577425457174) (lf 116560313385106) (lf 116560313385106)) (lf 2105529) (lf 16846332147) (lf 6715326497336932417564)) (node (node (lf 161631833489447) (lf 1099009161968910446) (lf 161631833489447) (lf 161631833489447)) (lf 14027448521) (lf 69827243630651) (lf 8855392005370522796062)) (node (lf 32439284441139) (lf 16846119067) (lf 3424537) (lf 137449960644730)) (node (lf 34638576115739) (lf 16577847527) (lf 3490145) (lf 891790800940744718)))) (node (node (node (node (lf 900812294652502150) (lf 801732002532704294) (lf 900812294652502150) (lf 900812294652502150)) (lf 8389107741) (lf 9150634525732254580904) (lf 3178869)) (node (node (lf 50031738724379) (lf 945846092036718618) (lf 50031738724379) (lf 50031738724379)) (lf 1646665) (lf 9298276040563618513108) (lf 7896026204447548293148)) (node (node (lf 1523884) (lf 9224317890641246437426) (lf 1523884) (lf 1523884)) (lf 7852433491) (lf 9445872513900345000124) (lf 8043735281518988918842)) (node (lf 12416622757) (lf 8523604059) (lf 3506477) (lf 1126030759531855982))) (node (node (node (lf 113811198828687) (lf 1126030758122569838) (lf 113811198828687) (lf 113811198828687)) (lf 8523341855) (lf 1957999) (lf 3391869)) (node (node (lf 17044242358287) (lf 891803996690890790) (lf 17044242358287) (lf 17044242358287)) (lf 1712333) (lf 136905775440055) (lf 9150566931048665137180)) (node (lf 61026049777679) (lf 135804653068487) (lf 1056881) (lf 134151224230004)) (node (lf 135802102669491) (lf 778321) (lf 3506497) (lf 84671522357270))) (node (node (node (lf 7674638256168252833928) (lf 8781397854696597929998) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1056825) (lf 140203773255855) (lf 8043618164838932889616)) (node (node (lf 1319071) (lf 1071965573972082758) (lf 1319071) (lf 1319071)) (lf 16040845519) (lf 113643749955257345633878072) (lf 7527109338470707314718)) (node (lf 3288719377) (lf 16711884953) (lf 3375377) (lf 115459526115350)) (node (lf 8120639513) (lf 1990887) (lf 3440975) (lf 891803994811842598))) (node (node (node (lf 47830836387863) (lf 115459727441942) (lf 47830836387863) (lf 47830836387863)) (lf 630857) (lf 16577880275) (lf 7600770212876601507868)) (node (node (lf 1035923583082487942) (lf 1126034058268065908) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 14027432081) (lf 13946306040904549089338) (lf 8855419026968287068190)) (node (lf 133602945179827) (lf 8389369947) (lf 3195163) (lf 1044926383820439590)) (node (lf 16845873339) (lf 16577781927) (lf 3195235) (lf 97865930522646)))) (node (node (node (node (lf 94568470151309) (lf 891810592150044722) (lf 94568470151309) (lf 94568470151309)) (lf 16980091067) (lf 16175112365) (lf 3309943)) (node (node (lf 1270064576834273307) (lf 1107975678622351386) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 128107132035271) (lf 69827109511255) (lf 7600896313666168111132)) (node (node (lf 11879686285) (lf 9224471024023693590598) (lf 11879686285) (lf 11879686285)) (lf 1098999269854716114) (lf 115457138711704186634616894) (lf 9371927876426256826426)) (node (lf 9002857885867424759972) (lf 6375989279) (lf 3277107) (lf 11007000712))) (node (node (node (lf 927837191354318991) (lf 738675010813771790) (lf 927837191354318991) (lf 927837191354318991)) (lf 17114325179) (lf 62129856700463) (lf 3506557)) (node (node (lf 52228882915343) (lf 1098969579550310438) (lf 52228882915343) (lf 52228882915343)) (lf 1679501) (lf 140204310323383) (lf 8043537107742221467678)) (node (lf 11879702671) (lf 1108007568553951430) (lf 2105585) (lf 88521021947930)) (node (lf 135802505322663) (lf 1056849) (lf 3293509) (lf 945840593270620186))) (node (node (node (lf 12013756563) (lf 8781541969884674048014) (lf 12013756563) (lf 12013756563)) (lf 1564849) (lf 1974385) (lf 6862900447727854010392)) (node (node (lf 99517413531813) (lf 1044950573277577298) (lf 99517413531813) (lf 99517413531813)) (lf 8781650092566125265038) (lf 9445854497302812229816) (lf 8043618172535514284062)) (node (lf 11879702701) (lf 67626341195803) (lf 3490065) (lf 90170759266330)) (node (lf 16711622839) (lf 15638241445) (lf 3277139) (lf 1126008767621578822))) (node (node (node (lf 1252047979033116695) (lf 135250937036822) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 1630279) (lf 16309182643) (lf 8855148809891132719132)) (node (node (lf 57727649128487) (lf 9224173768856100552742) (lf 57727649128487) (lf 57727649128487)) (lf 1522266157846528083) (lf 1144052860663513306) (lf 8043618178033072422952)) (node (lf 1089973376486105234) (lf 8389369885) (lf 3391773) (lf 1125991177113255974)) (node (lf 12550824091) (lf 66528037642281) (lf 3342691) (lf 891797398010511386))))))
set_option maxRecDepth 524288 in
private def p17926 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24a4142460188de259a2fec461135217aa1c8c3831369034606883908abb034c2ae45f981a226922f8c20f13151796299862289a714d42694089868602222e6c53313b1084629a82108a7b14f434745bb83b61912290c53d131d135e29a84d689ab14d426a451f8a62147a286c5310a410356299850c8093035402444658a6e1192041c0d30105021e06980868a1f14cc28745138a66144a285c5330a151446299851088c314dc23045998b7616622d6c5f10b99161e2f885868b4716b42d145698b5a15a22bec5e50af9159e2f285668ba318442e8459b8c22166a2d4c6270b51173e31c85ce8af7181c2bd45f38c5a185a2f6c62d0c010f462fe83d0878317cc1e045eb8bda0f022f4c5eb0781179e2f483c08b6f179c1e0425b8b6e096a2dac5b504b5011e06a80468187033c06145398a72278a24ac53b0929011606a80448a5f14dc4d0405781ba015a02ac0dd00a9014e06e8052816b036405a40cb81ae032a064c0d7019111ae29f846a89c714f4271452d8a7214ba270c53d09c1137e29e84de818f035c063452b8a7214b2294c5390a55145e29c8528844b14ec28b401d844a00722dcc25b0782264c2dc45af8b5e096a2f0c25b0b7616e2251c3d1126a17f42fc85e50c36178431984a30609285623d898493cb10644f24a13834205d2307c2eb078217b4308860f134128460a2800b008117de0ff81188b870f442e185f68c630c9449645c38c62170c507c29b050905e60a28a0d023205e44dc4a0d828a002c07d4a0b84060462504c1530229150e20c851b0a85281e494859c940b0a6c13e4a0385360a0a2aac5e50aa928062de827c93ff0ca414349fd86c20c124fdc4cf094d27e61b682b08c3b181c30e49f7825a045a4fac1ff030127ce2ce86310b860a0a4f8c359060927be30285c492b3256407846058c3618122a1c4f70a8618ca4f6c3610bf527ae09a893c93d313dc4b683048bf717ec18249e7928a03ba4f2c51b0891180e31886029257257c07845ff8bfe0f42251c4a309ed124e1e8892b0505022606881d50111122e245849307b1278e1d3852e93c3022c03749df85ea0e0c1e744638a6e118a24ac4950716145a4eec53b03c6123c26f49db80c60c3a4ecc2170a2102be06a837d015d275e0688213015d2756238805d063a0c322aec1d7068e02161e0855d0109151e06a81d7068e151c02349d3828a04624e8c2130afd157e2f8855e808b05741758044939f081408b49cd88da0f744e5c3e907b1271e1a3899e934b0dfc4d245858be2161238fc46d07b11aee14a828f07d60a9a354c3e107b11a1638f86bb0d520264342471f938e1b9c04a871e93930b54158496f92de11924e3c09701261bf24e2c21706fe270e06880ae9383018c00149bf824a038a2bfc0d30afd16ce12d80870b6615be313856e937b16cc12d49bb8ade189c2ad44d383ae134c04486298c5215ce2f885729373002c001448380ba0c2a108c4830421152e2a580d30ae602222aec56f0c4e17aa2a4c5490ab915fe044857f015d26de2ce86198c6218624d9c107136526d6001805906e126ce1f280e48ac3051407b454d8a9a15824d8c92b07a1262e068898a935f062c2d2856c935b0f940ce80e68beb17d41e849ab80b2000a2bfc57f0c7215b24d4c5490c1d151e2ad85470ade02224d3c00900052696289863f0a96161405749a381a602224d0c15d05d61192108c2110a25188e10b837f09ae144c31186378c7218da2dfc5e50b7d15d62a68574933f0354044856f0a8e156c024499d87de11624aec3f1052916462c8895d0509266e0d5893c8d1f10342714215842a0834104868e842b1a2c10a86a687230e44057499781b20e1c4cb499987be03924cbc3a5079d16c62d8825a932b0c9414049938a9a17ca322c0f3038118962a3862487230f042bf86390bd1007606c8391003a02d22f7c54b0bde0f022e9c5f10ba5190e32286428aef15dc2b1c6310ac5169631c85a492ff003c4bf4991814217742bcc61b0af1263e20884e28e871d0c3a08274931b08e408c498b815e062c2c085a78c4e169a4c4c47507b1261e23783d8930b0f6c1ec4983801e000a4c0c197020a03924bfc3f901f5064e0c9806c811f036c04740c581ae08f40624951824e04522c4c9510b1125f6019897b8aa217124bcc3ef07b125de2c585518c3615424bac335061d25ce02e80028a4714c429149718c7215fa4b7c25b0c1e18442da496d8bba25ae30d863292d3049400f496787ca0f624b2c5f707a11596303856492b3256414145c98bca17224b1c0050075258602d80028a8b15142c8495f8b220a1c4aec5450b9515062a085c3050d256e05b80a1006615dc2a7c6310a9d24f649e80f092b317242f2858e92af0a1c4aac30512a7170c4a8c6310bb5251e29f853b085e251c0968742928f14fc29d8946929f06b41918942929b05cc4a08302929717942f045fb8bf60f424a4c3d1060617ee2fd85df8c0e177a4a3c127085d25161e885890c6217da4a1c30502ea25062f085e50b4124fe09b80f0926b0f4449a8174927b16242a0859d02e924ee0b8859d0a8216240774939835a05d249bc5fb07a124d62fd859f8c0e167a499c00d000516f631685bc9263018c0c0492f800a000a496c3d1050e24ae2fb89298c62170a2a1c543124f17e41e849258c621622491c2890549) (ReplayFast.packedGroup 6 0x178430a84608df31adc04986f88cc3024c1bf86fa8b0f035c06c80db0cc2024c32e40c380ea073c2c380c2962b035c06c84f109d229ea372c0d701b2139c353c6a70dc92c4e02d817c962300041b58a9d06120e24587c131079d2c36123845502a60fdc29642a795aa0a9a067c0d3019e0c9403d45218a52148429641e383c61244271416982d2015a519c14d023125764ae8abf14652b5614982ef05292a8e23686a8952711d428346bb93fa0d844c842ed855e0bb4158444b88de145428242f188960bc4235413f829204fc13a43c580be05fc0ec81808147028c01343c387860f1435d4a1b87c62b524b6c2ed08f62a4c23d8a1b15460c3227ac30312da13d2045c08b002514e6237851507c2141428083d9048e115429c47438e86171a2a0c5410bb52c2e2d18b0685ff0a1c4a982fe961304d44f24b0781e205d4541c13515052c16193894293d310644f44b03833e01ca4cdc1e913352c0619281ab1285258e06e80d712c52bfe23b89848ec301643b04afd81ba035c5574afb87de11dc1ec4af981ba0afc55c4af787960f1c1fb83f906792bd6239817c95e709b413081c494770afc21984fd055d00d617980348c7307840ec80f88247048c31c42918546002414849bb87b628ea231c15d05d6118a19fc1d7068e021c4dd804686770cfc1e1833a87630ec4065438786c20c0a098c34f06920a4a02ac2af05960b4402a838706e104be097813104e9289616a82ac85f30be4512846a95e30fdc4c44aef85b60ab20cdc19b04e92bb6192830095d7041c00383df07da288c072894715d303e412081d904c52b9e092811695cb260413a42a7854e0a4a571c2430a55065e0cb80e0823b045c08c8123023a050c13a4817902e2b3e0928ace92a32aac4a84ae1870a10b256fc3e913112b3e08a8117152e2b3a01ac163006a014a56ec247047e04624c6c24113192b6e1238a5295b30ab4569c2b105220a5455fc3a3157d2b3e09289bf159e2b4c0734ad5822e045407180e715a2086456a4ad384322b4a56bc117022a2b5611d8ad382c209d2568c0e703c2038a567c125137e07840734acd832e09d2554c00f15510be617c846a9593041c564415180160fcc0a880fa959702c40134ac981c608840724ac1801e0a521d7c3af0a55294e1d78a528757003c1fc829507562b02563c3ed13b12b161b58a1a9587046410d811495830ac400782ad15522afe1a589de957b11c435443ab87460eac15844ad83be294427184ad0d512aee09581f783ee045a55cc12d004503de1fc800f01ed2ade08a823903b6059a07bc0f703b6046411c8ab5823204540b3c167043609d2559c11d02292ac606e80db000e041c009403981ba035c01c419381b2036c02d81928073051401c4957864a255a557c00d05aa00ea556c0dd01b6001c009438f88fe0c2a111c42f0862088c1c7822495570bc4228816508d52aa61fc8290954f01fc1438aa58ad2172a551c349047b0eac1e740a7847a0ea405380c89543015c0b18114953f077c50f84e3095a12dc4c2452187ce27620f2c1e50a410d5e1ab84e2953b0dac1574a9b88ea25e254cc14714cd2a5e08a823b022d2a561f3846708b92a4e1c1838906190156013802102d20152548c3db0586119c2184a358a9e158c019862300fd098e1318a3493bf098c4ef499784c6265a1e7c263079d09d61318274951f11ac0b28a8d82420452545c263022a03dc07d812103b609d2544c2bf10311b4605b81af0da12a1e1598a85858a0ab2541c1e902312a0609b893c94f729ec37d46a7812a1a9a361c2c505051b0635686eb01261c4a334c6690d86025c3604a7f8406045a53ec107137d285e0f48a1694f71c7404986b894f311cc1ec4a77926e167c0b84577816e02842bb807e94eb251449f40ab80be07fc05549e98a3627a2539c3270bf529c62aa803294df0db415740798dba1b3c03c865e8dcf139c3734a6d88f60f62535c49d0a3d28c623a833893e301744c14947820e038a3a1c5df060514fe00380028a7703f4518427392ce0a1a137c9f10561098e4a383e304c614fc29d812d057e10ca135c0b70065098e139826f04d6098c3a14a6986720a52533c12d022929961f183d894c718dc2f34a6180b605fa52fc1ab1269295e0838a5694bb156c52dc56f1345152e2a5825a94b30afc1564a57800e03da52ac2b30559294e22b852c94a3077c2704a4f869e0d241464a4d852e1052525c16300ad189e09a862694930c8c1434a478212288c07c80e503b209040e24a45852e0a4a521c6370b6129061938300947f06c40774a3d86420c441854a3b87ce0f6251cc1af02e928de0648040946b08840af827494670fc41484a3183060392515c0ef01fa28aa517c11101c928b630e858c945728640724a2387da288a514c05b111526d619389b4944f0c8c1424a2585e20a42511c10901ed2886007800d1081287e0ef84de8397018c0bf41c7839609740e34a1d836221ea50dc47b061d28660c18170942f167c0ba49e38a3212a24ecc46f07ba0f624dac1b100fd26960eb85b8934306c407845878b0e096a308c6110c3d264e08380e0931f18441e8498b850a259e4a983008d1f0d5c270464585ee015231cc19b01cd18ce27c83d88c5b0c8c19388748c4f068407d462386420b1414a461b862e0c0230bc05f02fd18464a583008c0f)) (q (ReplayFast.packedGroup 6 0x89205ec0d701520114049858701b202f40e781d703a61b4c36786cd09661a1406887070cc2140c58a85cd0c7e18d4321813b07361bcc25c8b3d08c61ad209dc0dd01ae02a402280930caa03342f782eb0a3e1ad424e8b3c81a30f2c13483c913ba123c5498224817b02a4022820b0b0e03342a54045815209b406e80d7019a03641e6827104c2036c36f86630cae083c0688257077a1b3c29a8347017a0f8422587390d0a08dc1d080450e32135c1fd846b086e08cc38a8aab05e21c0c55183d902ae00ac23985b50186166c34a813b01d2070a119c0cd0152035c36f80dd0cae036c33183bd0d9e14d41a38257041e036405e83e108961ce43428237008a1c641d080d105c600b406081590e02108c383837f0bde18fc28940c18b6a152402340bd81b6198c1de86cf068e14d412b820f01ba195c06b86df01520334060871902ba0bac02280bd01720cfa060c0d70dbe02a41e380d9079a09c413080c1046e08cc3428703089e11ac295852d0b030fa42bfc4751309030606d8663077a1b3c1a3853504ae034410780dd0cae033406c83cd04e2135c1fd846b0afe178406086410e960094210870706fe144a2bfc0db0cc60ef436783470a6a034410780dd0cae035c36f80a9019a03640ac81570e021c0c5a28425089e1c1c389868506fe144c17383a114c5135e29a85e509ae1c7431584230bc2056438043bd84ae034410780dd0cae036c05483cb04da033459483bd0e4a138c1fd896f0e3214f420580190e6d0ef60548b2904ae034410780dd0cae036c33180d70dbe033406c83e108961ce43428531077a1c640ae80450bc20ee41a186410e2e144c246871c877b035c06c80a907c2112c39c8b3f0d09095e068820f01b6198c12b81d703a61b3c38283bd091e17e438343bd81b6198c0eb86cf039e1a541e58a9e81a3036c33183cb090203440e781d70d2a2a7c36740d181ba195c068870102b2083c06d8663015203342bf83bd07720d1c4eb86cf0b0a2ca412d457f81ba195c068870102b2036c331857f0776267a2bfc0db0cc6083c2bf40d18902083c06e865701b6198c06b86df01520f2c1368b450e0e14cc1bf80c104aa056c0ae86ff0e3214f421286cf0e260d1c17389c301a2160405d85838ade021a060cb450e0e0dfc06e865701821c64212871305ce174406e8657168a1c1c0608719084a1c4c1078583015d030629980dd0cae036c33180d70dbe02a41e5826d019a030417586cf09c60fec5a4c52f0c262d1e2af8048968b083c211842b0e321c4c1be8b450b06270a5a2c0dd0cae0bac2e8c5d10569083e12882530426083c10b87010e0a1c74211871901ba195c17580db0cc60f2c024899f0abe0d0c1a386130e2e1b3c23283fb03c52d0e28982e714c525be0ae82eb12dd2c8606c80dd0ca21a84054815902ba1a3421186b48e730f1c130852b0a521c6e23689788bcf108437245cf85ce179c2e782b48a1702a45a0844b0902035c06c80db0e361a1459080d701b219c411b839901ba193c1e5826d01b61a9c37283770a1618d431e86431352147c286849d086e13841fd852f0e721a8a5a0c44b090202a41e5826d01ba035c06c80db012e0264326871b0d0a13c41cb822d0dee1a0c10680d50c6a18f432189a90a3e143424e843709c20fec29787390cfd1bde06d80d9164116c606b80d90152112c38d86850cfa08ac2c38481019a07b458a81f3091e1a4c0e985b10b4a062235ac0d701b21ad404986f6967b035c06c80a9078e09842948b3d0d091afe06b80d90d12024c35f4b3f94f62cf61e5826d09c2037406d84670e73103420580190e761ce428d873494f70f34138846d09b225e4235471b878e098429484af15451b3e05486cf0e351c1e05480d701b229ea37cc22d0a3d1b3e06b80d90df11a5605480d701b21c1c36780950d2918ce213863296770fdc1ec4b398a0a140c23a8a52964f115c5934b3787b6119c4dd8b3509f210b2054c0d701b202a44fb873e966b119c1f3845a96670fbc551497588ee25d2598c2db05612bde0ae84608bfb057417585fc934b0d1c4d24a6180c60f6457b830e8dfb146c25446e7857e0aba24ac473032a29820e5c0630396125418644ed8dce13b427486fc8dcf1b9c36f4b2f94b617a2596c0d901ae036c32c8341068e19ec2588680965715d44d1404582ba096c2af8573008a02dc04340c182ba0d1c0eb82171656030405d85b29657085c1bf82eb02ba0d1c0eb85b901721572594c0d70dbe036411b822f0d0a12cc3834b238ae6287e1a289a28f330f2c06b81d503a61afc366849103c914861e5826d01ae192c320851f093a137c240848d164512c61e583c704da098425884e10a42137a28ec0d701b2089c11686d30a1f12cc342446381ae036404984b30d0a037432a82eb04160f2c13680cd13ba138450f86610df6140c1fd84810f32143c31e863f135217bc28e846289670f2c1e3826d04c212cc2708521143d2c9e1e38261164b14b458f852a9647143c37d4b21891e12340394b1f88ea141258ec4910d612c6e06b80d90132025c27686829633037406b865302ba1b8258bc0d701b21b8c04a86a48d4f035c06c86a68d73037406b865305d60b8c370844d0db1196e06b80d901b6196c04a865e8d6f037406680d901b61a8435c86b70ca2197435a81ed03e214cc0eb815d05d6) (ReplayFast.packedGroup 6 0x4040618a5d008d030e07480d701b209c41308029026e054c33540c181b2037406b864d05d2036c32c8345078e0f342af85ad008e0a74014827f058e0b7c33b40bf81ae036c06c80a90056026432c80dd0c9a14bc30486130c8602fc596868509e21be205fc57303aa268a022c0a90056021413683cb0a16138c1fd80450182037406c864f017e1a8a060c26d079600ac28584e307f602a406e80d701b20264326867f017f05741758b48817b00ac05480d701b20e5c1c98685096219ea042c0d701b22c5c04c868080ef00ac1e5826d0a16137a022c02b079609b406c80450d4a142c29e4045805602a41e5826d01ae036404c8681168214f2015c0a9079609b406e80d9008a1a84328802b02b2056c0ae868d0d121ad420f80770d9e14f42068a7b09c101de022802b0152036435080dd0ca2057435a8b210e0e056434684250d5a0dec173841f02b61a240ab869104aa096406b867d01b6197413680cd04c20d1c042808700ea01dc05d86990d6617bc07985bb0c7e0724108869302ee130c1ec4085808a00ac590870701b2037432881590d1a02a4350815d0d6a1094356837b05ce094c12c80d70cfa03342b6856f0c6e17a4288839f017a1aba016c0b7017e0212015c0d701b2011433e80db0cba037432886a10152030c0608029016e00ac01686910d5e082c06a8251040e1a4c06886cf068e021c06c80450186030401480d70cfa0374328802b0d2200b4357820b0d420354103869301a21b3c05482090d1a108c35a868503a602fc09d822b0ad615c432189a903da11941ff86be81ab035c06c80a9008a030c06080290cfa0374328802b0d2200b4357820b0d0a14c40e980bf016e1a8411580db0cba0f2c13680cd03861b3c06a85af137a190c2b7851f010e12741a184df091a1ac2105c3c704e2098422b8b0d0a5607c631982ae83db036413882610a3e143425084370d3203cc0a941d381b2011406b867d018202a405b80c30d4208ac06d865d019a09a41e484e503da08941f087390d0a14c42d886cf03870d1c0eb85b28183030c09d80d9008a1a8405480d70cfa08ac06d865d01ba194406682690792070c27281ed044a0f8439c86850a6216c406041c3818604ec06c80450d42035c33e822b01ba19441e5826d019a011c2af81c303a61b3c26f80d513ba112c3498727040e096a0e9c0d901ba0114328813b008e157c06186a101ae19f411580db0cba0f2c1e3826d019a098429a81d7067e096c03a80770412081c34c86b30d1a1a4c0e281c9067210a40bb8a608387036406e80450ca204ec02385570c86157c35080d70cfa08ac06d865d015212740e186cf067e01d403b80bb0d321acc28f84c10d09070e06180d9008a1a8406b867d0456033406a81d304b60824103868d0d2610a406884ab0385074e06c80450d4202a406b85370a621c9c35a868509f2106c0e1c4af07b1035606d80d9008a19740e781d30d321a4c25980d0818704ec06c80450d4202a406b867d0456037432881c3076607c406186850416011c2ab80d50c8629aa06ac1c303e2036402286a10e0e083429980d70cfa08ac06d865d079609b406685590abe18dc12d80d503ae120426f86ce8417030c28180d701b202a40e181f1008a19f405b875c8187036406b80450cfa0374328820b0d5e030c0158b270d21030e02280d90e0e070c06b83b30d420834299813b0cfa08ac06d865d01ba194406680c28417036402287070386035c1d986a1041a14cc09d867d0456036c32e80dd0ca2033401680c381861a6425980c18d9e075c06041f18e0e035c06c80450cfa037432886a101520f1c13084e509d2142405e86850d5e14ac294802d07de2a8c3a9814d007d070e06c80450d421c1c10685330276035c33e822b01b6197406e8651015203340e184e90d0a02f4357802d073e030c4d2869909661b3a05ec4e5078e098406b80d901521c1c02286a109d21a14294852b07de10dc1e5826d017a2a8c35b84e3095626ea0e1c0d9008a1a8410685330276035c33e822b01b6197405483cb04da033428886350c7e190432185e1039e075c0e986990d9e1a4c25986850742147c2f7849d06862c7426f413b81b2011435080d70cfa08ac06d865d01ba194405483cb019a09c41df83bb05ce0bac17186c10d6a1abc21284210e0e085405e85110c8217840ea81cf03ae1a2434c86cf081a0bc425640bd81520f1c06b80d904c2139427480af8d0a113429540458152035c0228587012602bc09d80bd049a07c428e86cf068e070c38386610b9a296c31d41c38152011404980af027602f406b80d9045a1a1411486c9044e1b4c06e86550416070c35a82eb041e19a421584290dd60df412b82b58c26174c15a425781ba035c32a82eb078e098457b8233886e14ac29684bf1311083e175811b168e165a0e1c3c7079a09c4130841b089e11ac2958adf0a5904ee06e80d70152011404980d90a6e14cc35a86fb0842108c0128722815f037406b80a9008a024c32a83c701b209840ac815702ba19a436486b5084602bc2278b24815f037406b80a9008a024c32a815d0d6a03640ac8669084a1bac21186610e0e082c27685cd0c7e161405740bd81ae02a402280930416161c06680d904d20f2405e83b507720d041a18347068a1bcc37686cf0dd212c43cc86850bc214842728b15091a))) (q (q (ReplayFast.packedGroup 6 0x36404c865903ae03743268535079603341e6804706ea19d4210842b0cfe19a40ae820912de17841fd83fd0c9619cc286851f087a127c1528677051219ea023c0a9005600b404b8099009208b41cb84f10a32011406b80db01b219641a3853504da033413482610b6e190c28f849d0942127c337867b008e0f2c1e383388093036406e80d70c9a0b9c1758675084219fa023c1c508fe141c0e5402d8056035c06c80a9008e0f84225802d012a1ce4342839701ba194c1bc80450cb60d1c29a80cd0b9e00ac054802d012a035c06c804707c2112c39c8685072e0de4022865b03ae0d1c29a86d7017a035c06e8653019a0214370402d81ae0364054804707c2112c39c8685005619c41cc80dd0c9e1204022865b03ae0d1c29a80cd009201dc351802d04a60564345842508461a745a186a6805b0364066865b01ba193c06b8671073201dc3518237005a0b9c03c85e70d3901de0ae82eb005901260548047089600ac1ae835b13aa1e4a023c0a9005601dc04a80d901ba193c02386a305d60574022865b03ae0d1c04180b7010e15c42a480488107037406c864f05d605742a34047805602a403b80950732011432d83470a6a033405f8047078215d432d81d7068e268a023c02b015201dc04a80d9008e1a1c06e864f008a196c0eb853501ae0b9c17182e90d3a1a7c34d8425081e1a2c04181590d0a08dc0608078808f02a40158095017e037406c864f0732011432d81d7068e14d41e380d7019a098402382e705c61a7434f84210d4e030c27284e7015d030e04a80d901ba193c066865b073202fc02382e70d3a10843538425042a056c03c85110172160c31d40bf81b20ddc1ba86a708421a72023c15b005b00b41e0854d008d01e606e80d90c9e03341dd82e70d3a109421082150d4e1784320851080ef0114054802b0cb6075c1a380dd01ae0364329867106f201dc03c82e705d61b5c37080bd884a2744334407781ae01dc35e80dd0ca6011401580a9078e098405e82e705d61ae436b86e10a5a14ac2108b1e817b196c06b80dd0ca60364338837903ae0d1c29a83c7019a09a41e482611656190430a83c106be0e542e686d90d4e089427c80890dc2020c226898507d214b2044c3ff0a5d01de06b80dd0ca602a406c83cd04e201dc58c815902ae19a436284250dae0b9c03c80bd089e11aa03bc02b01ae0364338837901ba194c02280a90cb6075c1a38535019a01dc342839701121b5405f80c100f20b9c17582e30dae1b8436c842508422aac33486a70d8a084c2888235148501e6054802b01ae036434280c1072e19c41bc80450cb60d1c29a83cb078e09b406682690792098406d85ef0c7e173435382251526141c23e847b0aba071419c8078818309a41e484e5044a1b9205fc0d701ba194c06683fb081e02fa044c2e9165d01de01580d701b219c41bc80dd0ca60114054865b03ae0d1c29a80cd00ee02241fd80bd017f183c37040bd878e098423384070a5a15fc295408981ae037432980cd079a09c404486e108d61ae45974089819a02161758b2e80ef035c054802b0cb601141e38261076e0e541c986d90dba01dc04186e1010a14b429584bb097a07c4282408581ae037432981d7068e10dc57b8b2b0c29020e1e68271089a11aa03bc0d707261b741db83c704c20fec03b84650dc2119c203852d0976261203bc3fb01ae0e5436c835f01b219c41bc865b03ae0d1c1e3826907920984309860b0c1a2c8c31b86250daa173426a84090d4e1274112863314a62cdc2964045805602a41e5826d01ba035c06680d901b6011404a8379012e194c32f86e3010602140f284e30a7a1b541fd80770dc20d1429b852f0c262c8c2f781cf072e143c34a4085810600ac0548045012a035c04b86e306f203641e6827109020f8422587390dee1a1435383970dca085c28986350c8602141278b190a1a103421b846a810b120402280a90056025c04a80d70dc61bdc353821706f2144c31e89a90c6a190c06c83e108961ce434286e5072e020c06e8653079609b4042824d0a3e127427083fb081a01dc23286e0810b120402280a90056025c04a80d70dc61bdc353821706f2144c320863f01b20f8422587390d0a14c404180cd0bc202141188694810b035c06d865f079609b459186d50822138425b84ac810700ac0548045012a035c04b86e301b6197c06e865306f209b406680d904c21af40ea815b010612041f0844b0e721bdc34286a70a621b9410b85130e7618ec320856f0b4e178404482310db61a5424886cb031205b455681c0810702a40158045012e035c04a80dd0ca6056c37183cb04da138c03b804901ae0374329826d0796138c03b83fb01b6197c0ad81d50ab6157c2b7861308ca1b842058a1f0da901de17582e90dc2102c36a4045805602a41e5826d01ba0364042850b09c6011403b865b0c9e020c05e82eb05d21a8c205869a817b037406c864f0d0e056c05e80468107037406c864f0d0e075406b867104da0f2c27183fb016e02fc351852f0c2615cc04140bf81ba036c20580190e5902f606e80d90c9e1a1c0ad81d504da0f2c27183fb0ab6157c2b7861308ca1a8c2058a1f0d3501de13683cb0056142c27183fb00ee127405480dd01ae036406d80990c9a196405e866703aa056c05f867f0816119c00c86730e6a0d1417480c10b2a) (ReplayFast.packedGroup 6 0x96098802483c7036406e801e833f0e941b8417b8002016c31c819e8237088410c8116804b011c0bd81e300ba0f54188830b061a0c841b5874d108a0f6c42485c3043604b44fb811b0049078e422804702f6060c0f1411b82362a5c10c818d04e9078e42682bf0dce078c5378a9d06b217042e28929107e21442f9857912ca1224275809f025a094a0bdc2310dce0d6442388450e86078a038c9410601011e02380710262003c4b98230809f0b04027802281670b0c059802682630afc52c82270dcd04a60588129003d03fe15c817a80e3011c07f89f100e102fe1ea83d3017d023e27e808e817f0cac098830a811f087c112407181fe011c1ea807100ba0c3c15f822714b101c603883070dcd01c61ed805d04aa01c41ea806f061a02fc1a683a3067a0f3c02e83d507a629641b582130006001c047825d03720ebc263423d85620bb411e425984ea06e408580f884af0ea406340cb848a032a038c05d063602cc038425581b603640364253815a009a128c1471585089e1d28a99044d071603181c481ff03fc023424f951e28ea126c14701ed092e0f489f68493016c0e2c1bd02f903fe42380ff038a1d340748a21046a212c1e9841910a20f6c09689f714ce04f417c8a3a846f043400b423585a60ac44ae82ac81ff211c42280ff107908ce31489a28463213418b8846845b018c0be422b89aa1212114cae30991011e023807784520f6c52c82cb0dce0afc4fb812d14ce2a3c54b8153086628ec133807684530afc52c86e7074a089e16f82f3157107160e289488437212c20c821b10a103fe19282bf01fd08761c08389055d086e4fb812d14ce07f451d816502a507960f289a0842f28b44fd4215874e1162109c2cd05720ab2108c287041f0b1413740ff855e0ab41ac82c505fd011e023884d01fe0564422420d858a033207fc3d504fe03fc1888317108e04ec02e820c81ff213c1ed8849099e210421b80fe81530a6c05440ff87b6212414d81e30b8216f42f685f304fa1014200848501fe0b94230837b05690836037830d069a0e8c19e420b86d62a744b682b084130e041e741f78b120c020f8c00905460a4a0f6c56300f9079e0ff861683cb04d453341e387b6296442482c5140507562ff81ab03a7151449a81cb950603c209dc3110905011e023813b0049029654b8204804b046c012404793ee2964533812d08a228ea012c2bf13ee299c373812d008e009411d80a5040907161ac86e6838704a40fb418983e60d844a1417b857a0f3a0bbc1f306c225320adcabf0561011e133821b043a009615782ad008e00920acc2d314b104ee57c811b07aa04ec0fc81f504ea06dc589413b82360f5408c811702f6052c09481b704e9046e08f81410229034e06984d2812b0f9c04a411382d22a8207bc0f712fd040609e8ab2805b0d1c01640f38016158206fc47f13b5035e0938a1a81ab0d440f140d187f22b02066c3eb0521030e12483b081832ac457540bf83ce0d5a05ec063071d02be23f893081530c5c04bca270646259a04ac467082502260a38864810f0b1c09b892a810b07d409f408386520a1203cc6050b1501de1c282248093087c27d8224808f0bcc02982a9004d011617782ac805b075c26a402b878e035c06c8261015200ac01680970132011c3428077008a0ecc1db83950cee0124341820d0a2218f44d48b2501b2037406b864d086e113457b867e8093035c06c80a9008e1a14015802d0132025c03b8045072a19dc1c9867b00f2012427c83d90852045a03cc3c704c2114c25e852c809309a41e4804880ef09a41e484e51636012611283e10e71011606b80d90152011c3428045005600b404b80db013219641a380dd0c9a14d41e380cd04c201dc1258227045219bc335807900921a0c288863f0bde0bac171867f0cee113c59c852a8093011429a80a9005600b404b809901ae036c06c8659068e01dc12580470d0a089c33782290cd601e40248599049e037432683c7019a098408d8669084610a433f82330bf901e606b80d904d20f241bb837506e61a0c33a867900f21154319848b044901e61e382610a5614b425f863280ef035c06c80a9008e1a14022802b005a025c06d80990cb2075c1a380dd0c9a14d41e583c7019a0f3413080770c2a01e4334820902b201241dd837706ea1a0c33a84210cfe25bc23083fb07fa10dc339852b0a5a18cc1fa82a48093190406b80cd01b20f0428880490d0501e606c80dd01ae1934066807907820b9c1758675084a19fa03cc0d701b2020a03bc045015200ac016809701ae036c06c80990cb2075c06e864d0a6a033403c866900ee020e1bb83750d0610ac33a40778152036406b802b005a026406680450a6a025c06e864d01b619640eb80790cd2011c3428347078e09b4138826100ee1a0c02485eb1352108c214867f02ba17f430780890b7210dc1fd8667040e14ac296866d09f2037c1ec83f7022501e610481590bc101de02280a9005600b404b80d701b6036404c865903ae0d1c06e864d0a6a033410685110bc218fc0ae81590bde19fc33482e7084a19d2023c045015200ac016809701ae036c06c80990cb2075c1a380dd0c9a14d406684f1072e08b4023868306ee0834288863f0c8217bc2f082e705d6056433a867f084a19a2023c02d045a00ac1cb84f1008a02a404b80d701b6)) (q (ReplayFast.packedGroup 6 0x25ac2d1809f02ea08bc0d985ab0b52161432389c3138a0ecc27a84f30832148a261c001110a21f408387ba86ef00041bc843b020e0dda0d1c927126e24d425b89490af2167c0d18315013e17c40b944bf8002220444381070f7912ee3ab84b98246049c0718ad115ad12de18b894882570f3c07b82bb027a050c1578275070a04ac21a422392a2049c11180e68967294424c44b18a5a13fa256c3f1087912ae5098a0c875f01741d7436580ba0d9220dc00108350936000824d15e6011a250c3ab01ee0b14584449f80b222ca248c0591161123e02c88ae87270e4c262448d80b222920fbc9a1064e07da245c05b1169122619381af126e24d42b285df136a0264182446b8efa11aa242c05b079911ae567881a88cb016c4414139864e26d44d081b113fa12a405c80b7017603bc28681550c92166c09c4463934615d4325446180b623ea1e6c7870799115e02d88ce877f0d841df4455926e187437e4291862e0a420e6c0590399114e3a78acf0fd90e8618b83a088a31cbc56787a080e30c9c0388a388057081401541079562041a227c8c108da22fa226c4d9093110f61698235052a0f6411283c7079628c221dc0590f6d10e602c886e885304944d6442380b601644534421800221ec3aa82348837089414a441380b2227a208c0591141103e02c889a86fb016c465421b80b60df2033c1111332019c10d415f804a0ff2083cac914ae041c4a380f901ca057c120863904e91036511810901ca2ba407141c184860702205c0590f7d0dd61ba83fd928a0ff2204c4ff080f08fc29643ff80021d9c11a88e083c72b3c09281e281a3000401c80d087fb06ac53b853b01dd0c2610e8308879b2b3c41243c1918223e40f98a5e877f07cc2a143af80b222b21cac05d111909b61ca83e507be24620e6c0010ebe08d444d40a3813e07340b94025875e0bf41ea83d314ca009405187f281b7036c1e4826901b209b41e5831f16050ebe01283d507a629941ae4035806a022a085c0f7028604f4000810a872f04640f48174804b017401240ad815a026a1bfc80b0337299c1d789f6804b00940cd436580b222aa172c00107a60a5456a83d505a22c4216ec05911210a4602c889c84f707a44fb880484bb27dc1488a6684b327dc408421f85ca05d20e1c33705ba0a52012c3e30049031e1b782ae804b009412e409d827a0962012c365018e1fac1f0802480871b9c52c82bf06b20b1418185db0bba153c2bc8031013a010c0568020818f070c18b83db06ca0bf41e9800101461d043cf8059046a2b643fd880f058a0b2c16880b7151e031c1bf827b0dde10ec21c80330d8e1bc42a98adb0bbe0cbc18183cf06b20aec15741c385fa0f8405188108217087c0e182a1011a0e5c13a408b8002042c04543bd810201ea1ddc0db04d203641368b02877301643fd425d85fa0974051880884b3050c12c436587a608c60008280843f087c1b4836504610ede02c8894876b049457381ab076304541d7c1e913d50e8619381af0c2227ea10fc2b1043e0aba197c32f05420a4a13dc3d3000209ec2fa898f0b7a0c84522827c873f02dc1cdc991060501a641a8125152e01a408a428185aa2bf456c427b856609ec14082ae873306ac49f415b90961da40ad43978216005a1cac8d507ba23621bfc3d300020dfa1c9c4c904860eba1c7c1af0df90dfe10e8b0e82b7289416a8ad281a3289416a8aa902b603421bec0591125095e0ef84e2818b0f5406240c38186095c283437b80ba28a21bcc05910d10dde02c886a86eb017402c88a2818b095c06280c30a0d0dce03f809902e907360e685f086bf0c5c4c7434380ba0d0a1aec05d10ed0d6e14d807684bb017412e43578a8a2c2a087c0b7021d097612e819b83360f8c405434587c20f8c471434380b221b21a0c05d0ff1097612e819b00b61fdc02d825d03360d0441083df100d0d060cd829b00ee171c2ef880707ca208c19fc31715d90cf603b895315d909761ed825c856b0c9418b896700ed09761f1819b07a6203414d80590ff61fcc192833d04aa0ad44028359016e0ac4162825c867b083c17fc1ab05e7163c2d08b06856b1fac15a880485d32434431815112410b9e02c889685cb02842be85a085c725f414142df865206bc553419b80ba028a087c32900fd028e1ed82bf14b21b9c09689f714ce028c1d28aab016628ec1b8406980d2043c0a94069824a058c0b0896900d20382087c12503c60404087801f00d202c4070810504e9043e087819b1325074e0e985fe85870dbc15842c185662a14141428982f602dc14442b58002094a151c05b10e5083e19285c91296083c0bd402f82f601fc01780f0853b07cc35d419780fe15942b185c70bb60842087c10f032d0a4609a899a851325ec018428186b225220dcc1b901f5073e03d807f039e268a137c5cb0bc6084212ec001050217142e385510aca00cc313807e84ab0c944aa807684a700e41e98145141a03cc55b89d280830b6c1588001146605340538040848b0d8420c894882f70c941434159864a1504576411b848a032203bc3250509011e0a380fa804b011c0128077001e000c1e9811b02f501de012815900ed08c607f83cf05960ab2113c3d503f206041208118844b0ac415683a307060dc2110c859062e215210fc2d101fd007e00f8645004d086e00082a3002d) (ReplayFast.packedGroup 6 0xd609689f70dce0afc27e8434804f00d4045802707f20fac1f8802501a2075413888e110161f2c20c812d13ee013c12788e6804f022c01381ab01d2009401a811b01220734138837e804f009401a802701a31dd425c88b8804f022c0128027006a057c04881cd039606bc00080d1030e211c3b380b701ee04d451a859d147207a44fb880a839b0094000843c839723943c884b882bf009401a811b8ec212e41734113830603f449d408b806a0d7401a80250975014e0e58938806b00d40af802701160f5c1f883eb00a606ac17f85671296044c19389b5060a0c0408d8099127224f42ce8489124a186409cc139088612a208dc327081e0a4413d83650821044e17f894b0ace06ac074841311e2024408d8321039a044c4278137127a07a44fb8812839b23e420c83c0823701fc18280b706b22724427405386f221fc43d8879012206b41df8881039a0c84029811380020b545128afd0562296414782b706d2277c1508113155e00f608d803c839b21fc0d6887b039a0d6415882d105aa098441e887d042e24fa0e6c87f060a250c2ed81e90c3209644fd887c811700d40af8027049606ac132832701160bcc2b3894b136a0c1405b835904620abc15f87ea81170c9c0d5802505e6252c1808291130e10440e686fd01161882132c035004e057c12581ab004a0004209876d012212b41188ad911e2213c1628137016e29c4179424b90fe06b4210823100a720f409b893d03d227dc3f94035806a057c013805304960f5c1f883eb04c909ee19381af0a2a09640f48a39128616741ac861913c613fa132c2dd118222ec0d783270742062445f88c304b207a44a1835904ca0ac212cc5390231092e029803502be009c01282dd118206bc193818907b2230c23788bf062e0c042f185a304f628e2029c03502be21c201ac03500a5042e09682bf086100d60af8027021600d40f9824b049b06bc193818884970d841fc80010eda034407b884f026a02dc4ad86230d7500d6013815f02160fe4000803511f21dbc0d780d101ee214409a80b7146a167440a824b147100d60b6802702be042c1fc802500020f6423780db01ee04d412681af064e00d405b8a350b3a176c51c830103d20c5c12c403582da057c01283f907b211bc06d80f7027a050c0688abb04ea00d4227424d81ee050c09e8abb04ea00d43e9410b82da0fe41268025081e104c0d783270116178c31083010dfa0a444c384108117168c51c81e913ee0ee201ac3ab01ee042c01a4053804e057c1bc816d10fe0dd443d8053110207cc1b084190a3613dc31786030eaa1282029cabb01a2057c3aa80f7075604f40a182cb0f7209d4085805301150dd61fc824c86cb106422a433988be111a0afc15f054f0fc41fc8271804a12e457e81d684d31de425c426585a2098628a8409089508be150828e8447145424d415f80020a04013815f030f009c0b68025000212e40eb83c70796041c04e818683af12e4093826104e22822091c12315c9061e19c82a682bf000411a82d3078e0f2c5344133835a24fa095c1d708c502864428127135902760008a4680d3098413489ce80ab1f5420c87ce808704b4548402b8eee12e2013c043004e10640344027804a05b41fa804307b211d401380550122106c168802b07fd01a6012816d07ea010c1ec8475004e0154048841b05a200ac473405580020ebc3b08419046a0d92021c02702660fd40b6802500022624551823100860244256841b05960b4403480550f960cbc05083cf05760abc1ac8385085a2a3c0f8832111ce211c45c81f3035615da02ac02507fa0152034c16d07ea2a8c0128989000202743e5832f00d202861e4831f07750276048841b05a205b4015c4b900560f241b8406980020fd41978ad905a20b2c04e4067816e028202ac7750971010e013813307ea009400082e70816041c1ba402782660fd40128001004e024402183d908ea11b425682310836015409581f306c2106403483170736019c05b884a80d301a4477412b87ea00941ec84750122106c118846d02560c5c033885102be2052095c06711ed010e099802701220fd401283d908ea11b4118841b05960b44095831700aa061c05b804300ce20540f9822e80cf019c111418787ea08c401283d908ea02440b684b706b20d84015885080ab024402a837703e61eaa0afc0b7008504ae01283f507b211b424e800107660cbc095810702be10ea095c76b1022061c1e7409d81ee04ac132809c889f1cac25c87ac805712e413084b9024600aa21dc44f0ef612e21d9c7d10e6e12e21bbc09100aa1e6c3d387ab016e0c5c117c3610735009e1bb802507ea0f6423a800100b212b4117832f0766009c0e6841908210ece400841910050dde01283f507b211b423a8133000201641bb841b07660cbc21d86e7004e0d6425b889c8877009400083b907fa041c3fe43b380aa1e720e1c3f503850dde1fa8230845f1f0c20c87c0830f04b40594055857e0152099c02502660d740f18340826704cc01283f507b211d42368187045e0d840f98091004a000425681a3083210843ac84b8845f00941fa83d908ea06ce440875d097104ce1fa800108760cbc1bc802700b21fc2013ca590266013c37382bf132e009a0c3c3f5093a00941bb84c3062e12fc0c2c1f306c205dc1c3839b030e06142ee85e30af2)))) (q (q (q (ReplayFast.packedGroup 6 0x276447a4077864a01da046c02b01120c940468077835e09e4107825500ee16842e38a390aca026403f408d80d202240128adf011a0d6415882c502f61724091408d811200ac03ec27904a900ae0448aed0bb624a41ad802500d200ac57882fd00fa02e44ff8083058a0a5c046805b104223243c18ace811b2bc400083ed13b20f6423e809d01b60ab415887c7100e0e0c15c8369046e02341e7407d81122bb42ed892906b60094034802b15e202ec03e8aed0bb624a40418299020102ee0448aed0bb216f42ed8929004a01a40158af101762654543827c817700940b6809d15da176c494835b0ac60c940008297053204043e980bb046e02dc1de410180d2139408e81be817723ac3e98187109d01f64758795159e20ca015c089005604ac0448aed0bb61864492856300d200940ac833d02a20a64272805b00f902e6242845680fb061403e88b50ee2205a03ec325036226d44d084a9094e01f405d80b9088a04020c2c3cd119d04ae57685db12520d6c034802515362b7c0ac82c500b6072c464402b81122bb42ed892906b6252c03484e5004a00ac19e815105320474091c2ff054d04760ac8aed0bb618642b1832500e206bc0f784a9094e01f4220839d020304ac286402b80d2009456f82ff005622ea044c1010096016c0128088820b126c24b8183099a05c44db84a682030614034804b004a085c5788101020a0c5c08e819e820b06bc1938071060207a42ed85e30232274c2b185a3028601fc0b880b703061d4442281050fdd0476237827a82031e3446d8981020204740fe8122834704f454640b381661f6a0c2c04b004a06140d5804b004a068a0b5ca59057e1454216843502d60bc20d1c19b0e9212e4404419f91b21e2c567882c830b016c044c781051d01a6044806908720224034842300d20224208819f064a0094107858f0b42187c0d1848d030a0a6c1ad82b5067a171c24883130aca09c424f81af094e28e403e817109a2081c4d789a2830b000424783ed020e1cec0c2419f809601a40448059115101a6044805b004a01a40cf80250112016c0d941bf87a21724191828504f2263a0d1c1ab1455067e012804b0112075c02d80010346083c17f819f0b42051c1f981bf008d068e044805b004a068a0ebc3b703c601643ff41bf83420e5a097c3490991041607280e7020a04ba0a7c1bf029e03ea0e5c4b903ae258c398406980d2086a0d1c1510832068a0d9c06906f1068e034840e833f0b74034c05900d1061620681070fc5028e0ce8a2f0fbd022604480250366028c0cf805b0122022417e80250346056418b8185039606744d689b3024a1eaa0e5c2051029068e1258001058a0ac41568391075228440348851058e23ca0c2c2051075028e0cf808900b600940d9820f01460bfc46180a18efe0282051c789014623420a8c32507a2263c2e481ca81472b3c41340a1959e2072044c0890122016c0128069040a201a04fc823119a1e145674089813e106404480a10122016c012824b0545027e04f848103e60d844a48937126a0c542bd859f0145043619189e8813f022405080e903e60d8404f83170946061204fc231011302840f9819f06c2024402d802504c20a4420c808904e2092c03488f08113067c1b080a10522095414c829b12ae0b8420c8325060a17642f985dd0af206240d281a103e609840008279053a027c05d80b7059202242ea85d712e218944e2822a811303a417483ed01f603e4044810d02a21f92050c1a3033e09a41508481014221c20d1c19f06c207cc4a7805b04d20a84048802503461064151871b00d221fa0d1c1f306c2068a150c1f306c20094130832516020c142ef89370832095414d82a10e360a9e23588c0854324444e6890a84d3067c048805b004a09a415082a703e6067c1b0894f0122016c012806910fe25e404587f2854f01a443842a183e60d8401283251602010414e80b708a62102045c08b13ee1b9c1c2804884d307cc0cf83610122016c01282a1083209a458082a380d221ea150c361054212dc118c025046109a613488bc8543067c148c3610521022e096808a85230c942fd428f903e2b3c462424b800209440a383f30232092c07d409d87da0272138c46d1675093e0a28ac3049d081615f89f714ce04b411d8acb0409099631681af031109860d78b04849f274c506824b847208120cfc02500b60244034819f0dce092a0cfc05b004a0244034826105fa093c0cf426194b2092a127c02500b6024403482bb070a10d4096824b8096202210ac2a9042a0dc2034c4b9024e01a2118c75b097221f210bc773097222da0e6c4791395070e3c681c2839709e403b41c38972236a0c3c3ed01670434079404b85fa012a027c8cb08322342025c02700960fe415383f107ea02cc0c3805b009e0a8c22b837d11a206c41938364809f119423088ff009e23f20c3c05b004e012c1538025025300d440340b384e2086a027c3610165012e02d804f004e061c40384570f8e086c439812d13ee2a5c193809103d2070c46882050d7604a405b804b1085070e012803481671064539404f80b600944c4802700020f64551818704361d943e3880701220cbc09689f7152e02cc0278049040a0f3c2178267066e070c0f882f8830f009425c8af90e8d057e1d881168237119c20a40d181fa2932045c2bf0869) (ReplayFast.packedGroup 6 0x1e8c3998125152e045409e80f5003e03840588acc813b027423a80ee8203049441640ef94ca22dc12e88088127240404980b281cb050413a409d8056000c05180050139034610b88b707ca2412060c909020202ce0d5815e813b2a8c056809d01720c5c482882d076a236204ec09d11b902b63f78845076a214a051c7d70f920ed43d1408d8056000a01cc3f70016051401c81b9011902861f088be813f066c404409391aa04944144035806a049c404408991ba1e3c5678830805b07cc49a8419033620aa00ec09f005a007401589b90a7e0c940498089035e02dc0cb409f805600b429f89b907da27340918317011202e42bf873b0f5604243ea40898e561e6c08487ac8103002c129402d87f60074039802d01020f7c228846b0222083c0d780e50b422862040c27f1182099403b81bf023a0a6419e407180f60204050402d87f60074039802b005a24bc038402d803a0fec03989cd01120cfc2ec85f30bba15e42ed8563062e0fa424e83250056027c1ef8841016e01fc03d81a501020284243802d068e08ca050c18302de02b4036409f9312027c22981e30172207204fc0d11185022640c8129117d01ce19281ab041e163c2d080f101de05d40b8815503d6074408185950b2615cc2d2818b067e0ad42ed829900e501c63e283df08a1012e2b485a302e601ec0c1808100dd0076015801d13060074044807100960c9c0d78189158e027a025c327035e0fec02580b700fe158c2ed8301062e09b40cf407191b603043ee404b80960c5c03881e913a61ec4060884480970fb40598860803b022400e804b07d60f74015898701460c9c0d7818901e6028401583dd07d6261c19381af031203cc1fe80bb134e07a457387aa814704ac0ce814e8097026419381af0312012c0518489017607a412c40bb835e0c9c51c893d0b3a16842b189250c32252c09c4099905e10a446d404b835e0c9c1ee8481121211bc02585150622041200ec0890176007418b802b0131053e1ef80e701ca049408887a88257269c3e9409987d6026c001800901260c9c0d78071060207a42ed81190ac6249409a807f016e26843d740938fa604a43d4401d81760c5c0b68089038e0bf419d809102560c9c0d7807106021c340f485db0ac601fc04c80930e1e1a5c1c0831f069e1c2408b8277003a1c2a095c8db105e04a61ef81e2817700ac05d80030012048e3e887a70e6e04261ef8ace81770fec13680bb11b103ce4d387d481b724bc3e440cd923a093448f40a387ba028c46e40bb905a1f6c08889be81131604044408d81e605140a78ab481130f6c05d8089139a0fa404682d3019a036c18b87e881b70b4c04882fd05620ab4112835905660a34181829714021762046c91f062e036c046890881b7036c0f48117020320c409288dc81b706ac3c783e902ea20c42d082130b7e252c1818359055e0ac415982bd05ae09f41e7829711ba137420b81110fbd02ee1ed80890e360fa405d82fd01220b4c15682b10706119c10a40d183e60e1c05c85e30b4605d40d5884081770fa406880bb0182042406d83170fb5036e0bb81831331034606883d908ce049c08b8431085e0aec02440d183e622dc0d581750b42252c1c38317105a022c1ec408987b6022205dc09102da00ac12780bb062e02e44224089811203443cb8837159e23ca068c08901b60404068800f03e60fa41c380b90bc6168c0ba81a101f204240ad410187d2048c18b8100824707cc1c380b90bc6217c2d184aa81b707cc1b083e901b60c5c08083d9013611b4432890f020f02dc0d5821e82030fa438f891a81b707cc1c385e30b4605d40d589030172026c42b40b983e60d841cf408981120c5c05c81010056260c1f480da82030fa406d83e907b2026c236891310ce02dc1cc81370b1e1554019820d0fd1036e38f891e8173022405c80d1862e0fa401583d908da260c05dc53f0fb502e60f9841914be0c441f4816d01720c8405d846d09b2113426484c503b2070205dc317120a07c43ec40b9883227b204fc8dd01821f7a046c02b0006003c00387de81130224190824507d20f644e6808d013a07c404587aa813b1e3c06b408d811a0f6204dc00d05010226180894b07a2106404483e907b22734046c08b1029022618085e30b46049c08b81e902e6060c0734069867201a203ec29b131501a6494892505060344076402b80d2009401a8025005601f439e84b880fb00ac3f94075864606b41ab826e805701a40158025006a0ee409384b914fe1cfa039c9a303d9012e4838905064e06bc038846f0a2a0c040f485db0a0218644f1402b809600ac18b831100d2009402d809f08de04a40ce822280cb02dc09b82e2809700ac046804b00ca00940348089062e01dc0488311000209e412a8359055e01d41eb807d013626044d6819d003a12643478072813705ac409407d8dce20e203ac3d908de23d408387e680cb022403b80250112083c091404b804a01a423a83d915e20234044802b00ee0c4c18a831706220c94025807d06b20abc17682b1058a05ec2e285c70af215942cf827900ea05d403281ab151101d61ac8475012207a404c850700f612f42928527095e034c06486f480cb06940b981830be2126404d84b509b601d4152866500ca1aaa03ec07d01110236044802b00ee05b418b8069004a2b7c04683ed013a)) (q (ReplayFast.packedGroup 6 0x944d341c1826e0e644bb826a837f0cd405f41bd87aa0f4c1ed8a65101903e601283d5044e03e20a6c5c90b7e0b0413e40c5804a0f541e980a7818a05f204ec1db03c2027200dcb3115de0b6c519814d014e045400d803e837307e405a80ce836707a41ac8066835f0bb415782bb01c9014e0d6805282b306a44e982c503d205620b7c1ab035e2302088c32702dd0006000811083530ac450880a713a506961b180e4818b03140c0419983322782092c29b140a28f4142407185a601c2023c251008d016602c8124831301740c4415588f6055205ac05b016902ee17780ba82af01840ab408f870a023a0cfc4c9075a131a0cec3250b85052e23e814b0961058e0b18a9702a5065e46c80ad117d064e1d6840683171064496410187ea0cd41464033806606f41fb810081f307fc2fb80f9022d06260ca831d00dd061e1b582aa80e30fd423b833507b201c41c9818506c60c220c2c33505a20b2c1fa80e5024e0d441498001024502ae23b830e806f17dc01b80aa811321c404487f48307017c23c812482f7003c013800282bb05744f2403d865206c4043403b807a00ea0bbc9b10105050645d829b116d040606280ae81f70f9c0a040bf87aa02fa062c0c501f618e4080417387a60f5c24c40cb859e0ab201bc037019503fe06180fe82e3065457a416f816e01fe4fd807f0ad21882094c0d702521e7c0b789b9026105be007800302530174094416b8536124a0b4c29b144d05764f78286819b11f40ae40c188f202d400380c107ee06f40668181020203ea0b3c41907a104be1a8812e82bb080400bc17f002e06020adca6702162aac52c415993fe281c51c412388ee0c341858363065a039200bc1d902460462009c01700260bec152415787aa0db40ab830e817f02fc187415787aa0db4045830c82ab0dac18640a381be022c051414f93fe0ca42e3861d071d03e602f817f078a03e20a5c1fb0a0e090c0c04147848e14a20a2c471063a120a00dc2f70035040610c823b019d011e0a3811907e6011c11c81008283119c22c413f8586282c1b78203167104e64d88a2682370f9c1ed811a825300ac3e5412786aa0bbc072412593ea079c0ff85f7031a048e08b824101f104761d283c281db106453a40ad92be03b2010c021015902e601080b88117008404540938042024a058c021016101c601080708227008410540ff804203fa088c02104690216010808481af008406b4109804204fa082c02115ad040e010816681ef008407b410180422a2a07cc02104c503be01089de81cb00841e740cf804209d205fc02107a60a541d28ad5061602fc104401b803605a201ac403080a0bac0ae89c68043039401082bf019e1d04077872907c62ac43a380350e8902461f48afe809301242174035835600d2010c02101de1d043948747024e039455887450356024207ac3db039903be0c9874081cf146c38840e595f21cf2071c05d004d0376012800281b31644078402181ba036401040e18b8e18744fd40d38c0e1672068c9fb0c3a24da067c12d024e1d02066c3f7037a031607c816101f5030e1a683530615030623c824881770d2c49140b986920e2c1e740b5836e06340be406d80da01bc1c680b481630e041d383ce815b052c07240a388fe018c186408b843a022a04fc37107060ab204ec47f0459026623c8978812b0f9c03b409387ae0abc186830f0712022e1a4823c80ef0f7453c4073812606ac039820f05e501ce0158003035601cc004809e80e7066c3cf407185ca2b12025c3d50115011e1f98046806711dc0e2402d87b6025200fc3f51545007600f8325005600b400e829b06b60cf415a82550b8e0c4c03b83590aca167c1b981a51372012c1ad85c70aca17142a885c10bda0a6c01582b100060b1400380330f3610a43da404b803e00b400e829b056a0cf4189807704aa0d641ad83250b8e15942cf8373034a00ac4dc835b0b8e15942e285510b8217b414d802b0562000c162800700661eb200ec02b005a26e4025801f064a007400180070f4a1ecc57380b7085207a43f08071067d012e016801d005614fc3e6402d803e0c94016804b05360d6c19e8255056a171c03b83590aca167c1b981a503560d6c2e385650b8a15442e085ed06260a6c01582fd00060ac4162803300e6001404c4033864a02dc144803300f6055c069899f05d6100204cc45307ca0882039c45107ca1f62038c5db0bba178c2b185790b4601fc03881728097007c039801d0eee035c016c01f064a00ac046802d05360d6c19e82550b8a171c2e5831106260d642a885650b3e0ac406782c506e606940d581a90ec61f140028841016e0a2401981cf0096055c2b981eb04b500b600f801d00e622ea00fc01f0056260c01640938356049c048c3e3006b039c08980e2805b007c0158003005a00d4044c3e303c500d6004872901ad00b600180090f8a09743cf401f803a02440b6802b05fa000c00f80a3000a02b4016833b038e00d404980990356074c0af808907a60f5c0e1832701761b440f480c28133241c1d080d0811302241d088db024a20ba044c0890c020402044c2fd0676024446d88d9064e261c06286d0806b00b4015801f0006028c00280ad01820d840f980b904c20c5c04c80cc805b00ac00f809d07a60fbc10b81ab005a057c01a8088803f000c4dc80070f92) (ReplayFast.packedGroup 6 0x210c14d806510e5006602e8011925e1f1a002c9c1000a004444c88e910920b1c09b80dd10f1004600887cf1096226c14d887b010623c440780450102018c23f801880230a6c04080110046013201ec85111f200f4440404d909e05dc41e401180220134022c0c9054a024c02240ef90a222840328880809b008c031847f0fd6006605d80a30286013408f836700310196163806481bb02ec05181e906b2256a011c2c702d5006600c80ff0045001600287cd014f018c23f896507a205ac49485bf058a29540924085810a033c052c11f0229028605080a5000a1f12052c8b51382023445c40a1917a22dc42082c7116e05ac45d407d87c6028201dc18f02f9003e007800d05aa27e401d4071952a051c07d403b855a272452c82b706ce01ac01d832b045d015e08a811704760374052400f81ae015c031807d001e01c4427400f80ae01f413f8191001e04fc4288031817600c4051400f80ae01f407780a7000202ec051800f03d20d642a18856814f003c42d409d934e1eb203ec09d027e015c000806301ee04ac1fa833512ea01f405340f780ae027403180f705fa06fa07bc13f01e600040aa8008813b015c03181bc80fb01f41f58063066a25d405e8363013a040452781c281c30db405140a786ce0382018c1e906b2150a007c00f08fe0fe403180a7036a02ec01880f681df015c0318ac502760a2c0a5818680af000407788cb01de210c07789f100ae234445a887300ba01c40aa88ce83870a7c03540ef93e2015c077805d0013000c00487ce81df070c420885101de20f20e1c1c303a2017409b80b903ae21a41b6897510fe06b407641d783e624f40d6807110fd074602e81bd837a000a0e1c05d01e503be20c81d480e30fd419a847712ea01c41858367055a0a3452780ee82ab06c407640b9835603b202bc05d08f60dac0aa8ac512ea0cc402b80b902960b2c15541bf8f7200241ae8002837b003c00487c4820b06c44d08105147d038605e847f016a051418c84e3045203820dcc47f07c205c40ca84b2813b000404e414383ea06e209dc001027500c60a18030823b0e8c08e408180c602020b8c05b02e102d623c80b48377033440341a7934e1f2a0d2c2c502d5058602e892e80a715142d18052816f02dc16f4069858e04dc034413f827a054c0b0880a805f0c940d5826f05e615a42a285c9005d031e1b780c70406282c53f842b027e091c281419f835a074a0c9c01d10e905860a9816100e61fca0c8c8450002212a0c2c8090002203a0c0c94b0b920c8c108417f925e1e7a0b0c1530162201a0afc05b125d043e0d8810e82a71b9c15f8a5913ee299c09684fd01a9052e56283310656014209ec05d022504ee5368025158a0cc41b5897502aa052c05c84270596061a097c3210275048e09b89e480d3180c0344105826a03f459a802d0a3213342524103810a07e40e840f98056269a075c47f1375039602e853e81570c8c068408b88ee0c3404580aa81c3131412b84ca81ab10d406a843281bb099c0a940d988ee048c1b3830c81ab0f6c55540c9869e0d2c05e40c5855a0abc166806a817f0c6403540bb88fe018c00b40b180b6033204ec3f508ee06141c9409385ea0a92043c51b007d020623f808080f7018403d4081802e02740fa81f90206041203fcadd0a51015e282819309fd00ee01d80571496097c51b407d87d6285203dc36d0125000600082d30006002452c80d70f3d01ae1b381a480a30aec15b80e4807f06c44d08a2d095100d618b8810806304f40fa80ce80270f541e98a650026202c018803510120c943f9403587a60f545328025006500c61e983d514ca009401888090067269c3cf403183b20f4c1ea8a650026202c18b807d0379004e1e983d514ca004c40280311026057c40387f303b206f4012808101f21fac3fd80b70f3e001c06281a100fe0c8419480bf101100c60af88070066001c3cf401387a60f5453287f307a60f5453281d9037a004c409879f038600560d8832901c2283a009c15f07a60f545328807037a00940df88090536004c185830d06420d6450785c50af200543f583d5004a0c2c1998123056e032a00ac3d307aa299400a81e900ce076a00ac3d5016a0c841e98a65004a05fc0c08191034206ec26080d9010e033c09a81d7101d004e1e983d514ca06fc404815f100e06f41ed802506221e7c058818102fa04bc10c806b01aa1324263819f06420c1c11f8a0f0b8216f405a831b140a033c07282b300a2004c3f58031058a0aaa009c0051356004c00a80c902c202ec01f4031837a283c2e385650b8a15442e085ed0536057c40381db016e09ac553807b006203ac0d3803481630f4c1ea8a65037e20243cf81bd0536057c40381a101ba0c640588959026a2a3456181b9023102c61e983d514ca00143f582c5150a0b1c20e880f133a028c15b80b083b703e43fd41bf837e00243cf41d987c20f541e98a651021075e234845a83a307d40e7ca8d019d072e0108a8c82bf072c0de83d307aa29941f08025102220143cf80dd0012001440487eb0fe60a6c0d582b51016057c20f81cd06420c2c18881cf01e205342c741cf87a604d409b8119101e07a422e8175058a27ca0e6c1ab0536036450781350b8e285c08c41cb804a07120e1c1c31011071629f81288107020c0d88aa5021d06fe01281be8387))) (q (q (ReplayFast.packedGroup 6 0x14015827f007204c440540198056231c472801911ce21dc03780a4803300ac03c88c6800b006401a80cd11ce10640b6827f0046020407a80048047006443b8035019a239c13f88e506760ca40c580350032033447380230652146c16282c7055a0ac4423809f13720e9c45c803f026a10fc08a84250e41008e194851b00b217dc1eb813502ba00fc16388b902f2211a00cc0350032008c0b6827f01ea00440608128806303d400840238052033413f8093083200f40364019806a00640668851083205b413f8031109e11e40c18017107e07e40fa8361096e213401189cd019e068c0084031819a214420c832306be2134239801700b207a441f83610219006613f803502da26e400880f5006a26e4066804f05b200640af805480330b140668037006223e443f8019113d00c6066827f02da0044191827306be0c44018847300ee005c0fc819502e205cc0ef81c8806f016401b847306b212dc018404f94b205fa018c87d11ea23dc01888be806b00d40278069027e22e4040c53f0f9501e6063813f00f101a6463884711ce1f2c0018877000e0262027c04f02a604fc3cf853f1009013e01a8069009e210c163863110e501a601a827f00d201cc0a8841900db230c098881480d300d403680a1014e20f4438808112ca074c16381370642180c0d0816b089221e428c83e900d20f5426540a788322202050c53f0f71023e09682bf14ce058c55c4035806a231c047813f018e22e401c807980f221da047c03511ce1064463887700de023c472406f90ee0ca40ac838f00de22e201ac27f01520c9401a80a1119e00e445a8011027e2734027835f119902860c080ab02ce234201ac0a9064a007403980350072224406388c30832170c1af80a6806b02a400e827f06760284063803502b2227a050c0a102b206a447c82c5083218c2055c153037502a649787b88103170c1af8080814f22ec4e688be806306c40c0861f0061029642382c7029d02860b681c702de0c9413785450b4605d40f48119026a052407885171182039c4614099817222e204bc13f1171023e01c808383aa22e2040c87d139a21e203cc8e51172225c0ac8847058e02da037c0530c4101b643f88810302059a032c13f15e222e201dc02b06b900560998079002900d6434889300e62242018c3230df9005616381228023004400a88c5116e04fc46e841911ae00c4469802b006a225401d808311b500ee46a803b11b20f840ad8808807700ac3e4892f10ea21140d88110806b00c4469818300b217dc46d8473026a236418b81f710e900560088015006a0f840ad8806806b201c010c03b13ed005600a803507c2056c239805900b605c40ca8495131a07d401081dd00d900d600a8031006a0f5401280170076004a01ac09902b62034405829b006a025c4094031817607d40518367006207e4010804588fe018c0618319031a01ba010c021039d00c602880c4802b005445a88bd0832230c24580cc802b04fc027801507c2056c40784191029005609f803101020054047818300ca239c47980450fa9019620c88e111360a6c1b08064811f023c20c88e7015223e2047c8f101522382018c8e9083223b200ac13f014602ec070847f011e00540508419016a040c01840a182862a34090816508660afc4074015827e0204050841911f2005444040a191e2005443d408191de106447b4011800a004446288b70102234c05080a5096e2ccc46c40a5827e23741b0818311290286462808111a6236c01589370bbe0284188831711b212540b882390f9206640e440a1948221d2040c0630102202410982bf01b20c64062408180c611fc040831d0372030c0c4408191aa22dc46d88d910ea06c406888090642084c06f80bf01790046002801101020544439408180220204012809901270f440a8818110fd020604180810126054443c409387a217240b44083816a11e400b81f50396050a040c8eb033a21fa01dca59057e299c373812d011e0352011c1b70075004600888c700ba23242e1832107a20a6c0a6814506220c2c02588068023004446f80231092019e0af801a8047038444c83d10afa02ec05181e906b2019c43c4011814e05ac1628a591015001600280a10022008c46a813f11da226414888788047001401188c5033a21ca011c0110142001401188d7027e23cc44d829110f5019612a887a804700440508005004604fc46e889506c21f2401584b7124e23642bc8473002e24bc0f4887500ce2112011c02302be05ac026c2c5058e29643f54045827e00ac4978031853603ba011c16b058a29643cf401986c2255a008c0a1000a006446288cb119200ac0b582c70022210a00cc13f0032235447488ed030623ac2fb8323026a0574163884902be1f3200cc01911ae060c478805908e623bc50e80aa803300642ff85450306236c2fb8135134221d200cc0190306057c14d81390fa500660c1816b058e0a6c0264005800a00641b680e1118a23240d282b08033234c46388df11c20064011884680331f2c02f892e800b028400288c511ae234c44a8019108a04fc46e8875124e03b42bc81a1015e06cc051401988fe235c00c88db101202ec0fa80b5028604240524019827e00c446e40058142001446f88e1112e0a6c00c884700ca21da00cc7cb02be231a002c0a1000a232446588930032) (ReplayFast.packedGroup 6 0x35c0068001002a000a006c013017607a40518359001200bc0b680d701d2003c000801111ba007400685430122236a009c0d7001e231400480d705fa004c00b401d81ae019c4624007800e007a00dc007125d002601880d700020054004801a8033001c010400b800e269a004c0071266009a003c02b00ba002c0048013000d002606b80088017016c06b88c6800f006402d80070056002c07183948017222c0078888800f002c044802b004a001c0948a7d0681002e015837b0056035c09f800b0b46007402e888e803b035c01281f31272000c43b8afb10fd002e00585fe8037000c45b401383aa002e06b80010016004c00d802d001624bc071800c803700b4005801b0052058400e402d8832002c00d802d006624bc0b0802b122d00ce016800b083200cc071892e8067000c46e400b805a002a00dc02d02be002e00d8054800b002c002402d805a00c606b8006805b00b4017c0d7027d00b606b81531009009e06b80008047035c00a80008043035c4978000803f036c000401d922a2174015892e803300ac1a140158036004e020892e800b003c002400d8006235a004c007117100060008009108e003c4228003002611c44dd80230fd50026009800d0002000c003884104fe002442180751666213a009c00100421faa006c001108a00ac04e40018026000400c88d3001a00540d3400d91a6016c0d340018002001c00c88b7005606f2000c001005a0064003813f11ba007446b800d118a02e443a400d801a05c200ec009118a01cc43a400982da009a000c13f005a0004004802f026e0074018801f005900c620c803100e6067c43f403190e6233c1938086803b0074468402f806a232a004c05b02e2068407980ed001100b60108019101200ac019401d80e6220200cc013000e006400e88b9000609fc0168027118d00b62408003068a1c6c47281ad06fd009e04a8010803b007400c8481000e000c013807d005a008a013c0071009007600c8007004e09fc00e801100060f9c1ee8077100e00b6233810a804f000c1f78aa30031007603a802f10fd006600980070032025c00c8007004e00ac06380cd112222d400e8870804f04fc00cc0130032008440540198042001c4028019005e1fca00cc01904fe001c010801101ea201a00cc00704fe0044001800700260084021813500320b1401380fd005a230447280ad064a21fa016c27f0026001c40583231492171c2ef861b032d009e16b846707b600b408d8355024e014457081ae80330ac403883a701f5004e00782fd000e004c45b813f11ba009c46d8031112a00640f9803711ae2a040d58016806f003c0188895027e23740f9847705fa25e4012808b06b2041c00b4019801e004c00380270032236a013c00f116e04fc46e8027035a00dc07688d6806f10dc0d6819b0309009e00788b7027e2374462801108fe028c05d835903d226ec2a188d6802704f4009401981220042009c01908ee000c4bc8b330042004a00cc0030032009c1f389bb157a00f2013c0231025006601b8019000600fc2388027035a00ec01c8043026a03c42c6859f0c3a1fcc0d68329147212a427788148077006401d8027807e11c401380070006003c0088039100d010e54a8b3505ae01fa01fc019000e000c00789bb002200ee01187f3065207344064037806e11c40038019004e00ec01ec04b102500ee001800f007600f40d6896513ce24a449280fd01e2046c09a82970d862a5201ec00312ca249430c810510e500ee0cf80108073119c1ea89f7025a010c02440378006001c00c8027006e0f9c1ec8039119e074c0b7887e807325942b185ff00a6055c449810f10e500de0078011033e0f44475829b0b8604bc0a6402782da001c007801101d6000a00cc0070006003c46188c1004e22d401b84710d5226ec03d8141112221c40f98018806f001c0108804804f000c23f816d001e26ec008401790ee003c43a40078252001c4b080170251006619480d31471005e00b8003000e011a00bc017004e001c4d54017802e225401388c501ca0062013c7c9002f005c00788c701f2005c3e3402382b60f8401040198326234a00bc00f02f5005601388c6801b0684076400b83fe017c00b83d70135001600682d51392047404f4003802a002c001808f101d000e00a80050006018c00c4015800a000c03180cd00160014001816d04fe0054008800b000a000c23f80a3017601641ac81e9004602440028003017607a405183590016150c04788128047214444088c311420b1c09b895a802b018c29f81310f3d002e002800300c624bc05180bb03f207d43cf803700d6011404240038006232c00287cf00ba14fc40780231179000e002805d000a044c002805d000600140e2800b0072201a005c005000607140058419009a05ac00a8039807204b402b403986da1b9a00ac0050fd6201440680150122204a005c85111860b1c01e8881006207044504003800a0174001892f00161ee43e387c500aa075201bc2b9019500c6030836d0115008e09680b310f5001600288e1005609fc01b816d004623c400c80308047001401188bd11c20c8c1378545101e079443d4037800a232c4708023117a00d6039887a8047001401180070f9d008e002808d11c1006629f87ce800b001402d80050056231c012801900ca239c20c803b0106)) (q (ReplayFast.packedGroup 1 0x6406b80010162035c00a80050006001a004c0090046035c001800b0f8d002606b80010036003400480d70f9601cc3dc400b8016001e06b8006801b) (ReplayFast.packedGroup 0 0x12)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17926 : (runProg 6 (evenMask 217) (s17926,get4 s17926 0) p17926).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h2 h3 h9 h34 h37 h50 h51 h57 h69 h74 h75 h85 h101 h117 h118
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u4 := (R u34 (R u2 (R u1 Z39 1) 2) 34)
  have u6 := (R u34 (R u2 (R u1 Z42 1) 2) 34)
  have u10 := (R u34 (R u2 (R u1 Z44 1) 2) 34)
  have u18 := (R u34 (R u2 (R u1 Z45 1) 2) 34)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u98 := (R u34 Z1712 34)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s17926 := ⟨⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z6942 u6 6),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1510 85),(R (R Z2649 u50 50) u51 51),Z3793⟩,⟨⟨Z565,(R (R Z7319 u18 18) u75 75),Z565,Z565⟩,(R (R Z1787 u3 3) u33 33),Z2946,Z5070⟩,⟨⟨(R Z1014 u4 4),Z7599,(R Z1014 u4 4),(R Z1014 u4 4)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z3153 u117 117),Z5459⟩,⟨(R Z1306 u81 81),(R u112 Z2375 112),Z3454,Z6498⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z6986 u6 6),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u96 Z1556 96),(R u118 Z2774 118),Z3857⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R Z7410 u18 18),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,Z1853,Z3006,Z5143⟩,⟨⟨(R u118 (R u85 Z1125 85) 118),Z7837,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,Z2189,Z3235,Z5859⟩,⟨Z1360,(R u48 Z2411 48),Z3560,(R (R Z6718 u4 4) u6 6)⟩⟩,⟨⟨⟨(R Z352 u69 69),(R Z7082 u18 18),(R Z352 u69 69),(R Z352 u69 69)⟩,(R u96 Z1603 96),Z2801,Z3879⟩,⟨⟨Z740,(R Z7499 u18 18),Z740,Z740⟩,(R u118 Z1966 118),Z3044,Z5211⟩,⟨(R u85 Z1178 85),(R u48 Z2249 48),Z3320,(R (R Z6046 u6 6) u18 18)⟩,⟨(R Z1407 u75 75),(R u48 Z2471 48),Z3642,(R Z6789 u4 4)⟩⟩,⟨⟨⟨(R u65 Z450 65),Z7142,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u96 Z1646 96),(R Z2864 u54 54),Z4932⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R Z7548 u18 18),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,(R u48 Z2035 48),Z3103,Z5264⟩,⟨(R u96 Z1232 96),Z2314,Z3399,Z6322⟩,⟨(R u96 Z1450 96),(R u118 (R u113 Z2553 113) 118),Z3704,(R Z6871 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),(R (R Z6950 u6 6) u18 18),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u32 Z1521 32),Z2664,Z3826⟩,⟨⟨(R (R Z591 u4 4) u10 10),(R Z7344 u75 75),(R (R Z591 u4 4) u10 10),(R (R Z591 u4 4) u10 10)⟩,Z1796,(R (R Z2971 u50 50) u57 57),Z5083⟩,⟨⟨Z1019,Z7604,Z1019,Z1019⟩,(R Z2130 u97 97),Z3164,Z5666⟩,⟨(R Z1330 u10 10),(R u112 Z2385 112),Z3500,Z6530⟩⟩,⟨⟨⟨Z300,(R Z7003 u6 6),Z300,Z300⟩,(R u32 Z1574 32),(R u118 Z2778 118),Z3863⟩,⟨⟨(R Z668 u69 69),Z7460,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u101 Z1899 101),(R (R Z3025 u51 51) u57 57),Z5147⟩,⟨(R u85 Z1129 85),Z2209,Z3259,(R (R Z5954 u4 4) u6 6)⟩,⟨Z1372,(R u112 Z2431 112),Z3575,(R (R Z6729 u4 4) u6 6)⟩⟩,⟨⟨⟨(R (R Z379 u4 4) u6 6),(R Z7089 u18 18),(R (R Z379 u4 4) u6 6),(R (R Z379 u4 4) u6 6)⟩,(R u96 Z1608 96),(R Z2813 u51 51),Z3884⟩,⟨⟨(R Z773 u75 75),(R Z7516 u18 18),(R Z773 u75 75),(R Z773 u75 75)⟩,(R Z2001 u37 37),Z3049,Z5230⟩,⟨(R u85 Z1188 85),(R u112 Z2269 112),Z3335,(R Z6066 u6 6)⟩,⟨(R Z1411 u75 75),(R u112 Z2480 112),Z3649,(R (R Z6797 u4 4) u18 18)⟩⟩,⟨⟨⟨(R u74 Z491 74),(R (R Z7293 u18 18) u75 75),(R u74 Z491 74),(R u74 Z491 74)⟩,(R u96 Z1650 96),(R u118 Z2870 118),Z5058⟩,⟨⟨Z936,(R Z7553 u18 18),Z936,Z936⟩,(R u48 Z2048 48),Z3109,Z5272⟩,⟨(R u96 Z1241 96),(R u101 Z2335 101),Z3430,(R Z6386 u18 18)⟩,⟨Z1466,(R u113 Z2603 113),Z3759,(R Z6882 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R Z139 u75 75),(R (R Z6956 u6 6) u18 18),(R Z139 u75 75),(R Z139 u75 75)⟩,(R u32 Z1532 32),Z2674,Z3830⟩,⟨⟨Z618,(R Z7398 u18 18),Z618,Z618⟩,(R Z1814 u97 97),Z2988,Z5110⟩,⟨⟨Z1031,Z7628,Z1031,Z1031⟩,Z2136,(R Z3182 u54 54),Z5697⟩,⟨(R u74 Z1339 74),(R u112 Z2389 112),Z3506,Z6646⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),(R Z7008 u6 6),(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,(R u32 Z1579 32),(R u118 (R Z2783 u117 117) 118),Z3868⟩,⟨⟨(R u74 Z714 74),Z7487,(R u74 Z714 74),(R u74 Z714 74)⟩,(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),Z3031,Z5173⟩,⟨Z1138,Z2226,(R u48 (R u32 Z3274 32) 48),(R Z5986 u4 4)⟩,⟨Z1380,(R u112 Z2437 112),Z3615,(R Z6739 u4 4)⟩⟩,⟨⟨⟨Z398,(R Z7094 u18 18),Z398,Z398⟩,(R u32 Z1632 32),Z2823,Z4763⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z7521 u18 18),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R u101 Z2014 101),Z3061,Z5252⟩,⟨Z1193,(R u112 Z2280 112),Z3385,Z6134⟩,⟨(R u32 Z1424 32),(R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u57 57),Z3675,(R (R Z6803 u4 4) u18 18)⟩⟩,⟨⟨⟨(R u74 (R Z510 u66 66) 74),(R (R Z7307 u18 18) u75 75),(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,(R u96 Z1655 96),(R u113 Z2927 113),Z5062⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z7562 u18 18),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,(R u112 Z2064 112),Z3121,Z5297⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z2344,Z3436,Z6406⟩,⟨Z1482,(R u113 Z2613 113),Z3763,(R (R Z6917 u6 6) u75 75)⟩⟩⟩,⟨⟨⟨⟨(R Z193 u66 66),(R Z6968 u6 6),(R Z193 u66 66),(R Z193 u66 66)⟩,(R u96 Z1546 96),(R u49 Z2692 49),Z3852⟩,⟨⟨Z634,(R Z7405 u18 18),Z634,Z634⟩,(R u34 Z1820 34),Z2996,Z5133⟩,⟨⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z7784,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,(R u74 Z2166 74),Z3211,Z5743⟩,⟨(R u74 Z1349 74),(R u48 Z2405 48),Z3534,Z6710⟩⟩,⟨⟨⟨(R Z347 u69 69),(R Z7034 u6 6),(R Z347 u69 69),(R Z347 u69 69)⟩,(R u96 Z1599 96),Z2789,Z3875⟩,⟨⟨Z736,(R Z7494 u18 18),Z736,Z736⟩,(R u101 Z1954 101),Z3035,Z5185⟩,⟨(R Z1172 u21 21),(R Z2238 u75 75),(R u112 (R u96 Z3300 96) 112),(R Z6022 u4 4)⟩,⟨Z1395,(R u48 Z2461 48),Z3619,(R (R (R Z6765 u4 4) u18 18) u75 75)⟩⟩,⟨⟨⟨(R u74 (R u65 Z437 65) 74),Z7104,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,(R u32 Z1640 32),(R Z2834 u117 117),Z4904⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7536 u18 18),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R u101 Z2018 101),Z3080,Z5260⟩,⟨(R u32 Z1215 32),Z2295,Z3393,(R Z6278 u75 75)⟩,⟨(R u96 Z1440 96),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),Z3697,(R Z6815 u4 4)⟩⟩,⟨⟨⟨Z522,(R (R Z7314 u18 18) u75 75),Z522,Z522⟩,(R u34 (R u2 Z1727 2) 34),(R u113 Z2934 113),Z5066⟩,⟨⟨(R Z986 u81 81),(R Z7566 u18 18),(R Z986 u81 81),(R Z986 u81 81)⟩,(R u112 Z2073 112),Z3132,Z5304⟩,⟨Z1292,(R u48 Z2352 48),Z3445,Z6434⟩,⟨(R u85 Z1503 85),(R u113 Z2617 113),Z3769,(R (R Z6925 u6 6) u75 75)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),(R Z6945 u6 6),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81) u97 97)⟩,(R u85 Z1512 85),(R (R Z2651 u50 50) u51 51),Z3820⟩,⟨⟨(R (R Z586 u4 4) u10 10),(R Z7321 u75 75),(R (R Z586 u4 4) u10 10),(R (R Z586 u4 4) u10 10)⟩,(R (R (R Z1788 u3 3) u33 33) u51 51),Z2959,Z5071⟩,⟨⟨(R (R Z1015 u4 4) u18 18),Z7601,(R (R Z1015 u4 4) u18 18),(R (R Z1015 u4 4) u18 18)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z3155 u117 117),Z5537⟩,⟨Z1307,(R u112 Z2376 112),Z3455,Z6510⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z6989 u6 6),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u96 Z1558 96),(R u118 Z2775 118),Z3859⟩,⟨⟨Z650,Z7416,Z650,Z650⟩,Z1854,Z3018,Z5144⟩,⟨(R u85 Z1126 85),Z2203,Z3236,(R Z5879 u6 6)⟩,⟨Z1362,(R u112 Z2428 112),Z3561,(R (R Z6722 u4 4) u6 6)⟩⟩,⟨⟨⟨Z353,(R Z7084 u18 18),Z353,Z353⟩,(R u96 Z1605 96),Z2802,Z3880⟩,⟨⟨Z749,(R Z7500 u18 18),Z749,Z749⟩,(R u118 Z1970 118),Z3045,Z5217⟩,⟨(R u85 Z1185 85),(R u48 Z2255 48),Z3322,(R (R Z6048 u6 6) u18 18)⟩,⟨Z1408,(R u112 Z2473 112),Z3644,(R Z6792 u4 4)⟩⟩,⟨⟨⟨(R u65 Z452 65),Z7160,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u96 Z1647 96),Z2865,Z5007⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R Z7549 u18 18),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,(R u48 Z2039 48),Z3104,Z5265⟩,⟨(R u96 Z1235 96),(R u101 Z2326 101),Z3424,(R Z6351 u18 18)⟩,⟨(R u96 Z1452 96),(R u118 (R u113 Z2555 113) 118),Z3706,(R Z6873 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),(R (R Z6952 u6 6) u18 18),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1522 32),Z2671,Z3827⟩,⟨⟨(R u74 Z605 74),(R Z7346 u75 75),(R u74 Z605 74),(R u74 Z605 74)⟩,Z1808,Z2978,Z5091⟩,⟨⟨Z1023,Z7619,Z1023,Z1023⟩,(R Z2133 u97 97),(R Z3179 u54 54),Z5674⟩,⟨(R (R Z1333 u10 10) u18 18),(R u112 Z2386 112),Z3501,Z6590⟩⟩,⟨⟨⟨Z308,(R Z7005 u6 6),Z308,Z308⟩,(R u32 Z1575 32),(R u118 Z2780 118),Z3864⟩,⟨⟨(R Z670 u69 69),Z7470,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u101 (R (R Z1919 u69 69) u97 97) 101),Z3026,Z5151⟩,⟨(R u118 (R u85 Z1130 85) 118),Z2217,Z3260,(R Z5958 u4 4)⟩,⟨Z1374,(R u112 Z2432 112),Z3578,(R (R Z6730 u4 4) u6 6)⟩⟩,⟨⟨⟨Z380,(R Z7091 u18 18),Z380,Z380⟩,(R u32 Z1627 32),Z2819,Z3886⟩,⟨⟨(R Z775 u75 75),(R Z7518 u18 18),(R Z775 u75 75),(R Z775 u75 75)⟩,(R u101 Z2004 101),Z3051,Z5236⟩,⟨(R u85 Z1189 85),(R u112 Z2273 112),Z3337,(R Z6090 u6 6)⟩,⟨(R Z1412 u75 75),(R u112 Z2483 112),Z3651,(R (R Z6799 u4 4) u18 18)⟩⟩,⟨⟨⟨(R u74 Z501 74),(R Z7294 u75 75),(R u74 Z501 74),(R u74 Z501 74)⟩,(R u96 Z1651 96),Z2891,Z5059⟩,⟨⟨Z941,(R Z7555 u18 18),Z941,Z941⟩,(R u48 Z2050 48),Z3114,Z5280⟩,⟨(R u96 Z1242 96),(R u101 Z2338 101),Z3432,(R Z6390 u18 18)⟩,⟨Z1472,(R u113 Z2604 113),Z3760,(R (R Z6887 u6 6) u18 18)⟩⟩⟩,⟨⟨⟨⟨(R Z188 u66 66),(R (R Z6957 u6 6) u18 18),(R Z188 u66 66),(R Z188 u66 66)⟩,(R u32 Z1533 32),Z2676,Z3831⟩,⟨⟨Z621,(R Z7400 u18 18),Z621,Z621⟩,(R Z1815 u97 97),Z2989,Z5122⟩,⟨⟨Z1037,Z7631,Z1037,Z1037⟩,(R u34 Z2138 34),(R Z3184 u54 54),Z5720⟩,⟨(R u74 Z1341 74),(R u48 Z2402 48),Z3509,Z6650⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),(R Z7025 u6 6),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,(R u32 Z1580 32),(R u118 (R Z2784 u117 117) 118),Z3869⟩,⟨⟨(R u74 Z715 74),Z7488,(R u74 Z715 74),(R u74 Z715 74)⟩,Z1924,Z3032,Z5178⟩,⟨(R u118 Z1140 118),Z2227,(R u48 (R u32 Z3280 32) 48),(R Z5994 u4 4)⟩,⟨Z1385,(R u48 Z2456 48),Z3616,(R Z6742 u4 4)⟩⟩,⟨⟨⟨Z403,Z7098,Z403,Z403⟩,(R u32 Z1633 32),Z2830,Z4773⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7532 u18 18),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u101 Z2015 101),Z3075,Z5253⟩,⟨Z1199,(R u112 Z2281 112),Z3386,Z6158⟩,⟨(R u32 Z1425 32),(R u113 Z2506 113),Z3677,(R (R Z6804 u4 4) u18 18)⟩⟩,⟨⟨⟨(R u74 (R Z511 u66 66) 74),(R (R Z7309 u18 18) u75 75),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,(R u96 Z1656 96),(R u113 Z2928 113),Z5063⟩,⟨⟨Z967,(R Z7563 u18 18),Z967,Z967⟩,(R u112 Z2065 112),(R Z3128 u57 57),Z5298⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R u48 Z2349 48),Z3437,Z6414⟩,⟨Z1485,(R u113 Z2614 113),Z3764,(R (R (R Z6918 u6 6) u18 18) u75 75)⟩⟩⟩,⟨⟨⟨⟨Z289,(R Z6969 u6 6),Z289,Z289⟩,(R u96 Z1547 96),(R u118 Z2771 118),Z3854⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R Z7407 u18 18),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,(R u34 Z1821 34),Z2997,Z5138⟩,⟨⟨(R (R (R Z1119 u6 6) u21 21) u54 54),Z7791,(R (R (R Z1119 u6 6) u21 21) u54 54),(R (R (R Z1119 u6 6) u21 21) u54 54)⟩,(R u74 Z2169 74),Z3222,Z5744⟩,⟨(R u74 Z1350 74),(R u48 Z2407 48),Z3540,(R (R Z6713 u4 4) u6 6)⟩⟩,⟨⟨⟨(R Z348 u69 69),(R Z7035 u6 6),(R Z348 u69 69),(R Z348 u69 69)⟩,(R u96 Z1600 96),Z2791,Z3876⟩,⟨⟨Z737,(R Z7495 u18 18),Z737,Z737⟩,(R u118 (R u101 Z1958 101) 118),Z3037,Z5186⟩,⟨Z1173,(R Z2239 u75 75),(R u112 (R u96 Z3306 96) 112),(R Z6026 u4 4)⟩,⟨Z1399,(R u48 Z2462 48),Z3620,(R (R Z6776 u4 4) u75 75)⟩⟩,⟨⟨⟨(R u74 (R u65 Z440 65) 74),Z7106,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,(R u32 Z1642 32),(R Z2835 u117 117),Z4910⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z7537 u18 18),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R u101 Z2019 101),Z3081,Z5261⟩,⟨(R u32 Z1218 32),Z2302,Z3394,(R Z6282 u75 75)⟩,⟨(R u96 Z1444 96),(R u118 (R u113 Z2549 113) 118),Z3699,(R Z6853 u4 4)⟩⟩,⟨⟨⟨(R (R Z534 u3 3) u9 9),(R (R Z7316 u18 18) u75 75),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,(R u34 (R u2 Z1730 2) 34),(R u113 Z2936 113),Z5067⟩,⟨⟨(R Z988 u81 81),Z7584,(R Z988 u81 81),(R Z988 u81 81)⟩,(R u112 Z2074 112),Z3138,Z5305⟩,⟨(R Z1302 u81 81),(R u48 Z2362 48),Z3446,Z6438⟩,⟨Z1505,Z2628,Z3771,(R (R Z6932 u6 6) u18 18)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z115 65),(R (R Z6946 u6 6) u18 18),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1515,(R (R Z2652 u50 50) u51 51),Z3821⟩,⟨⟨(R Z588 u10 10),(R Z7329 u75 75),(R Z588 u10 10),(R Z588 u10 10)⟩,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R Z2967 u50 50) u57 57),Z5072⟩,⟨⟨Z1017,Z7602,Z1017,Z1017⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z3156 u117 117),Z5603⟩,⟨Z1311,(R u112 Z2377 112),Z3456,Z6522⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z6990 u6 6),(R Z297 u69 69),(R Z297 u69 69)⟩,(R u96 Z1559 96),(R u118 Z2776 118),Z3860⟩,⟨⟨Z654,Z7422,Z654,Z654⟩,(R Z1865 u98 98),(R (R Z3021 u51 51) u57 57),Z5145⟩,⟨(R u85 Z1127 85),Z2204,Z3249,Z5943⟩,⟨Z1363,(R u112 Z2429 112),Z3564,(R (R Z6725 u4 4) u6 6)⟩⟩,⟨⟨⟨(R Z377 u6 6),(R Z7086 u18 18),(R Z377 u6 6),(R Z377 u6 6)⟩,(R u96 Z1606 96),Z2803,Z3881⟩,⟨⟨(R Z771 u75 75),(R Z7513 u18 18),(R Z771 u75 75),(R Z771 u75 75)⟩,Z1977,Z3046,Z5224⟩,⟨(R u85 Z1186 85),(R u48 Z2260 48),Z3328,(R Z6050 u6 6)⟩,⟨(R Z1409 u75 75),(R u112 Z2474 112),Z3645,(R (R Z6793 u4 4) u18 18)⟩⟩,⟨⟨⟨(R u74 Z486 74),Z7167,(R u74 Z486 74),(R u74 Z486 74)⟩,(R u96 Z1648 96),(R Z2866 u54 54),Z5015⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R Z7550 u18 18),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,(R u48 Z2044 48),Z3105,Z5266⟩,⟨(R u96 Z1236 96),(R u101 Z2329 101),Z3427,(R Z6358 u18 18)⟩,⟨(R u96 Z1457 96),(R u113 Z2557 113),Z3756,(R Z6878 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),(R (R Z6953 u6 6) u18 18),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1523 32),Z2672,Z3828⟩,⟨⟨(R u74 Z606 74),(R Z7363 u75 75),(R u74 Z606 74),(R u74 Z606 74)⟩,(R Z1812 u97 97),Z2984,Z5097⟩,⟨⟨Z1025,Z7620,Z1025,Z1025⟩,(R Z2134 u97 97),(R Z3180 u54 54),Z5687⟩,⟨(R u74 Z1336 74),(R u112 Z2387 112),Z3503,Z6594⟩⟩,⟨⟨⟨Z309,(R Z7006 u6 6),Z309,Z309⟩,(R u32 Z1576 32),(R u118 (R Z2781 u117 117) 118),Z3866⟩,⟨⟨Z671,Z7473,Z671,Z671⟩,(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),Z3029,Z5160⟩,⟨(R u118 (R u85 Z1131 85) 118),Z2218,Z3261,(R (R Z5966 u4 4) u75 75)⟩,⟨Z1375,(R u112 Z2433 112),Z3613,(R (R Z6734 u4 4) u18 18)⟩⟩,⟨⟨⟨Z391,(R Z7092 u18 18),Z391,Z391⟩,(R u32 Z1628 32),Z2821,Z4751⟩,⟨⟨Z777,(R Z7519 u18 18),Z777,Z777⟩,(R u101 Z2006 101),Z3052,Z5242⟩,⟨(R u85 Z1190 85),(R u112 Z2275 112),Z3339,(R Z6114 u18 18)⟩,⟨(R u32 Z1414 32),(R u112 Z2485 112),Z3658,(R (R Z6800 u4 4) u18 18)⟩⟩,⟨⟨⟨(R u74 (R Z506 u66 66) 74),(R Z7300 u75 75),(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,(R u96 Z1653 96),(R u113 Z2921 113),Z5060⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z7556 u18 18),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,(R u112 Z2058 112),Z3115,Z5293⟩,⟨Z1254,(R u101 Z2339 101),Z3433,(R Z6394 u18 18)⟩,⟨Z1476,(R u113 Z2605 113),Z3761,(R Z6888 u6 6)⟩⟩⟩,⟨⟨⟨⟨(R Z189 u66 66),(R (R Z6958 u6 6) u18 18),(R Z189 u66 66),(R Z189 u66 66)⟩,(R u32 Z1534 32),Z2677,Z3832⟩,⟨⟨Z622,(R Z7402 u18 18),Z622,Z622⟩,(R Z1817 u97 97),Z2991,Z5127⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z7714,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,(R u34 Z2141 34),(R u118 Z3189 118),Z5727⟩,⟨(R u74 Z1343 74),(R u48 Z2403 48),Z3514,Z6666⟩⟩,⟨⟨⟨Z336,(R Z7031 u6 6),Z336,Z336⟩,(R u32 Z1581 32),(R u118 (R Z2785 u117 117) 118),Z3873⟩,⟨⟨Z721,(R Z7490 u18 18),Z721,Z721⟩,(R (R (R Z1948 u6 6) u37 37) u54 54),Z3033,Z5183⟩,⟨Z1148,Z2229,(R u48 (R u32 Z3283 32) 48),(R Z6014 u4 4)⟩,⟨Z1388,(R u48 Z2457 48),Z3617,(R Z6745 u4 4)⟩⟩,⟨⟨⟨Z404,Z7100,Z404,Z404⟩,(R u32 Z1636 32),Z2831,Z4779⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7533 u18 18),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R u101 Z2016 101),Z3077,Z5258⟩,⟨(R u32 Z1206 32),(R u112 Z2285 112),Z3388,(R (R Z6238 u18 18) u75 75)⟩,⟨(R u32 Z1430 32),(R u113 Z2508 113),Z3682,(R (R Z6805 u4 4) u18 18)⟩⟩,⟨⟨⟨Z518,(R (R Z7311 u18 18) u75 75),Z518,Z518⟩,(R u96 Z1658 96),(R u113 Z2930 113),Z5064⟩,⟨⟨Z968,(R Z7564 u18 18),Z968,Z968⟩,(R u112 Z2067 112),(R Z3130 u57 57),Z5300⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R u48 Z2350 48),Z3439,Z6422⟩,⟨(R u85 Z1497 85),(R u113 Z2615 113),Z3765,(R (R Z6919 u6 6) u75 75)⟩⟩⟩,⟨⟨⟨⟨Z293,(R Z6970 u6 6),Z293,Z293⟩,(R u96 Z1548 96),(R u118 Z2772 118),Z3855⟩,⟨⟨(R (R Z640 u5 5) u9 9),(R Z7408 u18 18),(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,(R Z1843 u4 4),Z2999,Z5139⟩,⟨⟨(R u85 Z1122 85),Z7794,(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R u74 Z2172 74),Z3228,Z5745⟩,⟨(R u74 Z1353 74),(R u48 Z2409 48),Z3555,(R (R Z6716 u4 4) u6 6)⟩⟩,⟨⟨⟨(R Z349 u69 69),(R (R Z7054 u18 18) u75 75),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u96 Z1601 96),Z2795,Z3877⟩,⟨⟨Z738,(R Z7497 u18 18),Z738,Z738⟩,(R u101 Z1959 101),Z3042,Z5197⟩,⟨(R u85 Z1175 85),(R Z2240 u75 75),(R u112 (R u96 Z3309 96) 112),(R (R Z6038 u6 6) u75 75)⟩,⟨Z1401,(R u48 Z2466 48),Z3632,(R (R Z6778 u4 4) u75 75)⟩⟩,⟨⟨⟨(R u74 (R u65 Z441 65) 74),Z7124,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,(R u96 Z1644 96),(R Z2836 u117 117),Z4916⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z7538 u18 18),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z2020,Z3086,Z5262⟩,⟨(R u32 Z1221 32),Z2305,Z3395,(R Z6290 u75 75)⟩,⟨(R u96 Z1445 96),(R u113 Z2550 113),Z3701,(R Z6854 u4 4)⟩⟩,⟨⟨⟨(R (R Z536 u3 3) u9 9),(R (R Z7317 u18 18) u75 75),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,(R (R u34 (R Z1733 u33 33) 34) u50 50),(R u113 Z2937 113),Z5068⟩,⟨⟨Z989,Z7586,Z989,Z989⟩,Z2083,Z3141,Z5306⟩,⟨(R Z1304 u81 81),(R u48 Z2363 48),Z3447,Z6442⟩,⟨(R u85 Z1507 85),Z2645,Z3773,(R Z6933 u6 6)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z117 65),(R (R Z6948 u6 6) u18 18),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1520 32),Z2661,Z3823⟩,⟨⟨(R Z590 u4 4),(R Z7331 u75 75),(R Z590 u4 4),(R Z590 u4 4)⟩,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R Z2970 u50 50) u57 57),Z5077⟩,⟨⟨Z1018,Z7603,Z1018,Z1018⟩,Z2110,(R Z3157 u117 117),Z5658⟩,⟨Z1314,(R u112 Z2378 112),Z3465,Z6526⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z6991 u6 6),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u32 Z1573 32),(R u118 Z2777 118),Z3861⟩,⟨⟨Z660,Z7443,Z660,Z660⟩,(R Z1870 u98 98),(R (R Z3023 u51 51) u57 57),Z5146⟩,⟨(R u118 (R u85 Z1128 85) 118),Z2205,Z3250,Z5951⟩,⟨Z1368,(R u112 Z2430 112),Z3566,(R (R Z6728 u4 4) u6 6)⟩⟩,⟨⟨⟨(R Z378 u4 4),(R Z7088 u18 18),(R Z378 u4 4),(R Z378 u4 4)⟩,(R u96 Z1607 96),(R Z2810 u51 51),Z3883⟩,⟨⟨(R Z772 u75 75),(R Z7515 u18 18),(R Z772 u75 75),(R Z772 u75 75)⟩,Z1996,Z3047,Z5228⟩,⟨(R u85 Z1187 85),(R u48 Z2261 48),Z3333,(R Z6058 u6 6)⟩,⟨(R Z1410 u75 75),(R u112 Z2476 112),Z3647,(R (R Z6795 u4 4) u18 18)⟩⟩,⟨⟨⟨(R u74 Z488 74),Z7171,(R u74 Z488 74),(R u74 Z488 74)⟩,(R u96 Z1649 96),(R u118 Z2867 118),Z5057⟩,⟨⟨(R (R Z934 u66 66) u81 81),(R Z7551 u18 18),(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,(R u48 Z2045 48),Z3108,Z5267⟩,⟨(R u96 Z1238 96),(R u101 Z2332 101),Z3428,(R Z6374 u18 18)⟩,⟨(R u96 Z1458 96),(R u113 Z2602 113),Z3758,(R Z6881 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),(R (R Z6955 u6 6) u18 18),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u32 Z1531 32),Z2673,Z3829⟩,⟨⟨(R Z616 u75 75),(R Z7382 u75 75),(R Z616 u75 75),(R Z616 u75 75)⟩,(R Z1813 u97 97),Z2985,Z5100⟩,⟨⟨Z1029,Z7627,Z1029,Z1029⟩,(R Z2135 u97 97),Z3181,Z5693⟩,⟨Z1337,(R u112 Z2388 112),Z3505,Z6598⟩⟩,⟨⟨⟨Z320,(R Z7007 u6 6),Z320,Z320⟩,(R u32 Z1578 32),(R u118 (R Z2782 u117 117) 118),Z3867⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z7478,(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),Z3030,Z5167⟩,⟨Z1133,Z2223,Z3262,(R Z5978 u4 4)⟩,⟨Z1376,(R u112 Z2435 112),Z3614,(R Z6735 u4 4)⟩⟩,⟨⟨⟨Z392,(R Z7093 u18 18),Z392,Z392⟩,(R u32 Z1629 32),Z2822,Z4757⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7520 u18 18),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R u101 Z2007 101),Z3054,Z5247⟩,⟨Z1191,(R u112 Z2279 112),Z3384,Z6118⟩,⟨(R u32 Z1419 32),(R u112 Z2487 112),Z3672,(R (R Z6802 u4 4) u18 18)⟩⟩,⟨⟨⟨(R u74 (R Z509 u66 66) 74),(R Z7306 u75 75),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,(R u96 Z1654 96),(R u113 Z2924 113),Z5061⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z7561 u18 18),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,(R u112 Z2061 112),Z3120,Z5294⟩,⟨Z1255,(R u101 Z2341 101),Z3434,(R Z6398 u18 18)⟩,⟨Z1478,(R u113 Z2612 113),Z3762,(R Z6892 u6 6)⟩⟩⟩,⟨⟨⟨⟨(R Z191 u66 66),(R Z6960 u6 6),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u32 Z1535 32),Z2678,Z3842⟩,⟨⟨Z628,(R Z7404 u18 18),Z628,Z628⟩,Z1818,Z2993,Z5132⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z7717,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,(R u34 Z2144 34),Z3207,Z5733⟩,⟨(R u74 Z1347 74),(R u48 Z2404 48),Z3533,Z6698⟩⟩,⟨⟨⟨Z346,(R Z7033 u6 6),Z346,Z346⟩,(R u32 Z1582 32),Z2787,Z3874⟩,⟨⟨Z735,(R Z7492 u18 18),Z735,Z735⟩,(R u118 (R u101 Z1953 101) 118),Z3034,Z5184⟩,⟨Z1167,Z2232,(R u48 (R u32 Z3284 32) 48),(R Z6018 u4 4)⟩,⟨Z1390,(R u48 Z2458 48),Z3618,(R (R Z6764 u4 4) u75 75)⟩⟩,⟨⟨⟨Z405,Z7103,Z405,Z405⟩,(R u32 Z1638 32),Z2833,Z4854⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7535 u18 18),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,(R u101 Z2017 101),Z3078,Z5259⟩,⟨(R u32 Z1209 32),(R u112 Z2287 112),Z3392,(R Z6266 u75 75)⟩,⟨(R u32 Z1432 32),(R u113 Z2512 113),Z3683,(R Z6809 u4 4)⟩⟩,⟨⟨⟨Z519,(R (R Z7313 u18 18) u75 75),Z519,Z519⟩,(R u34 (R u2 Z1725 2) 34),(R u113 Z2933 113),Z5065⟩,⟨⟨(R Z985 u81 81),(R Z7565 u18 18),(R Z985 u81 81),(R Z985 u81 81)⟩,(R u112 Z2071 112),(R Z3131 u57 57),Z5303⟩,⟨Z1284,(R u48 Z2351 48),Z3443,Z6426⟩,⟨(R u85 Z1501 85),(R u113 Z2616 113),Z3767,(R (R Z6921 u6 6) u75 75)⟩⟩⟩,⟨⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z6983 u6 6),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u96 Z1549 96),(R u118 Z2773 118),Z3856⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R Z7409 u18 18),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,Z1850,Z3005,Z5140⟩,⟨⟨(R u85 Z1124 85),Z7795,(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R Z2183 u98 98),Z3234,Z5746⟩,⟨Z1355,(R u48 Z2410 48),Z3559,(R (R (R Z6717 u4 4) u6 6) u18 18)⟩⟩,⟨⟨⟨(R Z350 u69 69),(R Z7068 u18 18),(R Z350 u69 69),(R Z350 u69 69)⟩,(R u96 Z1602 96),Z2797,Z3878⟩,⟨⟨Z739,(R Z7498 u18 18),Z739,Z739⟩,(R u118 (R u101 Z1960 101) 118),Z3043,Z5203⟩,⟨(R u85 Z1177 85),(R Z2241 u75 75),(R u112 (R u96 Z3310 96) 112),(R Z6042 u6 6)⟩,⟨Z1404,(R u48 Z2468 48),Z3639,(R Z6786 u4 4)⟩⟩,⟨⟨⟨(R u65 Z449 65),Z7141,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u96 Z1645 96),Z2840,Z4926⟩,⟨⟨Z920,(R Z7546 u18 18),Z920,Z920⟩,Z2028,Z3101,Z5263⟩,⟨(R u96 Z1229 96),Z2311,Z3397,(R Z6294 u18 18)⟩,⟨(R u96 Z1446 96),(R u113 Z2552 113),Z3703,(R Z6855 u4 4)⟩⟩,⟨⟨⟨(R (R Z538 u3 3) u9 9),(R (R Z7318 u18 18) u75 75),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,Z1765,(R u113 Z2939 113),Z5069⟩,⟨⟨Z996,Z7587,Z996,Z996⟩,(R (R Z2105 u9 9) u33 33),(R Z3152 u117 117),Z5368⟩,⟨(R Z1305 u81 81),(R u48 Z2364 48),Z3452,Z6446⟩,⟨(R u85 Z1509 85),Z2646,Z3774,(R Z6937 u6 6)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17926 ok17926)
