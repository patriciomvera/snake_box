import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s38447 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3539273) (lf 1126007667170312260) (lf 548875)) (node (lf 4228243471) (lf 9371909843336049639448) (lf 4228243471) (lf 4228243471)) (node (lf 114912724033677) (lf 141296773791758) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792233005) (lf 891789699281633292) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 43433863553039) (lf 3408249) (lf 43433863553039) (lf 43433863553039)) (node (lf 93696104730989123407855638) (lf 9372080988917983051816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134705007206597) (lf 1157552660737228868) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204310323415) (lf 9002893891570336563214) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 118209782210711) (lf 837761894164414504) (lf 118209782210711) (lf 118209782210711)) (node (lf 12685058205) (lf 7896044233139708969014) (lf 12685058205) (lf 12685058205)) (node (lf 1810651) (lf 630578721870413832) (lf 1810651) (lf 1810651)) (node (lf 69826975227999) (lf 6567788570245471715350) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 15369412781) (lf 1144030862041055299) (lf 15369412781) (lf 15369412781)) (node (lf 12027664488512367419458) (lf 9298239990318203011150) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1810641) (lf 115457848623112) (lf 1810641) (lf 1810641)) (node (lf 3326231) (lf 891803993067012134) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1188989885655154697) (lf 3539291) (lf 1107994367904022598) (lf 1188989885655154697)) (node (lf 3288702993) (lf 9372080982320913285148) (lf 3288702993) (lf 3288702993)) (node (lf 14966972559) (lf 141297310679060) (lf 14966972559) (lf 14966972559)) (node (lf 62129856946257) (lf 1107962482066817036) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 26939175854093) (lf 3383707) (lf 26939175854093) (lf 26939175854093)) (node (lf 7010591510958326464662) (lf 9371909854331165917228) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311441748119) (lf 1157552660871446598) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775554777) (lf 1044913186124136462) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10671595667) (lf 1116987273641484332) (lf 10671595667) (lf 10671595667)) (node (lf 12819292335) (lf 9150666024534118629430) (lf 12819292335) (lf 12819292335)) (node (lf 6241820701) (lf 675614712372822024) (lf 6241820701) (lf 6241820701)) (node (lf 2105597) (lf 7305793441184017317910) (lf 2105597) (lf 2105597))) (node (node (lf 127005875364007) (lf 5756068777307456864272) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259986953) (lf 9372063002007264231514) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990891) (lf 8559928838321111941132) (lf 1990891) (lf 1990891)) (node (lf 3260711) (lf 1107976775717994534) (lf 3260711) (lf 3260711)))) (node (node (node (lf 900812294652502148) (lf 3228009) (lf 135254024044654) (lf 900812294652502148)) (node (lf 32439284441139) (lf 9372080983420424912926) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027432137) (lf 141297311383574) (lf 14027432137) (lf 14027432137)) (node (lf 16846315699) (lf 6124994650483552600078) (lf 16846315699) (lf 16846315699))) (node (node (lf 1237139) (lf 1116971880478695440) (lf 1237139) (lf 1237139)) (node (lf 16711622839) (lf 9297996778346138517550) (lf 16711622839) (lf 16711622839)) (node (lf 9076770979996205891734) (lf 141303620452468) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13946306041455445885018) (lf 115459861299220) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 10478164998020239958036) (lf 927841584031490102) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1548449) (lf 9298140900131284402234) (lf 1548449) (lf 1548449)) (node (lf 6376087631) (lf 9076473698983914684424) (lf 6376087631) (lf 6376087631)) (node (lf 3449251) (lf 1098993767866597398) (lf 3449251) (lf 3449251))) (node (node (lf 15637749927) (lf 9371720687753653223440) (lf 15637749927) (lf 15637749927)) (node (lf 128107132035269) (lf 1157533965012746248) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642313) (lf 8559964867118130970636) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457325) (lf 9224263847445717893170) (lf 3457325) (lf 3457325)))) (node (node (node (lf 112710479126669) (lf 3408241) (lf 112710479126669) (lf 112710479126669)) (node (lf 11363716799950966136882) (lf 9371783751342576058408) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1089990970954113170) (lf 1157562554328760358) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 9150688575524852891828) (lf 747675610851360782) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 47830836387863) (lf 837755297094647836) (lf 47830836387863) (lf 47830836387863)) (node (lf 138001528610995) (lf 9371909855430677545006) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564368585) (lf 141303619682414) (lf 14564368585) (lf 14564368585)) (node (lf 68727732084845) (lf 1107993268392067092) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14966841503) (lf 1144024264971190339) (lf 14966841503) (lf 14966841503)) (node (lf 1459212463857246274) (lf 9372026963314640552008) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 17114587343) (lf 9002812823478508863496) (lf 17114587343) (lf 17114587343)) (node (lf 3244303) (lf 8560090982201348735014) (lf 3244303) (lf 3244303))) (node (node (lf 1342130966965354506) (lf 9371648634557661675544) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 14631420108) (lf 801729253753634828) (lf 14631420108) (lf 14631420108)) (node (lf 8855486620552901755048) (lf 8560090967907697573900) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3547567) (lf 891820485607211076) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 9463472261) (lf 3539277) (lf 9224480030123436720196) (lf 9463472261)) (node (lf 97318524477583) (lf 6346391615862070296604) (lf 97318524477583) (lf 97318524477583)) (node (lf 61029271330887) (lf 1157522970298957838) (lf 61029271330887) (lf 61029271330887)) (node (lf 13429788191944845393964) (lf 9224263826554996965388) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 9961593105864873598986) (lf 3506553) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 101717107859607) (lf 9297942734051098345516) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098997070630109380) (lf 141300398407748) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 9372063017957968363702) (lf 8560181040999756775438) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 963870386419859607) (lf 981877083783847976) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 16980091037) (lf 8855337975369133785142) (lf 16980091037) (lf 16980091037)) (node (lf 1827035) (lf 9224002615577585745928) (lf 1827035) (lf 1827035)) (node (lf 140204310257855) (lf 8560036930209727168534) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 125355869667460) (lf 1135024762163740739) (lf 125355869667460) (lf 125355869667460)) (node (lf 118211393167559) (lf 9371909876321398472788) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105561) (lf 1044909887589253128) (lf 2105561) (lf 2105561)) (node (lf 3490073) (lf 1044950573411794982) (lf 3490073) (lf 3490073)))) (node (node (node (lf 92918464454789) (lf 3440993) (lf 1126008766681956422) (lf 92918464454789)) (node (lf 7583703057) (lf 7895990176750040891422) (lf 7583703057) (lf 7583703057)) (node (lf 5436465229) (lf 17248698388) (lf 5436465229) (lf 5436465229)) (node (lf 140753663492304) (lf 1125976880844750860) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 82209907429036952849072140) (lf 756683906732064784) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 9076653869361651826838) (lf 9372080991117006307372) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976631495) (lf 141300532625478) (lf 122609976631495) (lf 122609976631495)) (node (lf 136905641238745) (lf 9224416950041839468558) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14698127507) (lf 837765192699297838) (lf 14698127507) (lf 14698127507)) (node (lf 17114325167) (lf 8043681238323460374586) (lf 17114325167) (lf 17114325167)) (node (lf 14832853205) (lf 115457847885832) (lf 14832853205) (lf 14832853205)) (node (lf 3187075) (lf 882787997719232534) (lf 3187075) (lf 3187075))) (node (node (lf 126456052383911) (lf 8043465042451602014224) (lf 126456052383911) (lf 126456052383911)) (node (lf 99135754491495030974873608) (lf 9372081028500401651824) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1908965) (lf 9224011624975863758860) (lf 1908965) (lf 1908965)) (node (lf 3424553) (lf 945863685833261106) (lf 3424553) (lf 3424553)))) (node (node (node (lf 122891) (lf 3195245) (lf 1126035160866701430) (lf 122891)) (node (lf 102816619602099) (lf 7895990182247599030312) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027399313) (lf 1157562553255018518) (lf 14027399313) (lf 14027399313)) (node (lf 68727597867093) (lf 945838394649526286) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1728659) (lf 783709902542848024) (lf 1728659) (lf 1728659)) (node (lf 12416524441) (lf 8855337970971087274030) (lf 12416524441) (lf 12416524441)) (node (lf 5973401685) (lf 141304023105658) (lf 5973401685) (lf 5973401685)) (node (lf 139105067163867) (lf 882803388063301652) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 990895282853224588) (lf 1144014369366499382) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 2105529) (lf 9298276008120105762874) (lf 2105529) (lf 2105529)) (node (lf 8523604055) (lf 7305658325498614562824) (lf 8523604055) (lf 8523604055)) (node (lf 3383707) (lf 9076843001849941131286) (lf 3383707) (lf 3383707))) (node (node (lf 15637815465) (lf 7895990169053459496976) (lf 15637815465) (lf 15637815465)) (node (lf 128106595131529) (lf 1044923633363648520) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621361844068098120) (lf 9224047653772882788364) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3227955) (lf 1098993769745645618) (lf 3227955) (lf 3227955)))) (node (node (node (lf 112711552835717) (lf 3506545) (lf 112711552835717) (lf 112711552835717)) (node (lf 134702591025331) (lf 9371864816135868874792) (lf 134702591025331) (lf 134702591025331)) (node (lf 51132995510293) (lf 1044932978742722610) (lf 51132995510293) (lf 51132995510293)) (node (lf 69827109511255) (lf 7231925395697705566222) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1252047977422454807) (lf 1116978477548462108) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1548349) (lf 9150666020136072118318) (lf 1548349) (lf 1548349)) (node (lf 14564270233) (lf 1157560360539963508) (lf 14564270233) (lf 14564270233)) (node (lf 114852675792889672658419772) (lf 108858899480596) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 270361) (lf 1117004865827602499) (lf 270361) (lf 270361)) (node (lf 117111478853765) (lf 9371900864724097204300) (lf 117111478853765) (lf 117111478853765)) (node (lf 778333) (lf 945863683014688776) (lf 778333) (lf 778333)) (node (lf 3440913) (lf 9224173768856100552742) (lf 3440913) (lf 3440913))) (node (node (lf 7315365933) (lf 6862963498122637312024) (lf 7315365933) (lf 7315365933)) (node (lf 1679437) (lf 1044923633632083980) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 9076599801972504543244) (lf 1925227) (lf 1925227)) (node (lf 3342661) (lf 9224263857341322543172) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 13221601413) (lf 3391829) (lf 1098993771087822918) (lf 13221601413)) (node (lf 96768768655502) (lf 7527055294175667142684) (lf 96768768655502) (lf 96768768655502)) (node (lf 12322848423588720590862) (lf 1157552657113350158) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 69826572574767) (lf 1098993767195508748) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 113811198828687) (lf 3277179) (lf 113811198828687) (lf 113811198828687)) (node (lf 135802505322675) (lf 8043618180232095678508) (lf 135802505322675) (lf 135802505322675)) (node (lf 48934106488855) (lf 1126007669787672644) (lf 48934106488855) (lf 48934106488855)) (node (lf 9372058511608756486326) (lf 9076689875064563744782) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 84628054252200188107210772) (lf 1144006672785104936) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 8523341879) (lf 7896134305132256542774) (lf 8523341879) (lf 8523341879)) (node (lf 2056411) (lf 6567680476157833232392) (lf 2056411) (lf 2056411)) (node (lf 1153061709118423230) (lf 9076545764274534137878) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 30239724216359) (lf 1135026961187029059) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035945575865450695) (lf 9150666042126304673878) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 9445732885817342951584) (lf 1098953083654619144) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3440925) (lf 1108000968195096614) (lf 3440925) (lf 3440925)))) (node (node (node (lf 110512261111941) (lf 3162467) (lf 1099005866521034856) (lf 110512261111941)) (node (lf 16174686383) (lf 8855256897381701435422) (lf 16174686383) (lf 16174686383)) (node (lf 5436448785) (lf 17247879188) (lf 5436448785) (lf 5436448785)) (node (lf 16577896691) (lf 801718802353127438) (lf 16577896691) (lf 16577896691))) (node (node (lf 114908697059469) (lf 837748700024881168) (lf 114908697059469) (lf 114908697059469)) (node (lf 8120639543) (lf 7896026214343152943150) (lf 8120639543) (lf 8120639543)) (node (lf 118211661586583) (lf 127557443002472) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445854497302812229816) (lf 1098956382189502478) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14698373279) (lf 954858784151855150) (lf 14698373279) (lf 14698373279)) (node (lf 96718788214909369626001440) (lf 9371864826031473524794) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14832804045) (lf 6124994647185017716744) (lf 14832804045) (lf 14832804045)) (node (lf 3252619) (lf 945864783465857046) (lf 3252619) (lf 3252619))) (node (node (lf 57728185999399) (lf 7895909104260166680592) (lf 57728185999399) (lf 57728185999399)) (node (lf 119310502125765) (lf 17247879201) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577798375) (lf 115458116321292) (lf 16577798375) (lf 16577798375)) (node (lf 3162411) (lf 9002893911361545863218) (lf 3162411) (lf 3162411)))) (node (node (node (lf 42334217707533) (lf 3342701) (lf 1099005860212752488) (lf 42334217707533)) (node (lf 1089973376620331187) (lf 9297942731852075089960) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 120410819158163) (lf 115459862306854) (lf 120410819158163) (lf 120410819158163)) (node (lf 1675405039931916340) (lf 9076473702282449567758) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 46732801155093) (lf 963853888912908312) (lf 46732801155093) (lf 46732801155093)) (node (lf 8254890043) (lf 9371864819434403758126) (lf 8254890043) (lf 8254890043)) (node (lf 8120901717) (lf 1157559260223012968) (lf 8120901717) (lf 8120901717)) (node (lf 140204578660539) (lf 97863783038996) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 10551816850933027094542) (lf 1080966172667043898) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 9445588753034933305504) (lf 8855365006862502707272) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 8523603999) (lf 9076545756577952743432) (lf 8523603999) (lf 8523603999)) (node (lf 3260681) (lf 1125982378402873366) (lf 3260681) (lf 3260681))) (node (node (lf 8560118009301034123400) (lf 7600959357463881646096) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262138234951729288) (lf 88519813742600) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 128108608430249) (lf 945847190608461836) (lf 128108608430249) (lf 128108608430249)) (node (lf 3391797) (lf 9076843017243103920178) (lf 3391797) (lf 3391797)))) (node (node (node (lf 918828891648401540) (lf 3309941) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16443187381) (lf 9371909852132142661672) (lf 16443187381) (lf 16443187381)) (node (lf 12544308438262711230484) (lf 1157559256599134258) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1684415537923154006) (lf 801718806379905038) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 100615582834835) (lf 927828389891956766) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094009373) (lf 9372080992216517935150) (lf 4094009373) (lf 4094009373)) (node (lf 190221820592219) (lf 630578715964833800) (lf 190221820592219) (lf 190221820592219)) (node (lf 1153060609606975708) (lf 14093762580) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1319065) (lf 963883575726948419) (lf 1319065) (lf 1319065)) (node (lf 1026937276964864197) (lf 9372081008709192351820) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 729169) (lf 9076680864566774104072) (lf 729169) (lf 729169)) (node (lf 3178773) (lf 882796793678037030) (lf 3178773) (lf 3178773))) (node (node (lf 12684992653) (lf 6715425574329711493144) (lf 12684992653) (lf 12684992653)) (node (lf 12249052440094493409292) (lf 88520082178060) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 8255299691) (lf 8560172032700990390284) (lf 8255299691) (lf 8255299691)) (node (lf 3260743) (lf 1098993770953605188) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 40133852274697) (lf 3424599) (lf 1044943972583931974) (lf 40133852274697)) (node (lf 1450033) (lf 9371864809538799108124) (lf 1450033) (lf 1450033)) (node (lf 14027448463) (lf 141296774529038) (lf 14027448463) (lf 14027448463)) (node (lf 13503521126143666798638) (lf 9003056020057410568204) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 927837191354318991) (lf 3391869) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 105015642742935) (lf 9298077842039919706156) (lf 105015642742935) (lf 105015642742935)) (node (lf 12617996333166656798742) (lf 115462009790534) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 113643749955258445950812216) (lf 115458251276302) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 972865490711134344) (lf 918828887084392492) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12819325111) (lf 8043744286519220420662) (lf 12819325111) (lf 12819325111)) (node (lf 8389369947) (lf 8559928836122088685576) (lf 8389369947) (lf 8389369947)) (node (lf 1056893) (lf 945853788349415446) (lf 1056893) (lf 1056893))) (node (node (lf 161631833538599) (lf 1144046255204073539) (lf 161631833538599) (lf 161631833538599)) (node (lf 126458200178887) (lf 9372081014206750490710) (lf 126458200178887) (lf 126458200178887)) (node (lf 1925349) (lf 6567680478356856487948) (lf 1925349) (lf 1925349)) (node (lf 3522847) (lf 91266847965222) (lf 3522847) (lf 3522847)))) (node (node (node (lf 110512261243017) (lf 3309923) (lf 134154512400492) (lf 110512261243017)) (node (lf 11879653521) (lf 7600977379558972555294) (lf 11879653521) (lf 11879653521)) (node (lf 14027448525) (lf 1157516373765963798) (lf 14027448525) (lf 14027448525)) (node (lf 16846348531) (lf 1044913185855012878) (lf 16846348531) (lf 16846348531))) (node (node (lf 7674566190327676371080) (lf 954842291477438480) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8120639513) (lf 7600896323561772761134) (lf 8120639513) (lf 8120639513)) (node (lf 135804116066455) (lf 14093762593) (lf 135804116066455) (lf 135804116066455)) (node (lf 69827377979483) (lf 9224480000436622770190) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 119859250970780) (lf 1116988373153112110) (lf 119859250970780) (lf 119859250970780)) (node (lf 1564833) (lf 9298086856935755857978) (lf 1564833) (lf 1564833)) (node (lf 14832738461) (lf 945838394246873096) (lf 14832738461) (lf 14832738461)) (node (lf 3318163) (lf 9224263832052555104278) (lf 3318163) (lf 3318163))) (node (node (lf 10920940896786848227336) (lf 7526983229984559317008) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 114912455614601) (lf 141296371138568) (lf 114912455614601) (lf 114912455614601)) (node (lf 16577781927) (lf 6567716507153875517452) (lf 16577781927) (lf 16577781927)) (node (lf 3309867) (lf 8560181060790966075442) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9887797121271134789642) (lf 3285391) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 1482805) (lf 9150404808059149271080) (lf 1482805) (lf 1482805)) (node (lf 1089990970954121427) (lf 91270270533670) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 139104664330421) (lf 7305658328797149446158) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1243039680132481045) (lf 1134990677303123992) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 12685107379) (lf 9298086850338686091310) (lf 12685107379) (lf 12685107379)) (node (lf 14564384981) (lf 17247879276) (lf 14564384981) (lf 14564384981)) (node (lf 9372081034554964132026) (lf 115461874810900) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 86441664369572614550765582) (lf 981894675969933379) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 46734412161093) (lf 9371909869724328706120) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967070879) (lf 945853787409891336) (lf 14967070879) (lf 14967070879)) (node (lf 3244301) (lf 9224480004834669281302) (lf 3244301) (lf 3244301))) (node (node (lf 7181033483) (lf 9372026932528314974224) (lf 7181033483) (lf 7181033483)) (node (lf 15772278989) (lf 725157614727577612) (lf 15772278989) (lf 15772278989)) (node (lf 132506789159081) (lf 9224119711366920847372) (lf 132506789159081) (lf 132506789159081)) (node (lf 3408193) (lf 1107983372787761202) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1171471) (lf 3252619) (lf 1171471) (lf 1171471)) (node (lf 30239992635415) (lf 9150666016837537234984) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510330785989) (lf 115461874810913) (lf 121510330785989) (lf 121510330785989)) (node (lf 140204444672215) (lf 945863683417341966) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 118209782161559) (lf 1116979577060089886) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685107373) (lf 9371864822732938641460) (lf 12685107373) (lf 12685107373)) (node (lf 14832853203) (lf 7231754255613330292744) (lf 14832853203) (lf 14832853203)) (node (lf 1153060609204125884) (lf 1126027458379579412) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 15369347241) (lf 1135020364117164099) (lf 15369347241) (lf 15369347241)) (node (lf 1026937276964839556) (lf 9371909873022863589454) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1827025) (lf 891787500392595464) (lf 1827025) (lf 1827025)) (node (lf 3162391) (lf 9224254833649393369126) (lf 3162391) (lf 3162391))) (node (node (lf 3288719375) (lf 8855337958876459368472) (lf 3288719375) (lf 3288719375)) (node (lf 14027432077) (lf 1157560353560641548) (lf 14027432077) (lf 14027432077)) (node (lf 68727060930667) (lf 9076680866765797359628) (lf 68727060930667) (lf 68727060930667)) (node (lf 3408201) (lf 9076843027138708570180) (lf 3408201) (lf 3408201)))))) (node (node (node (node (node (lf 17314627594) (lf 3391821) (lf 1098986069003452484) (lf 17314627594)) (node (lf 7449468943) (lf 9372026936926361485336) (lf 7449468943) (lf 7449468943)) (node (lf 121509793800333) (lf 725162012908371982) (lf 121509793800333) (lf 121509793800333)) (node (lf 13429788193594314408012) (lf 891789699415851020) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 43433863667727) (lf 3424633) (lf 43433863667727) (lf 43433863667727)) (node (lf 101717107957927) (lf 7527055302971760164908) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002018649834406084) (lf 107762944933956) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140204310192311) (lf 9076680867865308987406) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 819742003801809042) (lf 900812289283219496) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 16980091061) (lf 8855274924974350483510) (lf 16980091061) (lf 16980091061)) (node (lf 14967070931) (lf 630578722004631560) (lf 14967070931) (lf 14967070931)) (node (lf 69826975227967) (lf 7231871356900223533078) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 15369347205) (lf 981902372551442499) (lf 15369347205) (lf 15369347205)) (node (lf 1468216364308684866) (lf 9372026966613175435342) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 2105565) (lf 1098993766927073288) (lf 2105565) (lf 2105565)) (node (lf 3408153) (lf 9002902911963730853926) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1188989886728896521) (lf 3318163) (lf 1126008766681940038) (lf 1188989886728896521)) (node (lf 7583703085) (lf 6862963501421172195358) (lf 7583703085) (lf 7583703085)) (node (lf 122609439662223) (lf 141298384551956) (lf 122609439662223) (lf 122609439662223)) (node (lf 62129722695729) (lf 1125976880844734476) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 44531361898509) (lf 684626312694005776) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076653869361651925158) (lf 9298140892434703007788) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415303) (lf 108862456561734) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775554745) (lf 1044913186258354190) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12550660253) (lf 1135001672419401772) (lf 12550660253) (lf 12550660253)) (node (lf 12819292319) (lf 9372026953419035902006) (lf 12819292319) (lf 12819292319)) (node (lf 8389369933) (lf 801715503818244104) (lf 8389369933) (lf 8389369933)) (node (lf 2105593) (lf 945863683954212886) (lf 2105593) (lf 2105593))) (node (node (lf 100067236446375) (lf 6346364587667236257808) (lf 100067236446375) (lf 100067236446375)) (node (lf 57730333745221) (lf 9372081016405773746266) (lf 57730333745221) (lf 57730333745221)) (node (lf 133056612319460) (lf 639588120282644492) (lf 133056612319460) (lf 133056612319460)) (node (lf 3309863) (lf 1125991174495911974) (lf 3309863) (lf 3309863)))) (node (node (node (lf 900812294652559497) (lf 3309929) (lf 137453047332974) (lf 900812294652559497)) (node (lf 168228903354419) (lf 6862972514117985091624) (lf 168228903354419) (lf 168228903354419)) (node (lf 16174948557) (lf 141297311399958) (lf 16174948557) (lf 16174948557)) (node (lf 16309182643) (lf 6567716508253387145230) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013723795) (lf 1134986279256612880) (lf 12013723795) (lf 12013723795)) (node (lf 12416622761) (lf 9371783754641110941742) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061472918) (lf 135254024396918) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13946306041455445884986) (lf 91266713174036) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 10478164998020239958028) (lf 1080963973643788342) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 2105533) (lf 9371927876426256826426) (lf 2105533) (lf 2105533)) (node (lf 8523604059) (lf 9224047651573859532808) (lf 8523604059) (lf 8523604059)) (node (lf 3482023) (lf 1108000967121354774) (lf 3482023) (lf 3482023))) (node (node (lf 97318121824393) (lf 7379481334988652527632) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912455598217) (lf 115459526557704) (lf 114912455598217) (lf 114912455598217)) (node (lf 66528037642281) (lf 675616917167456268) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506477) (lf 1044950574217101362) (lf 3506477) (lf 3506477)))) (node (node (node (lf 112711552868493) (lf 3441009) (lf 112711552868493) (lf 112711552868493)) (node (lf 93091568025198314593337364) (lf 7896107275837910876200) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1744981) (lf 1157532868319674418) (lf 1744981) (lf 1744981)) (node (lf 9298262528114529304756) (lf 9002758783581515202574) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 47832447000599) (lf 918820090991370268) (lf 47832447000599) (lf 47832447000599)) (node (lf 16845889723) (lf 8855419035764380090414) (lf 16845889723) (lf 16845889723)) (node (lf 16711885013) (lf 141303753916526) (lf 16711885013) (lf 16711885013)) (node (lf 68727732019293) (lf 1126007667169984532) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 8191210140627843072142) (lf 927853678659469379) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 117111747322053) (lf 9298276015816687157320) (lf 117111747322053) (lf 117111747322053)) (node (lf 14966972575) (lf 9076599799773481287688) (lf 14966972575) (lf 14966972575)) (node (lf 3293455) (lf 801732000519438374) (lf 3293455) (lf 3293455))) (node (node (lf 1342130966965370890) (lf 6641539518842936737816) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 15705161932) (lf 891801246301208588) (lf 15705161932) (lf 15705161932)) (node (lf 9150634525732254580904) (lf 801717706734059532) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3178821) (lf 891820485741428804) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1122437) (lf 3359055) (lf 1044950575559278662) (lf 1122437)) (node (lf 105015105872015) (lf 7526983236581629083676) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232104501263) (lf 115459526606862) (lf 52232104501263) (lf 52232104501263)) (node (lf 69826572574827) (lf 1044950571666964492) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 96217938927759) (lf 3187075) (lf 96217938927759) (lf 96217938927759)) (node (lf 135802102669479) (lf 9371729710346070769708) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269653364932) (lf 1157559257807093828) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9372063017957968232630) (lf 891790798793261070) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 963870386419851410) (lf 1080956277062393896) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4228341791) (lf 9150485880549023481910) (lf 4228341791) (lf 4228341791)) (node (lf 16846119123) (lf 639585915219591176) (lf 16846119123) (lf 16846119123)) (node (lf 1153061709118619870) (lf 747680008763654166) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 125356406538372) (lf 1144031961552699459) (lf 125356406538372) (lf 125356406538372)) (node (lf 127007486189767) (lf 9298239993616737894484) (lf 127007486189767) (lf 127007486189767)) (node (lf 1777825) (lf 74774173548552) (lf 1777825) (lf 1777825)) (node (lf 3522841) (lf 115459861872678) (lf 3522841) (lf 3522841)))) (node (node (node (lf 110510650499205) (lf 3473761) (lf 9224480031222948347974) (lf 110510650499205)) (node (lf 11879702701) (lf 9371729702649489375262) (lf 11879702701) (lf 11879702701)) (node (lf 7583965263) (lf 141302814277652) (lf 7583965263) (lf 7583965263)) (node (lf 140753663492272) (lf 9224479999337111142412) (lf 140753663492272) (lf 140753663492272))) (node (node (lf 82209907429036952849072136) (lf 774698305241579536) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 9076653868811560468630) (lf 7600869301964008489006) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804653068499) (lf 1157559257941311558) (lf 135804653068499) (lf 135804653068499)) (node (lf 136905641238713) (lf 78072708431886) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14698373277) (lf 900815587818102830) (lf 14698373277) (lf 14698373277)) (node (lf 17114325151) (lf 9298059835337991585850) (lf 17114325151) (lf 17114325151)) (node (lf 14832853197) (lf 1044909887320129544) (lf 14832853197) (lf 14832853197)) (node (lf 3195139) (lf 9002893895968383074326) (lf 3195139) (lf 3195139))) (node (node (lf 126456052433063) (lf 5829873768000938803216) (lf 126456052433063) (lf 126456052433063)) (node (lf 99135754527527676485877768) (lf 9372081032898448162936) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547845) (lf 801717702841499660) (lf 16443547845) (lf 16443547845)) (node (lf 3457321) (lf 8560172053591711318066) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1155085) (lf 3244397) (lf 127550731681896) (lf 1155085)) (node (lf 100617462112403) (lf 8043564134837543878696) (lf 100617462112403) (lf 100617462112403)) (node (lf 16174948497) (lf 1157522971909570598) (lf 16174948497) (lf 16174948497)) (node (lf 68727597867061) (lf 8559964868217642598414) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161436819) (lf 819738699561877528) (lf 14161436819) (lf 14161436819)) (node (lf 16711622825) (lf 9150485876150976970798) (lf 16711622825) (lf 16711622825)) (node (lf 8120901719) (lf 127554154233960) (lf 8120901719) (lf 8120901719)) (node (lf 139105067032763) (lf 891810587452260372) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1302559) (lf 918836583665786938) (lf 1302559) (lf 1302559)) (node (lf 1450145) (lf 9372062984415078187066) (lf 1450145) (lf 1450145)) (node (lf 6376054815) (lf 945847190340026376) (lf 6376054815) (lf 6376054815)) (node (lf 3178761) (lf 9224416954439885979670) (lf 3178761) (lf 3178761))) (node (node (lf 12416524425) (lf 9297942718657935556624) (lf 12416524425) (lf 12416524425)) (node (lf 8560262142083443769540) (lf 1157552656710696968) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1621361844068098088) (lf 6567788564747913576460) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3277107) (lf 1108000969000402994) (lf 3277107) (lf 3277107)))) (node (node (node (lf 112711552966797) (lf 3539313) (lf 112711552966797) (lf 112711552966797)) (node (lf 12685058227) (lf 7896134297435675148328) (lf 12685058227) (lf 12685058227)) (node (lf 64327672045589) (lf 1157552659529269298) (lf 64327672045589) (lf 64327672045589)) (node (lf 69827109511223) (lf 7305712371992677990414) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1252047979033067543) (lf 1144000075715338268) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 4094124061) (lf 9298239972726016966702) (lf 4094124061) (lf 4094124061)) (node (lf 16711884953) (lf 1157562559563251828) (lf 16711884953) (lf 16711884953)) (node (lf 114852675792889672658288700) (lf 108859033698324) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270353) (lf 1135019264605519939) (lf 270353) (lf 270353)) (node (lf 125908377247941) (lf 9371927886321861476428) (lf 125908377247941) (lf 125908377247941)) (node (lf 778329) (lf 8560172030501967134728) (lf 778329) (lf 778329)) (node (lf 3457297) (lf 7305793449980110340134) (lf 3457297) (lf 3457297))) (node (node (lf 7315234829) (lf 7527046284777389129752) (lf 7315234829) (lf 7315234829)) (node (lf 59929625468997) (lf 1157552656979132428) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449976939) (lf 9224173754562449391628) (lf 7449976939) (lf 7449976939)) (node (lf 3162439) (lf 1044950575425060932) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1613957) (lf 3424597) (lf 1108000970342580294) (lf 1613957)) (node (lf 104465417232526) (lf 7600842270470639566876) (lf 104465417232526) (lf 104465417232526)) (node (lf 12322920488879407095822) (lf 88520216379406) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 62129856700463) (lf 1108000966450266124) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 95668115996815) (lf 3309947) (lf 95668115996815) (lf 95668115996815)) (node (lf 100617327796375) (lf 9297996777246626889772) (lf 100617327796375) (lf 100617327796375)) (node (lf 65427317907479) (lf 1126007667640188996) (lf 65427317907479) (lf 65427317907479)) (node (lf 2039929) (lf 9224263827654508593166) (lf 2039929) (lf 2039929))) (node (node (lf 84628054252200188107210760) (lf 783720897659125804) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4228243487) (lf 9150512902146787754038) (lf 4228243487) (lf 4228243487)) (node (lf 1810525) (lf 7231763262812585050120) (lf 1810525) (lf 1810525)) (node (lf 1153061708849987774) (lf 9224119716864478986262) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1324087980348211239) (lf 1144034160575987779) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 117661570236615) (lf 9298239994716249522262) (lf 117661570236615) (lf 117661570236615)) (node (lf 876611) (lf 1125974681821495304) (lf 876611) (lf 876611)) (node (lf 3490077) (lf 1126015366704611366) (lf 3490077) (lf 3490077)))) (node (node (node (lf 92919001391241) (lf 3195235) (lf 1108013065775792232) (lf 92919001391241)) (node (lf 11879686313) (lf 9371765731446508404766) (lf 11879686313) (lf 11879686313)) (node (lf 7583965257) (lf 141303619682324) (lf 7583965257) (lf 7583965257)) (node (lf 16846332147) (lf 882783596853755918) (lf 16846332147) (lf 16846332147))) (node (node (lf 114910844559503) (lf 900799095143686160) (lf 114910844559503) (lf 114910844559503)) (node (lf 3825639449) (lf 8855256906177794457646) (lf 3825639449) (lf 3825639449)) (node (lf 135804116164759) (lf 141302815146088) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445854497302006923448) (lf 1107963581578461198) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 14698373267) (lf 963865983540813870) (lf 14698373267) (lf 14698373267)) (node (lf 1564861) (lf 7896134307331279798330) (lf 1564861) (lf 1564861)) (node (lf 16980353237) (lf 6567716504954852261896) (lf 16980353237) (lf 16980353237)) (node (lf 3260675) (lf 8560181045397803286550) (lf 3260675) (lf 3260675))) (node (node (lf 57727112241161) (lf 9371648630159615164432) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147973) (lf 1157502079175065608) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257863) (lf 76973196083212) (lf 15638257863) (lf 15638257863)) (node (lf 3195179) (lf 9076680887656518287410) (lf 3195179) (lf 3195179)))) (node (node (node (lf 42334217805837) (lf 3162479) (lf 1126027458379628648) (lf 42334217805837)) (node (lf 1089971177462849682) (lf 9371729708147047514152) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 133604958691475) (lf 141301338390566) (lf 133604958691475) (lf 133604958691475)) (node (lf 1675407238955171892) (lf 9224047654872394416142) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 46732801187861) (lf 981868287690825752) (lf 46732801187861) (lf 46732801187861)) (node (lf 67624193450035) (lf 7896134300734210031662) (lf 67624193450035) (lf 67624193450035)) (node (lf 5973385241) (lf 1157560359734657128) (lf 5973385241) (lf 5973385241)) (node (lf 9372081034555501134042) (lf 97863917256724) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 10551960966121102950414) (lf 1135009369000796218) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 565315) (lf 9371873840927309676616) (lf 565315) (lf 565315)) (node (lf 14967070935) (lf 9224119709167897591816) (lf 14967070935) (lf 14967070935)) (node (lf 3293449) (lf 1098960780236013590) (lf 3293449) (lf 3293449))) (node (node (lf 3959791627) (lf 7600977371862391160848) (lf 3959791627) (lf 3959791627)) (node (lf 8560262142083443769480) (lf 141296371875848) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835899593) (lf 747674511205515276) (lf 136904835899593) (lf 136904835899593)) (node (lf 3424565) (lf 97863917731890) (lf 3424565) (lf 3424565)))) (node (node (node (lf 918828892453732493) (lf 3342709) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16443220149) (lf 9150566937645734903848) (lf 16443220149) (lf 16443220149)) (node (lf 102762974726248130400518164) (lf 1157560356110778418) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1684415537923153974) (lf 9002812826777043746830) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 118207768879251) (lf 954849988058832926) (lf 118207768879251) (lf 118207768879251)) (node (lf 8389107757) (lf 7896026217641687826484) (lf 8389107757) (lf 8389107757)) (node (lf 1558312547588472923) (lf 5534653800828964536328) (lf 1558312547588472923) (lf 1558312547588472923)) (node (lf 1153060609606975676) (lf 135254024044564) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1319057) (lf 981897974504865859) (lf 1319057) (lf 1319057)) (node (lf 954875284611965060) (lf 8855401038958056620110) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 106390194915959185433296928) (lf 9224254817156718952456) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3277077) (lf 882796793812254758) (lf 3277077) (lf 3277077))) (node (node (lf 103365905588364) (lf 7896017195049270280216) (lf 103365905588364) (lf 103365905588364)) (node (lf 12249124504285802504204) (lf 141296640311308) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 909419) (lf 882782500026875916) (lf 909419) (lf 909419)) (node (lf 3293511) (lf 1108000970208362564) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 40134926016521) (lf 3539287) (lf 9224416980828165046342) (lf 40134926016521)) (node (lf 3288719405) (lf 9371909845535072895004) (lf 3288719405) (lf 3288719405)) (node (lf 114912858267791) (lf 1157559254183215118) (lf 114912858267791) (lf 114912858267791)) (node (lf 13503584176538449985582) (lf 9076842996352382992396) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 113261375897743) (lf 3416479) (lf 113261375897743) (lf 113261375897743)) (node (lf 135802505322663) (lf 9371864818334892130348) (lf 135802505322663) (lf 135802505322663)) (node (lf 12618104422856315822102) (lf 115462009528390) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 113643749955258445145505848) (lf 1098993767329726478) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 972878685320454294) (lf 927836086473351212) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12819325103) (lf 8855401025763917086774) (lf 12819325103) (lf 12819325103)) (node (lf 6241869853) (lf 9002650693891923230728) (lf 6241869853) (lf 6241869853)) (node (lf 1056889) (lf 8560090973405255712790) (lf 1056889) (lf 1056889))) (node (node (lf 100617059377319) (lf 1135043453861691459) (lf 100617059377319) (lf 100617059377319)) (node (lf 1646665) (lf 9298239996915272777818) (lf 1646665) (lf 1646665)) (node (lf 1990885) (lf 7231763265011608305676) (lf 1990885) (lf 1990885)) (node (lf 3162407) (lf 1098969576329019430) (lf 3162407) (lf 3162407)))) (node (node (node (lf 756688309946753156) (lf 3342691) (lf 135254024044652) (lf 756688309946753156)) (node (lf 16174686377) (lf 9371864810638310735902) (lf 16174686377) (lf 16174686377)) (node (lf 14027448521) (lf 115459526672406) (lf 14027448521) (lf 14027448521)) (node (lf 16577880275) (lf 78072707710990) (lf 16577880275) (lf 16577880275))) (node (node (lf 7674638256168252850316) (lf 963849490866397200) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416639157) (lf 8043618181331607306286) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061571270) (lf 14094180462) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69827377979451) (lf 882787994900283412) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 119859250954386) (lf 1135002771931029550) (lf 119859250954386) (lf 119859250954386)) (node (lf 2105535) (lf 9371873833230728282170) (lf 2105535) (lf 2105535)) (node (lf 16980353181) (lf 8559964864919107715080) (lf 16980353181) (lf 16980353181)) (node (lf 3326211) (lf 1044950572338053142) (lf 3326211) (lf 3326211))) (node (node (lf 11879653543) (lf 6420241635954756255760) (lf 11879653543) (lf 11879653543)) (node (lf 128107668906183) (lf 1157516372826439688) (lf 128107668906183) (lf 128107668906183)) (node (lf 15503777959) (lf 7231799293808627335180) (lf 15503777959) (lf 15503777959)) (node (lf 3326251) (lf 891810590002561074) (lf 3326251) (lf 3326251)))) (node (node (node (lf 86321394720901) (lf 3309935) (lf 86321394720901) (lf 86321394720901)) (node (lf 64325255864371) (lf 9371765736944066543656) (lf 64325255864371) (lf 64325255864371)) (node (lf 981902380739747986) (lf 141298385141798) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 9298276040563618513108) (lf 945847190742679566) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1243039680132513813) (lf 1143997876692082712) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 138001394393267) (lf 9371873826633658515502) (lf 138001394393267) (lf 138001394393267)) (node (lf 14564384969) (lf 141303619682412) (lf 14564384969) (lf 14564384969)) (node (lf 9298289549712696230074) (lf 1044942872669356052) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10671546511) (lf 1080973869248479299) (lf 10671546511) (lf 10671546511)) (node (lf 11953868503918762827842) (lf 9150566955237920948296) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 14967038159) (lf 8560090965708674318344) (lf 14967038159) (lf 14967038159)) (node (lf 3293453) (lf 7231925408891845099558) (lf 3293453) (lf 3293453))) (node (node (lf 7181131787) (lf 9372080975723843518480) (lf 7181131787) (lf 7181131787)) (node (lf 15772377293) (lf 88520081440780) (lf 15772377293) (lf 15772377293)) (node (lf 136904835670185) (lf 7231925394598193938444) (lf 136904835670185) (lf 136904835670185)) (node (lf 3440961) (lf 1125997771565678642) (lf 3440961) (lf 3440961)))) (node (node (node (lf 25839664226315) (lf 3277175) (lf 25839664226315) (lf 25839664226315)) (node (lf 65424633258023) (lf 9372026945722454507560) (lf 65424633258023) (lf 65424633258023)) (node (lf 134705007206611) (lf 115461875572804) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905775308983) (lf 8560172033800502018062) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 100615985488019) (lf 1144001175226966046) (lf 100615985488019) (lf 100615985488019)) (node (lf 12685107357) (lf 9372026952319524274228) (lf 12685107357) (lf 12685107357)) (node (lf 138003542139091) (lf 7305541231908302716936) (lf 138003542139091) (lf 138003542139091)) (node (lf 2089087) (lf 7382859796) (lf 2089087) (lf 2089087))) (node (node (lf 12148088965) (lf 1144027563506122819) (lf 12148088965) (lf 12148088965)) (node (lf 1630279) (lf 9298140911126400680014) (lf 1630279) (lf 1630279)) (node (lf 2105567) (lf 9002902895471056437256) (lf 2105567) (lf 2105567)) (node (lf 3211543) (lf 945864784539598886) (lf 3211543) (lf 3211543))) (node (node (lf 4228243495) (lf 9371864807339775852568) (lf 4228243495) (lf 4228243495)) (node (lf 14832738501) (lf 1125988426924900364) (lf 14832738501) (lf 14832738501)) (node (lf 68727060930637) (lf 9224254819355742208012) (lf 68727060930637) (lf 68727060930637)) (node (lf 3424585) (lf 9224416979728653418564) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 1204357) (lf 3457357) (lf 1107993268392411204) (lf 1204357)) (node (lf 61026049777679) (lf 9372062965723380514840) (lf 61026049777679) (lf 61026049777679)) (node (lf 990906280989720716) (lf 747686058359308302) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 13429788193594314407980) (lf 9002902897670079692812) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 9961593097067841052682) (lf 3449251) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 101717107957911) (lf 7600842279266732589100) (lf 101717107957911) (lf 101717107957911)) (node (lf 990910679573217476) (lf 141300398391364) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 135805189939383) (lf 9224254820455253835790) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 963857191877664914) (lf 918826688061136936) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12684992669) (lf 9297996782744185028662) (lf 12684992669) (lf 12684992669)) (node (lf 138003676356819) (lf 9002641686692668473352) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578889919) (lf 7305658333195195957270) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 98967590600836) (lf 1080981565829988419) (lf 98967590600836) (lf 98967590600836)) (node (lf 1468220762355195970) (lf 9372062995410194464846) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 1810593) (lf 1108000966181830664) (lf 1810593) (lf 1810593)) (node (lf 3424537) (lf 9076689888258703278118) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1188989886728962057) (lf 3375457) (lf 1098987168515080262) (lf 1188989886728962057)) (node (lf 3288670225) (lf 7527046288075924013086) (lf 3288670225) (lf 3288670225)) (node (lf 999913480378695822) (lf 141300532297748) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 111225898279995991730552880) (lf 1098955282677874700) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 26939175854089) (lf 702640711203520528) (lf 26939175854089) (lf 26939175854089)) (node (lf 9076653869361651925142) (lf 9372026947921477763116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441649815) (lf 141300532609094) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775456473) (lf 9003056021156922195982) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14698143901) (lf 1144008871808360492) (lf 14698143901) (lf 14698143901)) (node (lf 17114325175) (lf 9372062982216054931510) (lf 17114325175) (lf 17114325175)) (node (lf 6241755165) (lf 882780298318872584) (lf 6241755165) (lf 6241755165)) (node (lf 2105585) (lf 8560172038198548529174) (lf 2105585) (lf 2105585))) (node (node (lf 1035927981531660455) (lf 6862873421732043227152) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 57729259970569) (lf 9298276037806919712880) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 9002650696090946486284) (lf 16443580645) (lf 16443580645)) (node (lf 3326247) (lf 9224471006431507546150) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1006739467) (lf 3342697) (lf 1108019662845558900) (lf 1006739467)) (node (lf 168229171789875) (lf 7379481348182792060968) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027432081) (lf 1157559254720086038) (lf 14027432081) (lf 14027432081)) (node (lf 9224480056519836713138) (lf 7231799294908138962958) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161207443) (lf 1143993478645571600) (lf 14161207443) (lf 14161207443)) (node (lf 12416622745) (lf 7600959373956556062766) (lf 12416622745) (lf 12416622745)) (node (lf 9076798001593970114710) (lf 141303754670198) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13946297033705294348346) (lf 1098969576328445972) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 85837127663781805736230924) (lf 1116992771199623222) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1515697) (lf 9298239979323086733370) (lf 1515697) (lf 1515697)) (node (lf 6376087583) (lf 6567788562548890320904) (lf 6376087583) (lf 6376087583)) (node (lf 3514795) (lf 1126015365630869526) (lf 3514795) (lf 3514795))) (node (node (lf 128104447402121) (lf 7527055287578597376016) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906181) (lf 115457848778760) (lf 128107668906181) (lf 128107668906181)) (node (lf 62129453998121) (lf 675616917301673996) (lf 62129453998121) (lf 62129453998121)) (node (lf 3162419) (lf 115460667179058) (lf 3162419) (lf 3162419)))) (node (node (node (lf 95118293049477) (lf 3457393) (lf 95118293049477) (lf 95118293049477)) (node (lf 11363716799950966136852) (lf 8043681228427855724584) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 48933972254741) (lf 115460667613234) (lf 48933972254741) (lf 48933972254741)) (node (lf 9298276040562678857908) (lf 9076545759876487626766) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 47832447049751) (lf 963856087936163868) (lf 47832447049751) (lf 47832447049751)) (node (lf 16845856947) (lf 9298140893534214635566) (lf 16845856947) (lf 16845856947)) (node (lf 14564368537) (lf 137449758998638) (lf 14564368537) (lf 14564368537)) (node (lf 68727732019261) (lf 115462009045012) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 270367) (lf 981896874993221699) (lf 270367) (lf 270367)) (node (lf 125907840344261) (lf 9372062992111659581512) (lf 125907840344261) (lf 125907840344261)) (node (lf 17114587295) (lf 9224173752363426136072) (lf 17114587295) (lf 17114587295)) (node (lf 3375377) (lf 9002812839971183280166) (lf 3375377) (lf 3375377))) (node (node (lf 1417261) (lf 8855148807692109463576) (lf 1417261) (lf 1417261)) (node (lf 15705260236) (lf 115459526590476) (lf 15705260236) (lf 15705260236)) (node (lf 9150666052579047833768) (lf 801717706868277260) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3227973) (lf 9002902928456405270596) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 13221568645) (lf 3457359) (lf 115462009356358) (lf 13221568645)) (node (lf 855780697969049742) (lf 7600770212876601507868) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 61028197523471) (lf 141301338193934) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856929871) (lf 115458117042188) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 113810124972175) (lf 3219847) (lf 113810124972175) (lf 113810124972175)) (node (lf 105015642841255) (lf 9371765739143089799212) (lf 105015642841255) (lf 105015642841255)) (node (lf 1098999269854716100) (lf 1157560357318737988) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 9150697582724241866934) (lf 891790798927478798) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1253401) (lf 1116985074618228776) (lf 1253401) (lf 1253401)) (node (lf 4228309039) (lf 9371846809433940754486) (lf 4228309039) (lf 4228309039)) (node (lf 1794259) (lf 5534662808028219293704) (lf 1794259) (lf 1794259)) (node (lf 1153061709118619838) (lf 747680008897871894) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 125356406571140) (lf 1080983764853276739) (lf 125356406571140) (lf 125356406571140)) (node (lf 127008023060679) (lf 9372026969911710318676) (lf 127008023060679) (lf 127008023060679)) (node (lf 2105553) (lf 1098953083654602760) (lf 2105553) (lf 2105553)) (node (lf 3375389) (lf 115459861889062) (lf 3375389) (lf 3375389)))) (node (node (node (lf 92919001325701) (lf 3514795) (lf 127557442568296) (lf 92919001325701)) (node (lf 11879702697) (lf 6715425577628246376478) (lf 11879702697) (lf 11879702697)) (node (lf 5436465169) (lf 17247862804) (lf 5436465169) (lf 5436465169)) (node (lf 140753663295664) (lf 675618010907705358) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 82209907429036952849055752) (lf 783705504496336912) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3825655861) (lf 6863008546213539004462) (lf 3825655861) (lf 3825655861)) (node (lf 122609976631447) (lf 1157560357452955718) (lf 122609976631447) (lf 122609976631447)) (node (lf 9445854497302812360920) (lf 1098956382189486094) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12550660243) (lf 918829986596020270) (lf 12550660243) (lf 12550660243)) (node (lf 516145) (lf 8855355991966666555450) (lf 516145) (lf 516145)) (node (lf 16980353243) (lf 74774038609928) (lf 16980353243) (lf 16980353243)) (node (lf 3219847) (lf 9076680872263355498518) (lf 3219847) (lf 3219847))) (node (node (lf 1384489) (lf 6420169578360718196752) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485861384) (lf 141302814277665) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2007269) (lf 882782497342128140) (lf 2007269) (lf 2007269)) (node (lf 3506473) (lf 882803390747803698) (lf 3506473) (lf 3506473)))) (node (node (node (lf 24740957921293) (lf 3260781) (lf 1108013059601694824) (lf 24740957921293)) (node (lf 133603213615283) (lf 8855220874082240544808) (lf 133603213615283) (lf 133603213615283)) (node (lf 120410953392339) (lf 1157532867514368038) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528305913909) (lf 675618016813301774) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 29139004497941) (lf 927825091357073432) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622809) (lf 9371846805035894243374) (lf 16711622809) (lf 16711622809)) (node (lf 5973401625) (lf 141302814310504) (lf 5973401625) (lf 5973401625)) (node (lf 140204578857147) (lf 115460666703892) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 34636696838159) (lf 927843783054745658) (lf 34636696838159) (lf 34636696838159)) (node (lf 2105521) (lf 9372080998813587701818) (lf 2105521) (lf 2105521)) (node (lf 8523604047) (lf 747672312182259720) (lf 8523604047) (lf 8523604047)) (node (lf 3211529) (lf 82470754942998) (lf 3211529) (lf 3211529))) (node (node (lf 15637881001) (lf 9371729694952907980816) (lf 15637881001) (lf 15637881001)) (node (lf 7969930299079227113608) (lf 88519813726216) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1621357445551554600) (lf 7231871351402665394188) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3309875) (lf 1126015367509917746) (lf 3309875) (lf 3309875)))) (node (node (node (lf 774704907479523460) (lf 3178869) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 134702859460787) (lf 8855401018067335692328) (lf 134702859460787) (lf 134702859460787)) (node (lf 64327135043605) (lf 141299190431794) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440148023) (lf 945853787812544526) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1252047979033116695) (lf 774706001822973982) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4094074909) (lf 9372026949020989390894) (lf 4094074909) (lf 4094074909)) (node (lf 1794139) (lf 1157562559697469558) (lf 1794139) (lf 1794139)) (node (lf 114852675792886373586534460) (lf 127557442535444) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319071) (lf 1144026463994478659) (lf 1319071) (lf 1319071)) (node (lf 117111747289221) (lf 9372026965513663807564) (lf 117111747289221) (lf 117111747289221)) (node (lf 778321) (lf 882780301003620360) (lf 778321) (lf 778321)) (node (lf 3490065) (lf 945863685027954726) (lf 3490065) (lf 3490065))) (node (node (lf 11068532865974057410572) (lf 9371720692151699734552) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 59928551661581) (lf 88520082161676) (lf 59928551661581) (lf 59928551661581)) (node (lf 8255283307) (lf 7305793435686459179020) (lf 8255283307) (lf 8255283307)) (node (lf 3211591) (lf 115461875138628) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1122313) (lf 3473749) (lf 1126015368852095046) (lf 1122313)) (node (lf 855780697969049742) (lf 9297942725255005323292) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 100949364644900102929432590) (lf 141296774512654) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826438094895) (lf 1126015364959780876) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 113260302041231) (lf 3342715) (lf 113260302041231) (lf 113260302041231)) (node (lf 135801968418983) (lf 9371783753541599313964) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426780905495) (lf 1157562556342026308) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528440393833) (lf 1044950571801182222) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 84628054252200188107194376) (lf 837764093187670060) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 8523341871) (lf 9371873831031705026614) (lf 8523341871) (lf 8523341871)) (node (lf 6241869909) (lf 7305550239107557474312) (lf 6241869909) (lf 6241869909)) (node (lf 2105473) (lf 7231925400095752077334) (lf 2105473) (lf 2105473))) (node (node (lf 161631296618535) (lf 1117024657037197379) (lf 161631296618535) (lf 161631296618535)) (node (lf 126457663258823) (lf 9372026971011221946454) (lf 126457663258823) (lf 126457663258823)) (node (lf 23757406274) (lf 639588114242846732) (lf 23757406274) (lf 23757406274)) (node (lf 3359007) (lf 1044926380397887526) (lf 3359007) (lf 3359007)))) (node (node (node (lf 110511187435657) (lf 3228003) (lf 1126027464285306984) (lf 110511187435657)) (node (lf 11879686289) (lf 8855274911780210950174) (lf 11879686289) (lf 11879686289)) (node (lf 5436416017) (lf 141303753916436) (lf 5436416017) (lf 5436416017)) (node (lf 16443662547) (lf 891790796242714638) (lf 16443662547) (lf 16443662547))) (node (node (lf 114908697043081) (lf 918813493921603600) (lf 114908697043081) (lf 114908697043081)) (node (lf 8120639541) (lf 9150404811357684154414) (lf 8120639541) (lf 8120639541)) (node (lf 135804653068487) (lf 14094180460) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445854496202495295672) (lf 9076897040647423164430) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 102265185861778) (lf 981880382318731310) (lf 102265185861778) (lf 102265185861778)) (node (lf 1564857) (lf 8043708259921224646714) (lf 1564857) (lf 1564857)) (node (lf 14832803997) (lf 7231799291609604079624) (lf 14832803997) (lf 14832803997)) (node (lf 3285391) (lf 891795196839772182) (lf 3285391) (lf 3285391))) (node (node (lf 10920724719606218145800) (lf 6346391609265000529936) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 110514274869385) (lf 725157614459142152) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257831) (lf 1125976880844013580) (lf 15638257831) (lf 15638257831)) (node (lf 3244331) (lf 9224254840246463135794) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9887652997286160605194) (lf 3211631) (lf 137447141654636) (lf 9887652997286160605194)) (node (lf 1089973376486105234) (lf 7379517376979811090472) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 120410953375891) (lf 1157552658723962918) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905641205941) (lf 6567788565847425204238) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1243022086335823893) (lf 1080947480969371672) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 8254906427) (lf 8855364992568851546158) (lf 8254906427) (lf 8254906427)) (node (lf 8120901705) (lf 1157562558757945448) (lf 8120901705) (lf 8120901705)) (node (lf 9372081034555501134010) (lf 1125997771565187092) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 10551960982613844549654) (lf 1144016568389754938) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 581699) (lf 8855401035659521736776) (lf 581699) (lf 581699)) (node (lf 14967070927) (lf 7231925392399170682888) (lf 14967070927) (lf 14967070927)) (node (lf 3326217) (lf 1107967979624972310) (lf 3326217) (lf 3326217))) (node (node (lf 3959808011) (lf 7896125277042280857616) (lf 3959808011) (lf 3959808011)) (node (lf 8560262142083443753096) (lf 1157559253780561928) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 128108474212521) (lf 9002758782482003574796) (lf 128108474212521) (lf 128108474212521)) (node (lf 3522871) (lf 1098976173398786098) (lf 3522871) (lf 3522871)))) (node (node (node (lf 918828892453707908) (lf 3211639) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1098981675520925874) (lf 9298140890235679752232) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 119311307530437) (lf 1157562555134066738) (lf 119311307530437) (lf 119311307530437)) (node (lf 1684412239320891446) (lf 9076599803072016171022) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 100615985504407) (lf 963857187447791646) (lf 100615985504407) (lf 100615985504407)) (node (lf 8389107741) (lf 9371765743541136310324) (lf 8389107741) (lf 8389107741)) (node (lf 1558312547588472923) (lf 6124949611188743929864) (lf 1558312547588472923) (lf 1558312547588472923)) (node (lf 9445872513900345000124) (lf 137453047332884) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12148121769) (lf 1080977167783411779) (lf 12148121769) (lf 12148121769)) (node (lf 1026932878649892996) (lf 9150548944137946316878) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1827037) (lf 945864782526332936) (lf 1827037) (lf 1827037)) (node (lf 3293461) (lf 9002893904764476096550) (lf 3293461) (lf 3293461))) (node (node (lf 1433647) (lf 8855256894083166552088) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114897932) (lf 1098966829160628236) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1007723) (lf 882782500161093644) (lf 1007723) (lf 1007723)) (node (lf 3342663) (lf 1126015368717877316) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 40134926082057) (lf 3359067) (lf 108859034009670) (lf 40134926082057)) (node (lf 3288719377) (lf 9372026939125384740892) (lf 3288719377) (lf 3288719377)) (node (lf 14966972615) (lf 1157560353694859278) (lf 14966972615) (lf 14966972615)) (node (lf 1974385) (lf 9224416948942327840780) (lf 1974385) (lf 1974385))) (node (node (lf 1187857) (lf 3473789) (lf 1187857) (lf 1187857)) (node (lf 135802505322647) (lf 8855364991469339918380) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311441748167) (lf 141301338652742) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955257345633878072) (lf 1108000966584483854) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 7969822190145161576584) (lf 981879282807103532) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12819325087) (lf 9298122883533751631926) (lf 12819325087) (lf 12819325087)) (node (lf 6241820749) (lf 9076437670186895654920) (lf 6241820749) (lf 6241820749)) (node (lf 1056881) (lf 801723204292198422) (lf 1056881) (lf 1056881))) (node (node (lf 127005338443943) (lf 1144050653250650179) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729259987013) (lf 9372026973210245202010) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925351) (lf 7305550241306580729868) (lf 1925351) (lf 1925351)) (node (lf 3211559) (lf 1107976775717978150) (lf 3211559) (lf 3211559)))) (node (node (node (lf 900803498022609028) (lf 3178857) (lf 137453047332972) (lf 900803498022609028)) (node (lf 16174686353) (lf 8855401012569777553438) (lf 16174686353) (lf 16174686353)) (node (lf 16174948559) (lf 141301338259478) (lf 16174948559) (lf 16174948559)) (node (lf 16577880243) (lf 1098956382188765198) (lf 16577880243) (lf 16577880243))) (node (node (lf 7674638256168252850312) (lf 981863889644314640) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416639145) (lf 8855274920576303972398) (lf 12416639145) (lf 12416639145)) (node (lf 8191327264458147414166) (lf 14093918318) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727731871803) (lf 115458787426324) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 119859250970770) (lf 1144009971319988270) (lf 119859250970770) (lf 119859250970770)) (node (lf 1548473) (lf 8855419042361449857082) (lf 1548473) (lf 1548473)) (node (lf 1826911) (lf 675614718278418440) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 115458788130838) (lf 3350935) (lf 3350935))) (node (node (lf 12416524455) (lf 7600833256674315042832) (lf 12416524455) (lf 12416524455)) (node (lf 119310502125705) (lf 1157532865501102088) (lf 119310502125705) (lf 119310502125705)) (node (lf 1108013067185733798) (lf 7305586270103599759372) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3375405) (lf 891810590136778802) (lf 3375405) (lf 3375405)))) (node (node (node (lf 112709673787525) (lf 3342703) (lf 112709673787525) (lf 112709673787525)) (node (lf 64325524299827) (lf 8043618178033072422952) (lf 64325524299827) (lf 64325524299827)) (node (lf 1089988771796639890) (lf 1157559255793827878) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 9298276040563618513076) (lf 8560036925811680657422) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1237015) (lf 774704902311346204) (lf 1237015) (lf 1237015)) (node (lf 16845873339) (lf 8855401021365870575662) (lf 16845873339) (lf 16845873339)) (node (lf 16711885015) (lf 141303753916524) (lf 16711885015) (lf 16711885015)) (node (lf 9372076526007534436538) (lf 107759387836436) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 12819095695) (lf 1117002666804314179) (lf 12819095695) (lf 12819095695)) (node (lf 1459208065542299714) (lf 9298140907827865796680) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 17114587351) (lf 801715507710803976) (lf 17114587351) (lf 17114587351)) (node (lf 3162383) (lf 7305712385186817523750) (lf 3162383) (lf 3162383))) (node (node (lf 1342130966965370924) (lf 6346382606463792283672) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 15772377295) (lf 141296639574028) (lf 15772377295) (lf 15772377295)) (node (lf 9150666052579048063176) (lf 7305712370893166362636) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3473729) (lf 945864786552864836) (lf 3473729) (lf 3473729)))) (node (node (node (lf 25840603766799) (lf 3309943) (lf 25840603766799) (lf 25840603766799)) (node (lf 65424633258007) (lf 9298275998224501112872) (lf 65424633258007) (lf 65424633258007)) (node (lf 134704470319301) (lf 115461875310660) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204310421687) (lf 882783599538503694) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 118208171532435) (lf 774711499381112872) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980091067) (lf 9372080995515052818484) (lf 16980091067) (lf 16980091067)) (node (lf 14832853203) (lf 945832896688652296) (lf 14832853203) (lf 14832853203)) (node (lf 69827243729007) (lf 134148204118036) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 15369412777) (lf 1080980466318344259) (lf 15369412777) (lf 15369412777)) (node (lf 47834058006599) (lf 9371927887421373104206) (lf 47834058006599) (lf 47834058006599)) (node (lf 1826977) (lf 1044950571398529032) (lf 1826977) (lf 1826977)) (node (lf 3277079) (lf 8560181054193896308774) (lf 3277079) (lf 3277079))) (node (node (lf 3154436111) (lf 9371873814539030609944) (lf 3154436111) (lf 3154436111)) (node (lf 13758931085) (lf 1157562552583929868) (lf 13758931085) (lf 13758931085)) (node (lf 68727060930605) (lf 945864782794768396) (lf 68727060930605) (lf 68727060930605)) (node (lf 3457353) (lf 107759522381892) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 1196164) (lf 3490125) (lf 1126007667170328644) (lf 1196164)) (node (lf 61027123585039) (lf 9372080980121890029592) (lf 61027123585039) (lf 61027123585039)) (node (lf 1695823) (lf 1157516373229092878) (lf 1695823) (lf 1695823)) (node (lf 13429734148749316948012) (lf 9076689873965052117004) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 9961593105863934074890) (lf 3473785) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 135802102669491) (lf 8855220876281263800364) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098999269854716114) (lf 107759522054177) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 9372063017957968363734) (lf 945864782928986126) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 963870386017198226) (lf 927833887450095656) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 16980091053) (lf 9371783759039157452854) (lf 16980091053) (lf 16980091053)) (node (lf 16846151899) (lf 9076428662987640897544) (lf 16846151899) (lf 16846151899)) (node (lf 140204578693311) (lf 945847191279550486) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 125356406571176) (lf 1117010363385823299) (lf 125356406571176) (lf 125356406571176)) (node (lf 1468220762757849154) (lf 9372081009808703979598) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 1777873) (lf 1126015364691345416) (lf 1777873) (lf 1777873)) (node (lf 3473689) (lf 9224263840848648126502) (lf 3473689) (lf 3473689)))) (node (node (node (lf 84122371432581) (lf 3408225) (lf 1107994367904038982) (lf 84122371432581)) (node (lf 7583703081) (lf 7379481342685233922078) (lf 7583703081) (lf 7583703081)) (node (lf 1712209) (lf 14094180372) (lf 1712209) (lf 1712209)) (node (lf 111225898279994892218925104) (lf 1107962482066833420) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 44531361882121) (lf 711647910458277904) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076626847213796245654) (lf 9372062976718496792620) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415255) (lf 108862456578118) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905775456441) (lf 9076842997451894620174) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12550643859) (lf 819750794189783086) (lf 12550643859) (lf 12550643859)) (node (lf 12819226783) (lf 9372080996614564446262) (lf 12819226783) (lf 12819226783)) (node (lf 8389369885) (lf 891787497707831304) (lf 8389369885) (lf 8389369885)) (node (lf 3162371) (lf 882787997585014806) (lf 3162371) (lf 3162371))) (node (node (lf 126455515512999) (lf 7526956208386795044880) (lf 126455515512999) (lf 126455515512999)) (node (lf 99135754527527676485877828) (lf 9372063014101892137072) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241477) (lf 9076437672385918910476) (lf 15638241477) (lf 15638241477)) (node (lf 3408169) (lf 7305793456577180106802) (lf 3408169) (lf 3408169)))) (node (node (node (lf 106507) (lf 3178861) (lf 1126034061355073652) (lf 106507)) (node (lf 168229171806259) (lf 7600842277067709333544) (lf 168229171806259) (lf 168229171806259)) (node (lf 16174948553) (lf 1157560354231730198) (lf 16174948553) (lf 16174948553)) (node (lf 2007157) (lf 7305586271203111387150) (lf 2007157) (lf 2007157))) (node (node (lf 1466515) (lf 711652308504789016) (lf 1466515) (lf 1466515)) (node (lf 16711622837) (lf 7896107279136445759534) (lf 16711622837) (lf 16711622837)) (node (lf 1777753) (lf 137453047652474) (lf 1777753) (lf 1777753)) (node (lf 13946306040904549089338) (lf 1125991174495322132) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 14832345229) (lf 1135007169977540662) (lf 14832345229) (lf 14832345229)) (node (lf 1515681) (lf 9372026955618059157562) (lf 1515681) (lf 1515681)) (node (lf 6376054863) (lf 7231871349203642138632) (lf 6376054863) (lf 6376054863)) (node (lf 3547567) (lf 1044917584304865302) (lf 3547567) (lf 3547567))) (node (node (lf 11879653513) (lf 7822203192758487072784) (lf 11879653513) (lf 11879653513)) (node (lf 119310502109321) (lf 141301338144776) (lf 119310502109321) (lf 119310502109321)) (node (lf 66527500509225) (lf 9076473701182937939980) (lf 66527500509225) (lf 66527500509225)) (node (lf 3195187) (lf 115460667195442) (lf 3195187) (lf 3195187)))) (node (node (node (lf 112710479093893) (lf 3482023) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416622771) (lf 9371846801737359360040) (lf 12416622771) (lf 12416622771)) (node (lf 64327672045637) (lf 141301338488882) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023543) (lf 9224119712466432475150) (lf 2023543) (lf 2023543))) (node (node (lf 1252030385236410391) (lf 1080949679992627228) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 1126004373065261234) (lf 9371927869829187059758) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 16711885001) (lf 141304022384750) (lf 16711885001) (lf 16711885001)) (node (lf 68727329366077) (lf 1044943972181000212) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270365) (lf 1080976068271767619) (lf 270365) (lf 270365)) (node (lf 112713432342661) (lf 9372081006510169096264) (lf 112713432342661) (lf 112713432342661)) (node (lf 9371950412022486253726) (lf 7305793433487435923464) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3408145) (lf 9076599816266155704358) (lf 3408145) (lf 3408145))) (node (node (lf 7315267629) (lf 7379454317788934766616) (lf 7315267629) (lf 7315267629)) (node (lf 15705260238) (lf 141301338177548) (lf 15705260238) (lf 15705260238)) (node (lf 9150666052578913616040) (lf 9002812825677532119052) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3293509) (lf 9076689904751377694788) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1155205) (lf 3539279) (lf 115462009372742) (lf 1155205)) (node (lf 104465417232550) (lf 9371720694350722990108) (lf 104465417232550) (lf 104465417232550)) (node (lf 12322920488879407095878) (lf 1044923633766301710) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 69826572574799) (lf 115458117058572) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113811198713999) (lf 3244411) (lf 113811198713999) (lf 113811198713999)) (node (lf 105015642841239) (lf 7527109346167288709164) (lf 105015642841239) (lf 105015642841239)) (node (lf 1761367) (lf 1126007667169984545) (lf 1761367) (lf 1761367)) (node (lf 9372063017957162926262) (lf 9002902898769591320590) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 13745439023113) (lf 1134999473396146216) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228309023) (lf 9371864823832450269238) (lf 4228309023) (lf 4228309023)) (node (lf 16846119123) (lf 6124958618387998687240) (lf 16846119123) (lf 16846119123)) (node (lf 9445881521099733975230) (lf 9002758787979561713686) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1368103) (lf 1117012562409111619) (lf 1368103) (lf 1368103)) (node (lf 127008023109831) (lf 9372081013107238862932) (lf 127008023109831) (lf 127008023109831)) (node (lf 1712289) (lf 1125974681821478920) (lf 1712289) (lf 1712289)) (node (lf 3391773) (lf 1098993768940339238) (lf 3391773) (lf 3391773)))) (node (node (node (lf 110511187370117) (lf 3539297) (lf 127557442584680) (lf 110511187370117)) (node (lf 11879702673) (lf 7896017198347805163550) (lf 11879702673) (lf 11879702673)) (node (lf 7583965261) (lf 10805428244) (lf 7583965261) (lf 7583965261)) (node (lf 1153054011328954544) (lf 747675606019375118) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 79724190736521) (lf 810727102260609040) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825655833) (lf 7600878309163263246382) (lf 3825655833) (lf 3825655833)) (node (lf 135804116164807) (lf 1157562556476244038) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445854497302812360888) (lf 1107963581578444814) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14698143891) (lf 927837185984978990) (lf 14698143891) (lf 14698143891)) (node (lf 499761) (lf 9298077849736501100602) (lf 499761) (lf 499761)) (node (lf 14832853149) (lf 1125974681820758024) (lf 14832853149) (lf 14832853149)) (node (lf 3227907) (lf 9224254824853300346902) (lf 3227907) (lf 3227907))) (node (node (lf 26940786663433) (lf 7600761199080276983824) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455614661) (lf 17247862817) (lf 114912455614661) (lf 114912455614661)) (node (lf 1876165) (lf 891789696731086860) (lf 1876165) (lf 1876165)) (node (lf 3522857) (lf 882803390882021426) (lf 3522857) (lf 3522857)))) (node (node (node (lf 42333143965709) (lf 3309933) (lf 1126027458379612264) (lf 42333143965709)) (node (lf 837769598330101906) (lf 9150368779262130241576) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 118211795902611) (lf 1157533967026012198) (lf 118211795902611) (lf 118211795902611)) (node (lf 1675407239156768820) (lf 9002686725987477143566) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 46731190542357) (lf 954846689523949592) (lf 46731190542357) (lf 46731190542357)) (node (lf 1531963) (lf 9298077843139431333934) (lf 1531963) (lf 1531963)) (node (lf 5973385289) (lf 141302814326888) (lf 5973385289) (lf 5973385289)) (node (lf 140204578791611) (lf 1044932977064558612) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 52228882882575) (lf 981886979388497978) (lf 52228882882575) (lf 52228882882575)) (node (lf 2105505) (lf 9371864833728054919240) (lf 2105505) (lf 2105505)) (node (lf 6375989279) (lf 9002758780282980319240) (lf 6375989279) (lf 6375989279)) (node (lf 3227913) (lf 1107967979624955926) (lf 3227913) (lf 3227913))) (node (node (lf 15637749897) (lf 9371765723749927010320) (lf 15637749897) (lf 15637749897)) (node (lf 8560226109437932765320) (lf 141296371859464) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1621361843598065704) (lf 7305658327697637818380) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3326259) (lf 1044932977467654194) (lf 3326259) (lf 3326259)))) (node (node (node (lf 918820095555379332) (lf 3277173) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16443154611) (lf 9150548923247225389096) (lf 16443154611) (lf 16443154611)) (node (lf 12544308438262711230532) (lf 141299190448178) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 69826975031351) (lf 8560090969007209201678) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 87421443301523) (lf 783713201077731358) (lf 87421443301523) (lf 87421443301523)) (node (lf 8389107765) (lf 9372062977818008420398) (lf 8389107765) (lf 8389107765)) (node (lf 1558312547588472923) (lf 5239505895649074839560) (lf 1558312547588472923) (lf 1558312547588472923)) (node (lf 139105067245789) (lf 14093746196) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1319069) (lf 954876376337989699) (lf 1319069) (lf 1319069)) (node (lf 125907840311429) (lf 9372062994310682837068) (lf 125907840311429) (lf 125907840311429)) (node (lf 761937) (lf 882780301137838088) (lf 761937) (lf 761937)) (node (lf 3522833) (lf 8560172046994641551398) (lf 3522833) (lf 3522833))) (node (node (lf 11879686285) (lf 9297942723055982067736) (lf 11879686285) (lf 11879686285)) (node (lf 12249124504285802504260) (lf 141296640294924) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 893035) (lf 945863683283124236) (lf 893035) (lf 893035)) (node (lf 3227975) (lf 115461875155012) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 22541666230281) (lf 3359063) (lf 1044943972449714246) (lf 22541666230281)) (node (lf 104465350049934) (lf 9371765730346996776988) (lf 104465350049934) (lf 104465350049934)) (node (lf 14027448519) (lf 88520216395790) (lf 14027448519) (lf 14027448519)) (node (lf 13503584177088541573166) (lf 1044912086746726412) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 113261375783055) (lf 3375485) (lf 113261375783055) (lf 113261375783055)) (node (lf 135801968418967) (lf 7600977387255553949740) (lf 135801968418967) (lf 135801968418967)) (node (lf 12618104422856315822150) (lf 115462009045025) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 66528306077785) (lf 115458251259918) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 828750302635278472) (lf 900814488306475052) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8523341855) (lf 9371900852629469298742) (lf 8523341855) (lf 8523341855)) (node (lf 6241869901) (lf 945833996200296456) (lf 6241869901) (lf 6241869901)) (node (lf 1056895) (lf 7305712376390724501526) (lf 1056895) (lf 1056895))) (node (node (lf 161631833489447) (lf 1135039055815114819) (lf 161631833489447) (lf 161631833489447)) (node (lf 126458200129735) (lf 9372062999808240975958) (lf 126458200129735) (lf 126458200129735)) (node (lf 1892581) (lf 6124958620587021942796) (lf 1892581) (lf 1892581)) (node (lf 3408159) (lf 9224416963235979001894) (lf 3408159) (lf 3408159)))) (node (node (node (lf 110512261177481) (lf 3260771) (lf 14093762668) (lf 110512261177481)) (node (lf 16174686381) (lf 7600959365160463040542) (lf 16174686381) (lf 16174686381)) (node (lf 7583965201) (lf 141304022384660) (lf 7583965201) (lf 7583965201)) (node (lf 16443662515) (lf 115458250539022) (lf 16443662515) (lf 16443662515))) (node (node (lf 6493974569610265067656) (lf 927820693310562320) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 8120639529) (lf 7527109347266800336942) (lf 8120639529) (lf 8120639529)) (node (lf 122609976533143) (lf 17248698476) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056315) (lf 9224470993237368012814) (lf 2056315) (lf 2056315))) (node (node (lf 119857371906194) (lf 1080959575597277230) (lf 119857371906194) (lf 119857371906194)) (node (lf 1564849) (lf 8855364999165921312826) (lf 1564849) (lf 1564849)) (node (lf 16980353229) (lf 7305586267904576503816) (lf 16980353229) (lf 16980353229)) (node (lf 3293443) (lf 891795196973989910) (lf 3293443) (lf 3293443))) (node (node (lf 89464347826477860678582280) (lf 7379409277394614468624) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128107132035271) (lf 1157503178686709768) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781959) (lf 6124994649384040972300) (lf 16577781959) (lf 16577781959)) (node (lf 3260715) (lf 945864785344905266) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9887797121270329483274) (lf 3244399) (lf 1126035154961088622) (lf 9887797121270329483274)) (node (lf 1089973376620322962) (lf 8855256902879259574312) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 133605092909203) (lf 141298385125414) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905641074869) (lf 7231871352502177021966) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1243039678521868309) (lf 1116976278525206552) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 8254873651) (lf 9150512897748741242926) (lf 8254873651) (lf 8254873651)) (node (lf 8120901657) (lf 10805428332) (lf 8120901657) (lf 8120901657)) (node (lf 9372081034555501002938) (lf 891820483057057812) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 10551960982613844549646) (lf 927851479636181059) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 1613893) (lf 9150548940839411433544) (lf 1613893) (lf 1613893)) (node (lf 17114587355) (lf 7305712368694143107080) (lf 17114587355) (lf 17114587355)) (node (lf 3178765) (lf 1125982378402889750) (lf 3178765) (lf 3178765))) (node (node (lf 7181131823) (lf 9371864802941729341456) (lf 7181131823) (lf 7181131823)) (node (lf 14698537165) (lf 1157562552315494408) (lf 14698537165) (lf 14698537165)) (node (lf 136905372803273) (lf 9076545758776975998988) (lf 136905372803273) (lf 136905372803273)) (node (lf 3350935) (lf 1098976173398802482) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7527046286980976582788) (lf 3228023) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1499191) (lf 9371927866530652176424) (lf 1499191) (lf 1499191)) (node (lf 134704738771155) (lf 1157533969039278148) (lf 134704738771155) (lf 134704738771155)) (node (lf 1684415537855774774) (lf 7305793436785970806798) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 118208171548823) (lf 1080950779504255006) (lf 118208171548823) (lf 118208171548823)) (node (lf 12685107381) (lf 9297996781644673400884) (lf 12685107381) (lf 12685107381)) (node (lf 190223699640411) (lf 6567671468958578475016) (lf 190223699640411) (lf 190223699640411)) (node (lf 1153060609606779068) (lf 127550731649044) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 11611218053) (lf 1117005965339246659) (lf 11611218053) (lf 11611218053)) (node (lf 1026937276696404100) (lf 9298122896727891165262) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1827033) (lf 891787500258377736) (lf 1827033) (lf 1827033)) (node (lf 3326229) (lf 9076680881059448520742) (lf 3326229) (lf 3326229))) (node (node (lf 3288719399) (lf 9371765728147973521432) (lf 3288719399) (lf 3288719399)) (node (lf 14027432133) (lf 1157559254048997388) (lf 14027432133) (lf 14027432133)) (node (lf 2056427) (lf 9002893890470824935436) (lf 2056427) (lf 2056427)) (node (lf 3375433) (lf 1044942873072304196) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1188972293469110281) (lf 3440987) (lf 1098987168515063878) (lf 1188972293469110281)) (node (lf 7583703087) (lf 9372062967922403770396) (lf 7583703087) (lf 7583703087)) (node (lf 13893165199) (lf 1157562552718147598) (lf 13893165199) (lf 13893165199)) (node (lf 62129856946281) (lf 76973196804108) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 9346855575561) (lf 3506557) (lf 9346855575561) (lf 9346855575561)) (node (lf 135801968320663) (lf 9371873825534146887724) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415315) (lf 1044943976006484038) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775554793) (lf 1126015365093998606) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 972878685320454280) (lf 1080958476085649452) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 17114325179) (lf 9371927874227233570870) (lf 17114325179) (lf 17114325179)) (node (lf 8389369941) (lf 9224011622776840503304) (lf 8389369941) (lf 8389369941)) (node (lf 2105599) (lf 801723204426416150) (lf 2105599) (lf 2105599))) (node (node (lf 127005875314855) (lf 1144052852273938499) (lf 127005875314855) (lf 127005875314855)) (node (lf 40136939708425) (lf 9298276025712291807322) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990887) (lf 945833996468731916) (lf 1990887) (lf 1990887)) (node (lf 3227943) (lf 1098969576329035814) (lf 3227943) (lf 3227943)))) (node (node (node (lf 900812294115631236) (lf 3211625) (lf 134154512400494) (lf 900812294115631236)) (node (lf 1466419) (lf 9372026940224896368670) (lf 1466419) (lf 1466419)) (node (lf 14027448465) (lf 1157552657650221078) (lf 14027448465) (lf 14027448465)) (node (lf 16846315731) (lf 1107963581577723918) (lf 16846315731) (lf 16846315731))) (node (node (lf 7674638256168252833928) (lf 1080943082922860560) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416639129) (lf 9150422825756193669166) (lf 12416639129) (lf 12416639129)) (node (lf 9076798002144061571222) (lf 17248698478) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69827243499579) (lf 891803990382395412) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1286173) (lf 1080962874132160564) (lf 1286173) (lf 1286173)) (node (lf 1548465) (lf 9150566947541339553850) (lf 1548465) (lf 1548465)) (node (lf 6376087639) (lf 9002686722688942260232) (lf 6376087639) (lf 6376087639)) (node (lf 3416479) (lf 115458788147222) (lf 3416479) (lf 3416479))) (node (node (lf 11342766217) (lf 7895981161854204739600) (lf 11342766217) (lf 11342766217)) (node (lf 128106595147913) (lf 891801246032773128) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 945838394515308556) (lf 1908841) (lf 1908841)) (node (lf 3391789) (lf 9002902918560800620594) (lf 3391789) (lf 3391789)))) (node (node (node (lf 95118293082253) (lf 3375473) (lf 95118293082253) (lf 95118293082253)) (node (lf 64324987412501) (lf 9297996775047603634216) (lf 64324987412501) (lf 64324987412501)) (node (lf 1089990970819895442) (lf 1157560355305472038) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 9298276040563618382004) (lf 747675610717143054) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 30238650343447) (lf 783712101566103580) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819325107) (lf 9150548926545760272430) (lf 12819325107) (lf 12819325107)) (node (lf 14564384921) (lf 141304022384748) (lf 14564384921) (lf 14564384921)) (node (lf 2072701) (lf 107759522054164) (lf 2072701) (lf 2072701))) (node (node (lf 14966579343) (lf 1135017065582231619) (lf 14966579343) (lf 14966579343)) (node (lf 1459212463588810818) (lf 9371927884122838220872) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 14967038111) (lf 801715507845021704) (lf 14967038111) (lf 14967038111)) (node (lf 3211535) (lf 945853789423157286) (lf 3211535) (lf 3211535))) (node (node (lf 1342130966160048138) (lf 7526974227183351070744) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 128657491869900) (lf 1157507577001721868) (lf 128657491869900) (lf 128657491869900)) (node (lf 9150666052579048063144) (lf 945853787678326796) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3522881) (lf 8560181070686570725444) (lf 3522881) (lf 3522881)))) (node (node (node (lf 43432789811215) (lf 3375481) (lf 43432789811215) (lf 43432789811215)) (node (lf 65424633159703) (lf 9372062974519473537064) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704738771141) (lf 141301338636356) (lf 134704738771141) (lf 134704738771141)) (node (lf 135805995245751) (lf 882783599672721422) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118209782145171) (lf 783718698635870248) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685058221) (lf 7600896327959819272246) (lf 12685058221) (lf 12685058221)) (node (lf 16846135515) (lf 8559919828922833928200) (lf 16846135515) (lf 16846135515)) (node (lf 69827243728991) (lf 137447141654548) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 12148121733) (lf 1117009263874179139) (lf 12148121733) (lf 12148121733)) (node (lf 12027664488512367419458) (lf 9150666037728258162766) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1810649) (lf 115457848606728) (lf 1810649) (lf 1810649)) (node (lf 3293463) (lf 891803992932794406) (lf 3293463) (lf 3293463))) (node (node (lf 7449468967) (lf 8855401009271242670104) (lf 7449468967) (lf 7449468967)) (node (lf 14832738445) (lf 88520215658510) (lf 14832738445) (lf 14832738445)) (node (lf 62129722466349) (lf 8560181039900245147660) (lf 62129722466349) (lf 62129722466349)) (node (lf 3490121) (lf 1107993268392394820) (lf 3490121) (lf 3490121)))))))
set_option maxRecDepth 524288 in
private def p38447 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31c09385fd05e643246368b0705ae1ba28b1c7210e3e458c5934b158e3e1c945918721164e16342c18b150bfa17ec5468b0f22fe45f48bb84050096018c03589cf142e05ac114852705ea45cc3b391838e7e1e3c0a1517f8e3e1c8c5928589069e0d2415c917f22d145f638f8723164a2c5c3908b270c921c945918b150bfa2a348be8bcb17aa1694332865b0b3e05d42ef517d8e3e1c8c5928b1709a21c8459386490e2a1a7444387430f56220c3a087690e4a2c8c58a85fb161e17f4546858d0b0645e48b9840506ca0f2466881b90cca05d452d51738096018c4e7816b22e52c5638f8723164a1c945918721164e1c545e78ccd077e0f248bc8b1510c61d04441917f22fa2c5c32484d10d3945f638f8723164a2f3c8bf8ccd077e0f246428ca507362524231917d09960e141af9181a11e1faa8bfc2b70572296c01c89f6a2fb2f3c66683bf07921c7c3928b2322f22c54431874111061c8c59287150b12160c34e917b8c8e123258ac71f0e4a2c8c38a858d0b0615ec313842f085610dc5878b15139e10140578424a2f3089c1148a5b006e273a8bbc71f0e4a2c8c3908b2706c62c3c2fd8bcf079233328bac22922e710dc0565171942e01ac0a450c98e3e1c8c5928721164e16242c186470c9243228b7c2f50a4e1a74376916d9102226c44c516ba2ce273c00b9169823e27da8b3c58d069e0d3403180be8fcf208c3f3516582ea2bd28acc079042542b6390871f164e1c8c5928b170c92456485651638a4e0bd40a14c35986a1a546154a33962a153c519516199d60b5c6385105a20a22028afc35d22bb16543f1888b106142b638f83430b060d3c0a48a17186642b400351598e3e456c8ac8a16a2b7160c1a783430291456638f8589069e0d241a180c7018209d408d8c3315ea03344fb50ad8e3e16241a78349215a002c58b811f019e27da8a2c63f2289455e66c81ff18ad45562d690898c6e42228a9c2e5026945460ad8136a29f16342c4801100120f52393c003004a1d2c393514d80461e6e3cd874b91161d2a8a5d0bd033145260028583069e0d0c09b914780b605228a2c7210e3e143c369514384f242ca8a0c4b1073144fe0648006a27b1c7c2b08590a2771c6c265853f0ae544ce2209132a273049c003513182de14bc898513782de0bec18c8350a26b08ac0f9513386c60f32898c5550b2144be2708486a25b10ec2aa91290b220f5c27083788c5f1c94223862ea2571c9431751298a5214ac1bc506b8b2a41ac0ef4a378c3e1862513ca37010201fc5134a37946e01f4562468f8c621a22345c68b0b3e1a3a893c6390d0d42e63a3882e8ef742e43bd512591362042403c2f30f87148c30081ed07ea1f0c4168806a24722343bd512189ce1aca88fc5a706ed44762ed86b4a23705c4886858906a11f4e0a282650f2222143e951198c72168a08bc171022d445e2708441222b0d8c1ea51138a6e1be2888c8590f6d443e32085a2823b05c4274811ca21b05c408e510b81121d843f751098112441e3cf876190f21d82882c89b0f1d440e38e86250fbb0cc443288670fb9440643c888ea1ff0ecc1c850fd8b5a168a87dc63d0b4543e62b98497104a205e450881690bf18f4346480b90be228440550f78f62211e4458846a1eb42f40ca50f38e5a43c64198594a1df1e843bec8590ef943b639287210e3e2e1c3088b8095131c845448acea1d71c94390871f15e22bb42fd8ad0a1d30d3419d820ea1cf16342c18007001a002420250e58b1a0d3c1a68063017542d631d90b4a1af435c1c150e390461fca870c04903fa078a86fc00f000d4346392872321a11cf639e87baa1bb1cf43d250db8f4a0e1c39e87f48ebf22343af50b3a1660662855c27b2156429286cc3550e4a1c8c2ee85df073606b41c1819521af1fcc41187a28e6b1f2c39a87338e66000a86ac00d000d434e0a5810a96431c9439185c50b8e2c82868c5c50b8e2e42867c3610e531f8c39490cd8e4e000a865c5eb0b2943262438b16a18f17cc83a50c5a0da0772861c01107fa0de2860c349068609d23b8c88b0ee118363068594a17f064c85ec5950f3a223441950bb840a066285cc88d0f8d427e2ca909f048d42de0088006a16b1c8c38f834906761a1c34484b3054142ce3ce872d0f8e091a858c0d1186542be2cb87250e4616342c485b3079a179a856c5890b06004c24650ab833242a683287c6a14f090c3e3872d0f3a065a852c27b048d20de41b85948eaf222c3ab50a384be42862ca8245213f20dc84ec8590f95426e0f29099a0da078284bc66f15dd42563368b84a1131c8c390826f0cb92a26392872121122a22849c7b30e5a1e740ca50918e4a1c8c38f8a7f14f21844527472f8e5e000a847c88b0fc54236391871f095e1a1a845c0af012d422639287210bfe18045755087833241f683e879c95132a242fd8a868e73165441c87378e721cdc00150858186001a841c009000d42061c3907f8fda41f6396872b8e56000a83dc595070e41e64199077911a1fb283ac59520d6078a3dac8790f691cc63989073906a1652555c7230e422aac56b864b15b141c62d0906f89621182836c59520d71ed4834c8791069419e3d99065911a1e72831c1ff188541860ff8ccea0bf1c8c390871f0d161a1c12485970cb941762dc8688a0b732fc0ff8c52a0b310cc11385c50c49) (ReplayFast.packedGroup 6 0x199643387fc8cbf19942cd865e900b022c57847fb869a0d240e8832f8016001a093c7250e461c8438f87150b12160c5938b23164a049c586843309aa17041978805142e2a3411185fd0c4e218c3a087fb139e296c1d649cf960e012c38f90ad13ee049c586858d069e0d3400a8019017e273a583c71f0e4a2c8c0938b0d08661c8c59285c10e422c9c50b8a8d0bfa1c5411188618c4e218439f87bf15eb0bcc0f64a178e3e1c945918723164a049c58685c10e422c9c583864b15ea285c58785fb199a2c56392872303022c5252dc3570919285e38f90ad13ee05a43928b23215e296c025806b00c6285c4e7822922e61d9c39f878f22c5296e857871f0e462c943908b27160e192c57a90ad13ee0ae43928b23024e2c342e084d5086616342c1840506ae05d41d68a5b1002089c0dc87470f5d2c1e38f8723164a42b44fb82b9100a1c945918127161a170426a84330e422c9c38a858d0b06336c34e85fb110e2c3c3a187fd215e0eb45838357080942be38f90ad13ee049c58680150032459c4e750ad900a0cbc2c48583069e0d2424684870236004c58fc0c5000d2c5e0e78188900b1c7c3928b230e462c940938b0d0b8213542198721164e1c542c4834f0692191c4028a8d044617f4179862710c2218c39f87411132220c376869d0a4e146429182b9142e2c7c58789f70252439c08f4805900a169439187210e4a049c2ee859f0cba2c560ba85e6960f012c38f872516461c8c5928127161a170426a84330e2a0ae434e88830e822c1c0b48769142e017c4e7822901592c1e025871f0e4a2c8c3918b25024e2c342e084d50e422c9c38a916f160e17ec4e78063161d28ce2c4834f0692421408d48058c8e1c7c3928b230e462c940938b0d0b8213543908b270b1a160c66685fd0bf62a345878a33080a012c031806b139e285c4028b0694671c7c3928b230e422c9c3918b25024e2c342e08ccd0bf62c3c1fe871f0e4a2c8c3918b25024e2c342e08721164e33342fe8a8d07e70d341a181f2865f1c7c3928b230e462c940938b0d0b821c845938b170c920cbc0098377223e16ac668432f8e421c7c5938723164a2c5c32487251646049c58685c10b1a160c1978b0f080a012c58a83f31466336a58ac5830b1a1c7c3908b270e4a2c8c0938b0d065e2c3c202804b0e462c942e08ccd146717f4546806300d6273c50b8b15100b0adc15a916514b50fce39287230e42169432d859f0bb90cbe2fd83591909049e38f8723164a1c945918721164e16342c48127002a0fcc58785fb065e2c5c3248cdb0dd20f542d291408dd316ac2eac01306f10cbe2c68127002a162451983d30b7e17541ab871f0e4a2c8c1f98b0f085e1c8459385fb0a461c8c59287150dd2012c1fa8803100a1cfc3a18861113a189c1978223044e1bb45468a5b0c964592519c5d506ae1c7c3928b230e422c9c1f98b0f0bf62ebc2178523024e00543918b250e2a0d341a4833b076633342e18a5b03a216ec0d586e900960fd485688030e7e1d9c41385731466273c1149159015128ce38f858d069e0d3405e808f011628ca374c71f07e62c3c09380150b1a0d3c1a680bf0dd2273a2eac127002a16242c683cd0e3e1c945918721164e0fcc58785fb0b060d3c1a48c2d023e12144fb810f18820314258810687e7049c00a87250e4616342c4858307e617541b183d5215e177c2d2848c8bab1c7c3928b2307e6296c09380150e422c9c2c4834f069217542fe916b15191756390871f164e1c8c5928b170c921c9459183f314b6170c6668cdb0b4a45a21f9c127002a1c7c2c68589069e0d241f985d50b7e0f541b38c2d023e27dc0878c412193030400345d587e6432466d8ccd0baa44cc8b4c7230e42450632d8635196d44ce1f98ccd0baa17448648cdb024e005438f85890b060d3c1a48363226630b408f848513ee18d408785a318820f648a050c98e3e1c8c5928721164e16242c186470c922c5c1b1848c87e7049c00a871f0e4a2c8c3908b270b1a16242c185fd22fe2a348b389cf07e610141ea804b00d616fc50b8b15162e42b48bd8b06a15b049c00a871f0e462c942c4834f0692135c8b44b078e421c7c59382f50a4e05ac3918b250e2a2c1a58ac7210e3e2c9c17a852702d61c8c59287150c921344583c69d230622021f9c71f0e4a2c8c3908b270bfa2a348bf8127002a1c8c59287150b12160c1a7834906860d5c1b18b170c92134428f83f30b7e1a74440873f102211cc08f89f7019e45c21f9c7210e3e2c9c1b18b170e462c9432483650e4a2c8c2fe8a8d02ea1994668861f19c1049e38f8723164a1c945918721164e16342c48b150b7e170c52d8127179e0f542fe85fb0b5e2a34587817506c62bd4332864b17a9049e38f872516461c8c5928b150b86296c3908b2722f200e401b89f7139e05a421b8127161e148c2fd86e9009602b43b3873f10060fca374c71f0e4a2c8c3908b270bf62fbc02790ac824f1c7c3928b230e462c9458a85c314b600dc4e7803913ee00c48bc858d0b06049c202836306ca1ba45838a8d009a42b68ad8a16960f1c7c3928b230e462c942e18a5b0e4242b40ba86648dd31c8438f8b270e462c9458b86490e4a2c8c5f78bf70bfa19940ba8a8c824f1c7c3928b23086e05a43908b270e2a012c05687670e7e1e3c44c9163142e01ac54680070192)) (q (ReplayFast.packedGroup 6 0x1c8c38f834906760a8415186310b6e12e434347c193ee0e943e047bd8e4a1c8438f87bd0fa62ea2568c5a10cb52a366368cdd06920cec8b44a69817e2762533c5c714f528ee2d6818a9433170c53349fb80362f2a44eca050cda2802430c66d172920ce39187210e3e2eac3368b988fa717fc55447bd8e4a1c7c3de47c1873e32823dfc7250e46179438f8ba7140629ec5b085c7003a2f2a3dec5fb0c022a923d3c66d188d17e632590b08ad30f241ba437f83da1212130c7250e4616d40e285de840f043c616418184f2049a0a6c7470edd048e38f872316de1c845b8872516da081c007812314d2170c0a68a9b031217f42d48ccc829b053438f812314d225b43918b6f0e422dc43928b6d069a0d2419d818104c245542b4916f0bca177c1cd85b30b62083c1518ad1024e455c0c885f918b6317c62786130cda0dfc3b3d0790b2915a613091550e461c7c5b7872516da048c53485c30e4242bc3b385690b3a1b4c2878cb28ad31c8c38f8b6f0e4a2db40918a690b8609848aa85690ecf31ac38f83430676335417382d7166115a6391871f16de1c945b6812314d2170c130814d215e06042fb85a284c3053410387230e3e2dbc3928b6d024629a42e1800f0e422dc41308569199a1b8466a872d0ece2b441a6834906860cec10781a9000e092c13a47678e461c7c5b7872516da048c53485c303ea333c0ff81a718a91cb6390871f0b3a167c373c5110da515a638f872316de1c845b882610c922da40a681810e4a2db4091896d069a0cec8b785df0b3a16cc1078ad122ae17e437086e70b2a20cc39687ed0e3e0cec8b7834d041e2b443928723024617941cd8b6f16da29a42e18227056e16242c1834f0692123424383c9023e27ec0b485690c26316c0fd842b220515a638f896d07ca142c1c18cae84c31c8c38f8b6f0e4a2db40918a690b8633448b78b24829b1c8c38f8b6f0e4a2db40918a690b86081c007872116e22be40c5864b0b5a16a46684123840e003c025871f0e462dbc3908b710e4a2db438a8123169e135421985c1029a2a6c0ba817915f20dd432582ef056a1a74440873f0fa209841698cd122d61772169c7230e4216242c1865d0cbe18d4242414d844617f44304123840e012c38f872116e21c945b6814d002a00dc4eb816b045210dc05687670e7e1efc0918af902ea2a6c2fe8af482471c7c0a6803913f600dc4eb872316de1c845b8864b02450536103800f0e3e1c8c5b7872116e216242c1834906860534323864b0c922be45b48487048309d40f6c0cb000d0536103800f00961c8c38f8b6f0e422dc42c4834f069205344eb81ed143201d429382f502ea2be415a8241019a2c3a120c1670fa507b62c6834d069e02f403c820700961c7c3908b710e4a2db438a85890692017c54d82230bfa0bcc5d78bcf03da1ef43e087490e861e5444e811f185a1bb44fd810f0ad231040a9815b14750536103800f013a05340ba8070829b1c7c2c4834f06922be458781238e461c7c5b782b50e422dc4177872516da08a40b58207001e1c541a4833b09ae05340668a190f4e1cfc3e8889904c208fc09183310fb61d0444186990cce44e40038b3101820904152812682471c7c3908b710e2a2a3451d8123024a2cc45b582d30a321baa546c71f061644e459847a78e461c7c5b782b50e422dc4177872516da08a40b587150fb20cc489c8007166204841858a3a829b1c8c38f8b6f09ae0ad43908b7105de1c945b68437045205ac103804b0e2a15ec1a7833b04ca1f4439f87670f061f640548111066201e406e814d02c628ea103c34d068607cc38f872316de1c945b682070b822d3c2e18a690f52275c3908b710b060d3c1a18a9b0bfa2fbc02687a68f5316341a7834d006e02fa103c71f0b060d3c1a18207151a1e9e0a48a18840f1e9c8b2871f0b521c8c5b7872116e21c942c685890b060d3c1a6834914d217942ef859d040e19245b48487091a0f2405f811f13ae27ec00b8bcf228a1b845eb4207a2ca1c94391871f16de29a415b85e522de081a3d3d16522de1c7c3918b6f0e4a160c1a783430c8e052450c8a8d14d2179415b82078e3e1c845b883430b060d3c0a48a1905ea149c0b385890692458c4eb8207002a42b2103c7250e3e2db421b82270e422dc438a834d067606e43d387a90e7e1d0444c87690fb6218c37680ab0662189403c8207042a43aa8b1c7250e3e2db4113872316de1c542c6834f069a02fc00a8035037227ec3d584d70e86221c34e4a8d8e3e458c57c91650e422dc43928b6d0b1a0d3c1a6817502f6073c54d80bf151a275a8b7c5a90e4a1c8c2da81c10bbd458e8b285a90e461c7c5b7872116e21c941a4833b04b2192c8b18cdb22aa1974636859f0c62177c66e81c122d345a462b51638e3e1c845b8872516da0d341a19162a2d708fc1a4833b0b6a16c462e8ce922d30a8c8b3c27b024d45961a1834d0e3e1c945b6872116e233348b1c5fd03e62a6a8acd15d06c120c64188594a2831b5466a513389961a72857c635196542b600b8b0e977b03242434b2599c21c7c1a6833b041e31740ff8ad096471e3c44d8782961f047c4fd4b0d89ae45ba583c17f000d2a3609f81e50bfa013403b8bee94b71c9439185df0072177250bc7250e4633442f3c1cf0bcb179c2cb85e493ef2f045de839d1795273e34e83ad110e) (q (ReplayFast.packedGroup 6 0x2ea429381670e2a00e40168b61086a15cc2a58a3f01de001a052c71f0e4a1f643908ba905ea059c3918ba70e2a03dc07c8a3f024e0ac418783310e3e1c940508afb0f2e059c07e858d069e0d3405289d9017601e40a840a58e4a1c7c112822114f605d455240a18fb21e5c3c187210e3e1c945d482f502ce03f43918ba70e2a16341a7834d056a060450181530ad6132c26a8b9516c2418407b80f9147e049c187833102b201e405d89d9014a1c9438f858906920cb411280a114f6056401c8a3f01ee4432052c71f0e4a1c8c5d3815309aa2d842658b950ad61e0c0c08a03056a1f643cb872117520bd40b380fd0e2a2f7c07b80f9147e049c187833102b208940528a7b00722eca0a9c71f0e4a1c8c5d387830302280c15a87211752192c44087150b120d3c1a486990d3a047c08d81b501e6001a07ac033006a1d0a051c8270f2e1c8438f87251752149c0b380fd0e462e9c38a858d069e0d34336812701ea28fc2a5857302a601e405180bb13b103ce38f87230e4a2e9c07980f1172a19b409341b5805e00b43a14181856a059c26b80cd022103f6390871f0e4a2ea43918ba7009643ac501816909ae0ae40da8afb0302418c0c0800f0e3e1c9407e8a3f21d6280c0b4913905de001c5a3889702520c2c3a48b9d0f2a15140aa42ef8e421c7c3928ba90e462e9c0da8afb0c960bbc00787152272001c5a38129173a146435e86ea83031c8438f87250e4606d400780fd147e43ac50183490676037407080df172a049c0c082a50cfe001c06485f922ca16ac32e41818e4a1c7c8758a0301fa28fc0708b9501ba003c0c085890af60c4c0f684be836b06d48aa81b5001e1c7c39280fd147e43ac5018861000e030c1259173188921860da800f0e3e1c943908ba90e462e9c2c485830c922e340f684868a4730d461943138e461c7c2dc8295043718f434441b5830245bc1a4834304ea0604392871f04361634189858910c20f4c2dd81a703522da453d80fd147e1c8c5d390eb14060ae426b81690e422ea438a83490676191c2d581b5054a199c31886870d32196c1c4888306c62e0c3a081230a9e10a44148522836b06042dd818f0e3e1c8c3928ba721d6280c15c84d702d2037486089d9002e089408981b50f0e219c3d550c1a2ee42dc07f839890c32da410d8313001e43ac1da803b218202bc2d5821b001e16342bd818921ca21842ce842507c521860c0834d067621825b4c21b0626003c0c090eb0b1a16241a6833b07aa0f2c01d85bb015e218610981a68f0b05a45b44313801e43ac02087be84371c7c39280fd147e06048758a0306920d0c13a916f0b5a06fc0ba8647154a1e1410d812701be0c4c3d3868f10c20304081468f8e461c7c34748618e3e1c8c3928ba70b1215ec62384bf10c11e9e391872108fa18d432d43138e3e1c9407e8a3f21d6280c09380df03021c8c5d387210b1215ec2cf85bb0b72196c23e84bb172a04243d3421b8e421c7c3928ba905e6003c07e8a3f03021c8c5d390eb14060ae426b81690e2a0d2419d819b15da0c4c10d83310fb61d0444186990cce432415247858e421c7c3928ba9154a0bcc00780fd147e06043918ba721d6280c15c84d702d21c542c6858906920cec1ea8b610f8216ec1ca83970f0a066c576831304360cc43ed874111061a6433382a501fe001a3c2c7210e3e1c945d482f301fa28fc0c08723174e43ac50182b909ae05a438a81270356037c187917713b2088400c833102261f6c4428784a2ef16341a7834d011e02f207ec0fd220b031c86f40fd86920cec07e9105054a03ec86f5105a20a437a8b2c7230e4216242c185f9090a197a882c71f0e4a199c3918ba721d6280c15c84d702d2012c3908ba90e2a04840648a1d0bf2149c17a86470286441434c40fd83021c7c39290eb14061c8c07e85b90d1218c431d85f98e421c7c3928ba90e462e9c2c4858306920d0c13a84870bf103f609380fd21bd418e50e8527019a0514591811081fb1c7c3918725174e16242bd90630cda2e5407e80c9097d418e38f872521d6280c2c4857b0182032462384bf22ed060600790c9001e1c7c39290eb14060d241a19063000e06048b29179818e09d28b2c7250e461c8438f85890af60d2419d85ad22aa4594150865b024e038c5ca844f097a2be425f41818e4a1c8c390871f15f606042d691650cb90606390871f0e4a2ea43918ba70c96031c0c051658e4a1c7c2c4857b06920cec3188635055212fc8b2517781c62e528b9c0df024d17e65c685f915f545c62d385dca2d7032c13a5063a1d230e438f872520c62bb2291c5230ae545a62c68589069a0d240e883d30f7d45965ca80e3024d458e2d485dca1d7418406090ea8fab1d1c3ea50eba15e001a858c20318b542be2c4834f0692002408f50ad818241861a783490b12046a626c889105a1e225ebcb6b16da0e745b7d06118a92db662781ff19512dae64481ff189927ee2e289fa94cf2b3456d837d15c1286607c910c93ef0a7c344414585ea05123e0c7c113ee31dc1d08c80830331c462e83490676311415081808e871c9438f87430b82299a3a1c7250e3e28645b040a98ae602a441587430ed520863a3882096d304545918144969f19dc3e38b31911a21d2592cc4118da0d2419d82a519ba2c3e13e812695f31c8c38f85b70d112bd62d6865c8fa7) (ReplayFast.packedGroup 6 0x2940a0873f0f221e0c4408741022a1a7440980190b7e11cc5b0835707a903d6003871f0e4a0d3419d83430692028406e911b140616341a780fd017e27640518b9d0a1a03d45b0815380322f1a0a8c5890af612fc25e85b7072903d62c4858306d21212051c0a101ba1c8438f872517520bd409f8723174e1c542c4857b069e0d341a48343067613b4051856b0ada15042a2853f170628fc5ca816300f20234048841f13b22bb425e84c3043a032431d86670276001c22f80f5047e0c4c0a8911b140645a415c85bf0b621a6c344888104921cfc57d87d10c9603341314151814203740b3871f0e461c945d387150b12160c1a78349002a0034055811b091a1da450186470e820ae4441869881eb1c9438f80a30a7e2e5405080dd0b1215ec2a08b8306760d3c2a28a3f02c6107c25e87211752149c2b68079011a27640488aed043a03d43a4881d09ee1adc27680c9027e04ec1a182e681eb028406e87210e3e1c945d482f50a4e059c1a6834906860cec3b2878d0156050400a810f2236280a051c4ed027e1c8438f87251752028c5a3813b0d7a031c0a940a389da028406e813f01fa1c9438f85890af60d3c1a4833b02a20884063813702c6046c07a8a03019a033c57d8b8d0492093409380e3172a028c391871f0b1a16242c1857b0b3a1a24261841f07c20e5400383690809028e07e858d0b060f9420280a3000d08861a1833b05cd06d6158830d066103d605080dd01fa1c9438f8589069e0d2408d8bdd01ea280a0c0c34906760a842dc82a482a71c8438f872517520bd42938723174e1c541a4834309ea20743a488970dd6191c325827515f5054627680a101ba1c8438f87250b1215ec1a7834906760b942fb86d30c7218fc15284bf024e2e5407180f281eb1c7c3918725174e0ae426b872117520bd4293816701fa1c542c6834f069a05043c7873f0f06209c08a8573002a029c53440f38236280a077d16d0d31028e392871f001a0d9c1b68b61171a03bc07a40a181e6028c00580a10e7e2044390871f0e4a2ea429380fd0e462e9c2c68583069a0d0c0a8840506ae0d8c2d78b8d0c92134423980cf140600e40f9818882a3048c07e834d0686054c0a88bee82a703f4392871f069a0d0c029815282a307cc3de40f38146002c050873f11321c8438f872517520bd429380fd0e462e9c38a858d0b062d840798b8d0c921bb40a2840502460d643de8c8b0cbe05d40a841458b5e0dda079c0a300161c7c39280f302a2051457d80cd140642b4003415383e62a920a8c0a300161c9438f8723174e1d0c2f290c9187d051605180a10e7e2264390871f0e4a2ea417a85270e2a05d40df81cf154a051432386ed01421cfc3c787210e3e1c945d482f50a4e059c0f58142828b16242c18349068609d424380cb0ff503ce05180a10e7e1f44390871f0e4a2ea417a8723174e03cc57d81450c8e05440e787230e3e16242c183490686308413a84870a4612cc14b868a82a31c9439187430bca30aa0a2c71f0e4a1c845d480a10e7e1c8c5d382f50fa203cc57d8145162a05d43a18c2a828b1c8438f872517520bd4050873f1132149c38a86ed02ce1e3c0a281eb154903ce32582b504c9028e050873f0e421c7c3928ba90e462e9c0a986470c962bec079815101fa1c7c392858d069a0d3c05f89d90e422ea4293816701421cfc3c781530c8e1c8c5d3864b15f603cc0a2804f024602945c6858901464452079c7250e3e02945c6858d069a0d3c07e80bf13b2200c3908ba90a4e16242c1834901e6047c2468a0306ae0d8c091804f086206041fa41538e4a1c7c050873f014a2e342c6834d069e03f405f89d911321e3c3908ba905ea149c38a858906921bb40a9811f1406033457d80f301460f541b18123009e06063de8bb302ea005c53d40f38e3e1c941a783490b12047c50180cd15f616341a680fd017e27645b087bf01e605d40268aa482a71c7c392858d069a0d3c07e80bf13b21c845d4852702ce160c0a2804f024610141b1815196c203d638f87250b1a0d341a780fd017e27642c48349023e2ee400c8a02814b1c7c392858d069a0d3c07e80bf13b220443c787211752149c0b38723174e160c32484d101de0514239804f06ae0292077c7250e3e16241a78349019e03ba079c71f0e4a16341a6834f01fa02fc4ec858906922ecc00c80ef823e280a051c71f0e4a16341a6834f01fa02fc4ec80a10e7e200c3908ba90a4e028c1ab83630246013c21883f0814745bc38f87250b1a0d341a780fd017e27642c48583079a028c02780a5880a048a051c5890b060d3c1a48bdf023e121424680c5096245543e9810681431c8438f872517520bd40b380fd0e462e9c38a858d0b12160c1a7834d0f0622040508afb0146280c26b82b90226044400a80cf017e2e344ec8017003229ec5b08175154a013407783d5014a1232077c22106ae0d8c09184310f85029632385bf0d39028e2c4834f0692046c44080fd0e3e1c8c3928ba70e2a16341a7834d014a2e5426580ef13b202fc07a8033006a29ec2f282b717d6028c34d40ef8e3e1c8c3928ba7014a2e5407982b701de29ea079c71f0e4a028457d80a5172a22042c4834f0692047c00583490e3e1c8c3928ba709961c541a18007146603cc13a86470d3103be1a783490b12047c38f87230e4a2e9c26588270e42)))) (q (q (ReplayFast.packedGroup 6 0x1c542c683d5229e0d5c1798007024204a406080c714822e8c07e86670c621a6432d888106c6226c5b88803085e0bb628b83f0856b0d0c2c1834f01ea05242d686470e421c7c3918bab01421c542c4857b0692005400480072272032409081290182031c5a68a411746046c07e830b02ca151450386670c620ae426b86990cb621fc24288a106ae1e5421a815516ce03841da82ec81eb1c7c39080f515fa1c8c5d580a1069e16342c48349056a149408f83d5140e2d9c2e08c2b19662f2c00e810f150230fc062817b000d149615a871f0e4203d457e8723175602842c685890a4a17042e18b6715020f2c018803701de05d4036473f801244fa292c525196603240df87fa8a4b1c8438f87231756191c29282b909ae1c5434e888710ce1eac00a80a11502089c0dc46ed87da10145b84525802a0ad4390871f1442059c32387231756028438a834f0b1a16241a48a07023614941e58035007203bc4ed8a81009608a421b85c3056e02b4659876d096220b45cc8889226514961a783490b121c7c3908a07023603d457e86470e462eac050871516ce10cc2e084d5196603142928a81044e0adc34e8883110a218c3138b070f7a439c5b845258e3e1c84503802d000d0ad638f87210e462eac05082f3056a2d9c2e08cb2856b0d5c38f872101ea2bf451086470e462eac0508715069e16342c48349056a047c1e98a0701de0ae426b804b00220ff45b88075085e14940ba8a810b861a74440889b10060fc215ac7210e3e1c8c5d582b509270adc15c8a810072281a15ac3b5002a0bcc32387210e3e1c8c5d580a10e2a16242bd82b5140e135c37685c3150200dc4ed8229086e1cfc34c866709762e642498b7106c62e3c0678c288927059c292804f015a1dbc3b587e110ce20bc3c385730926044a39fc0a1086e08a4390871f0e462eac26b816711062224442882d0ed21e240568115009e033c5b88363171d1bb61798cb285db12f45cc42b585e61c8438f87231756028401c8a810b8632ca07ac7210e3e28842d686470e462eac0508715069e16241a48259056a0b4c1ab80f5140e047c00a843505da2d9a21ac4330b8213544e742ed8b5a0b4c1a783490b12047c0068039147503d62d687230e42096432e86310c6e0b4c179865f05da1c7c5d582b502ce028426b80cd185617045b3836316e2149421a80dd01ea0442265c2a5065911ce063800687e71c8c390871f0b1215ec25e8181164e1a2c157432d855e2c9a10ec6310b4a16c42d1415193f62d9a07ec7210e3e1c8c5d585890af60d2419d84bf054a2e64093866d01ca311a077c3f30e3e16342c1834f069a0d0c0a480ef0182054409180a301fa02ec05f815b000e1c7c07e8027043a12c40824151828211ca051c0a302450506009800681df160c1f98343069e05240a084cb01de049c1a4833b08e61bb4152863103020cb4391871f0d0e16ac390865b06c60f640a846ed8b561c8c3908637018e196c375c36d000d132e10e812284cb00341da8374843b1ef465b41418af60d3c19d80c90a1a04dc132816281df0fcc13b821d01de0bcc23981230f7a0502239c58d07eb160c20242f38b561e9a0a0d155164903be13b821d069e0d242c4811b0686160c0a483f30c8e0284391871f0af612fc07782af07ea17f40a08a1f05e6286a1fac7230e3e2a9c55082f38cda0fd20a0c277043a16242bd84bf0c8e0fcc1a18583069e05241a4811b01de0abc391871f02822e5c0718c40855f1c8438f883307ea2e620a0c4d7055e05a4050871f0e2a16242c181410a4e0bd437580cf0dda170c2e08899113e1cfc3a288810f261a640a1866d15422e245388b59009a014c24287a906c6275a077c0a10e461c8438f871513da27845028a07140211cc1798527056217f426580ef0dd9050629382f50dda050444f882d0f251bae15c8b0c8c970d4c8af45f98c62168a2b6c399072616cc1ea456b8e4a1c8c2d985de89ef0ed402044738e461c7c44e443581421c8438f85890af60d3c1a4833b097e2c9408d82a50bf6049c4198b99140e0fd60718c4686df0db4202432d8b1a160c2d185ab08090c362d585a2805700ac05f42ef8b1a160c202836f0f4d099639187210b1a160c20f83e107ce16642ce85a1072a196c1b1840484c71d1c3cc424d8b860adc3ee8626844b0ed401f422181421c8c38f8b4b0b86298210ec63115f103f607e89b300a6270207ec04f00a2283a079cc5519a609ec63540a18e4a1c7c2c1834f068603f40508149143902961da803c81471ef45f740a181420374390871f0e4a2ea417a85270e462e9c2c4834f0692029400a80a3171a03cc26881670572033c08a80f596460502051c0a50e4a1c7c0518b9d0a1a02842c4858301ea435424240f58a1a0374392871f0b12160c2bd834f06920cec00280c7025e046c2428487147e280c2d580df01c2049c5ca82a5030212f433f85a3076a0f6c1ba40a58e4a1c7c0518b9d0a1a028406e80fd0b1a16242c1834f069a0d241a1833b017e446c4ec8a03014a2e3407a80c7025e17e42428a3f0b56037c0708127172a0a940c0867f0b460f741ed81f31706025409187bd00fe305207ac7250e3e029407a8b8c814b1c7c3918725174e0d3419d83430692028406e911b14060ae426b858d069e03f405f89d90e422ea417a852702ce1c542c48649019e) (q (ReplayFast.packedGroup 6 0xcec01a8a41055e058a032c3fd00dd00d6390871f00ca2884025858d069a0d3c01980bd13b61c8c5d580a10b120d2408f8a07001e054c1ab81b516ce0f4c2d381b7002e2a042e880351802309403e807f21b245bc61141b780662edc5e0832d17a506d626b8437045205ac2e08019015a0eb43b787e11001054e38f8721069e0d242c4811f140e03bc2c68583079a12345b38b8f0032033c5dc40658e421c7c0a980070022019c03283f31551054e390871f036a2d9c2c6834d069e00cc05e89db0e421c7c1a785890692047c50380c902a506d601985890b1a0f340088077180230941968c3080ef03bc390871f069e16242c183490686047c50380070192031c897827500bf2e3c0688afc806b1c8438f8a21019e03345c78afd06c605d403b40338e3e1c840508723175600cc2e08b670b862a0401b89db037e03f2019c7210e3e1c8c5d58033092600cc0a781b507920fc438f8721006a276c0b5801500be20b43b680ab015a06dc43587e10f5e06e40e78a80836f012c05087210e3e1c542c685830c4a189c19686ed18ed017e38f8721006a276c01981b5029e00543918bab0f5a03f40c781c515020adc0db4035806606d41e4814f002a1c8438f872317560d3c2c6834d017600dc01a8a81140e0adc0b484d704460bc45c783f31552017c51080cf022a1e2441687ad03710fce38f872116e203bc05085ff19b632141bf8c2c85e303bc2c485830919088e390871f0e462eac26b804b01de16242c1806300c22aa451082f10446033c290878487e3005407787210e3e1c8c5d580a1069e16342c48583069a15c42b78437085e276c5b880bb006e00d4031806100962a045038aa914420adc1788785019e088a0dac033029e0284390871f0e2a0d3c2c68589069a30441e58ca1065a06d43128437085e276c5b882d387fa02ea0dac033029e0054390871f0e462eac432886b10ce1f843d781b5140e00e454082b7037106d63c38887175a3284390871f0e462eac38a85890af60ae426b869b0226199c24a80dd05a5053e05087210e3e089c1148a81006e276a019c01501de1c8438f87231756028438a8b67086613540a78a07036a33446088ca118560dfc1d687ff105a21a4196862520b208a4540803313b50cb6390871f0b1a15ec206832c86ff03bc390871f0b12160c1ab846d044506d638f8721029e281c39187250bca071401989db01fb16342bd834d067603f20a7c7230e4a179c390871f0e462eac38a82b916ce135400a814f01ba05a408980a108661e2c3f08801075620bc2c6857b182206d42b9840b065b10945c342618a1a12ea0dac0a10e421c7c5b38433002a1c8c5d584d501ba05a415c81130f161f8440083ad06ae1c543c4882d11121a7407785890b06119c111414f8e421c7c5b3801501de0d3c2bd833b02c629048308a07036a33446088c3f029e0594390871f0e462eac26a80a10b8210cc07787150b12160c2bd82b901c22e6426186670d36220c4438889110a219c41688290ffa1e242b983ad022a11ac1ab8223891a2e3a07ec425042a1c8438f8b8701422bc430987210e3e2e1c5788081183103d60b1814f148103be07a85bf0b5a191c390871f0e462eac3928715069e16242c1857b06920d0c19d80ef002a098407e8223077e0dfc0a48a2102ce0fc450382b909ae1a74444882d0f12044c06e83f30f52177c2d884c305520cb21f9c1cf00750fc63908583069e03d40778223079203f42d687230b120d241f8437f81ea03bc11183c901fa16b4390871f0e460d3c2c4858306920dfc50383f18236296c2cf865b163e12121bfc04b01de005407a85bf0c8e1c8438f87231756028438a81690572135c34e8883110a1da41bf917513b50dfe390871f0e462eac26b82b901de00540b4864701ea16fc38a869d111220b43c4811301ba088c1df85ad0e4a0d3c2c4857b067602bc01b81630bbe29042d880e105a7130c5cc422381ea03bc0dac7230e4a179a07ec00b01df16342c480fd036a088c1e680ef055f003c8644223836a03f415790c8836b03f42c68589036a088c1e682af86ce0da43744223836a003c07741b581fa1c8438f87231756191c1a783490b12047c50382b901ea16fc38a84d70d3a220c44288630b5a0abc1d9856b036a0e245c380a1085616b416980f50b7e1c8438f8715038205d455482230c4a184c8748af0836b03d415785b301fa0ecc38f8721069e0d242c4811f140e16b43918583036a18dc1bf865a855f03f4390871f069e0d242c4811f140e16b42c683cd05e6422415742b58e461c7c2d88686855f16242bd84bd0e461c7c1f981b5821218c434341098e421c7c1a4833b099503f6390871f0e462eac323834f0692162408f8a07057203d42df871509ae1a74444882d0f12220c44287db0b5a1c942bd833b16ce17942ee859f0b6216cc2da865d02ea42240bd8aa905462a3459387bd16e203f426182ae81fb1c8438f8b270142088c3918bab140e135c15c81690e2a0d3c2c685890af60d3406e81130032276c05f80bd00c2001c51080c505e212ec0da8805021103d6390871f0e462eac050834f0b12160c1a4834301ea052415a811f140e03f45b385c118562f2c00c810f13b630fc02d90c881fb1c8438f872317560d3c1a48589056a047c50384d705720d0c2c180f50292012c2d686470142) (ReplayFast.packedGroup 6 0x31bc24a82d704fa2c023a0cccf187e31ac37e8b0e8deb2de43088b72856f0adc37a866b0cd22ac237ac71f0e460adc093866d15c11bb60ad809a8dd3223442a40f386920cec15180f3024d1a76050861f22ad1a6667181ff18bd189e86d81988bcf187c66f4525813604c429245d18b8229ba2b8cc5304f6319a2b7c59f0b1215ec0648461027a056c261456999d233141798c8c8a4b167c1a7858306920d0c19d82570552056c00384f30129148e41d85948a43056c049800709e7451c09a44d58b1a16241e590d507a5132e62b8cdd04f631b2249c6bf0d7a00ca235c1e50b2e33340f58beb08cf003c0c44453889e2df435d8b7a88a3165c0088374889f1c8438f8b3516761ae459c44358e3e00cc57386bd1585102e543860f15090fd65f981eb19b10fce54886bb15450fc630a861301410f464e289d3010626e21e7cc5b037e2f4a1d6c59520f20e0a1d5cac516a618445a8437f944e2742196c71d044e1714313430b846a02ea178c5570e250ade55a909715bd0ad63ce885510ea064c30b85c30ce5090613d82d70332088e83381dc8373112c11e80bc836f0f3c2c383d0836b0c2437b4155888214ac2c841538e3a18920a7c17101ee058a08ac4490175042632c85330de903f60b7814881f308d40f940f581961182077c00d0b4e15a2069c0f9057e017a067c4db0ab610ec2c840a382ce1514072815509e620843cc407780d60c1489a405f89be046a019c077001e00cc03c87210e3e028402f8015015e001c4ed80a302d608a421b80ab14421d9489c8121025222845a68a4117461e54185854502ad017e077834906861c7c390858900be160c2468b8f0e462eac067864d15fa441413a40cf8e3e1c841a783490b12047c50380ef001e2f54619810f2192311203bc07700161c8438f800722b62884051c05f01de1c8438f85890b060d241a1848d171e028c06980cf15fa281c519827481471c8438f80ef0b12017c2c1848d171e1c8c5d58349068630cc3268afd22d630a203bc7210e3e0d3c2c6834d068602fc4ed807703e61c7c3908b711552014405140778b1a0fd402fc013000e01dc02f80ef0e421c7c3918bab069e16241a4834301ea30cc1e4811f140e03f45c7864d02a501de02f80f5079201da07ec0ef0b12160c24384530196113c06282b5021103d602f85a701de1c8438f87250e460d3c2c4858306920ddc2ee84870b62032c22780c50212046c503405f806601e407787210e3e1c8c5d580a10b1a16241a4834300be03d45c784d101fa17042e18b6715020f4c01b8031007200540a7800713b6281c0b5843701560ae43b588670f0e04540688153a2f22bf207ec71f0e4203d45c78723175603bc668864d15fa0d241a182751966004c0f640f581fa050461580ef19a21c8438f85890b060d241a18487019603d207ec05f006601e407787210e3e1c8c5d580a10b1a16242c185c10b862d9c54083d306c60da401b8015029e2dc400389db085e05ac055876f0fc220bc243844f08a22e645d185172275017e02f80ef0b12160c0098145177a001a02fc7210e3e1c8c5d580a1076a004c07e85c31502054400380ef0e421c7c1a785890b060d241a180c10192046c0da8275090e017c5034151818e050207ec3b500262f2c0778cd10e421c7c1a7858906920d0c615811f140e043c61f908501eb09d4635825f15f902b639287230b660ecc8b840358b6e054a019c03301de1c8438f872317560284392834f0b1a16242c1834d06920d0c01a89db017a02ec00580ad16ce170450b80f502a216cc8b140f58b5e05141ba848700c6001c8b5818c815b03bc390871f0e462eac05083b5077e00dc0a88a810b86334201ac03301de1c8438f8723175602841a785890b060d0c01a800b015a052451080f5076a0efc2468151171e33446198bf701a6170c0268afd150205d455440f5869e00d4005809d0b120d2401e90c9023502b600a80a1086e08a40b5803306f61c8438f87231756012c056876f0ed61f84433882f10021e1c07a8b670b8213541d540f5802a00cc07787210e3e1c8c5d580a10e2a0d3c2c485830af60cec1da83bf091a2e3c26880fd02a2306c6688c8b0b8611a454085730072281c86482b901ea044a0a8c7210e3e1c8c5d580ef0b12160c2468b8f01fa0d241a1837f0c9a31fc6408afd0d2a09d464686430b6e423207ec5230b6e054c6144035806603bc390871f0e462eac1a785890b060d241a1811f140e00d4025800f01fa2d9c0a88bb91866005c54081b5076612345c7864d1852090457e41b581de30cc390871f0e462eac2c48583069a0d241a1852303a216dc189827515fa19345c7848702a718ec84641518e421c7c02580fd00ee2d9a07ec71f0e420d3c1a48589023e281c07787231756028400c81b517aa0dfc5dc40358e3e1c841a783490b12047c503803301de02842c183430292054c51080cf019a2e3c57e848d0b5e00d4026804f15522dc40ba8363150215ac0a8403586ae1c8438f8723175602845d981b5002e2d9c540836302ea028a019c7210e3e0d3c2c68589069a00cc05e89db006a03f41e94035806a1c7c390858d069a0d3c01980bd13b61c8c5d580a116ce17040db8c111796027c5f541b78e3e1c842c6834d069e00cc05e89db01fb45bc07e415397ba2ee404f8c00806b1c8438f834f0af6))) (q (ReplayFast.packedGroup 6 0x2b5c3088b7e8a4b1c9438f86f515a50ad617286d48303060425e868a84c32c443358b74833b125461e41498e4a0672079c2930215016e21a80f280571c7c2cf859d0e421b9c2c4857b0056031c02d85b50b7616e40a4827703420a4c0cf84c30e8213541308cbf0a4a15ec2c484c30e3e32846698c3f06aa1bf424a80a115c219dc309887d21c60e1a130c57b0b12130c3928ce7195e33546768c49092a179c0ceca6d21a22d520a4c05b0b7216ec2da802b018e098426a8007056a06740a48741199232fc65985258f5610d6391871f01421d0c3b485c516c905261a785890b0615ec1a184bb098614340ad8103026e42bc0a442b5818e001c2cf825302f6068a130c05b0b7610d202dc02b0e3e0d3419d820f00b616cc2db8525183e30646088c07183a17d413081ff0dfa09dc49e90f3056914962db80c70b3a107c29283e684c316dc2d987230e3e30646088c07183a07fc37e82b701422bbc1c685c11599016e1a6833b041e00ac06382610b6210d43fd84d500b609dc342874120b61d142fa8cbf1966327429087250e3e314c3a4840706fa299c3078ac88e930d540cc87a30f4a208c3eb87f310ba0e0c30c85c10b8a4242290c7250e461e9a02dc0c70b6213543fd834d0676083c2cf859d0e4a1c8c38f85890af61a2c12b805b091e0b3c25e850d07ce0f9422f84070e8a17d43a4876508d61db42908ae88edb170c2e28aca88d732841aa83870fda22343d9846b03b91d96390871f14a6294435c8a4a8e93101c0638b6d06aa0e1c3f5888b0fc6001c5b6835507d20db45b58bd706b91d16392872319ce1d2466a85e70adf2ba452685218b8e2b22130c34d0676083c01580c7069e16342c4857b06920984154843502b6024c003852109761e2408245218a1a452221ac59d0b1a15ec21283e70a1a3032130c34d0676083c01580c70b1215ec21a826100b6130c290856f056e33143a0c59f0d331434230456f8bea1a645b683f103fe0d5461c849520f514862bd858909861c846548c5b19c6310c24a827f024e2c7435c8b190997143465f405b818e016a130c59d0b1a16242bd8c19180e307421281ff056e09841f34435818e16242bd8c1f0e9233b415b84c300b7056c3b68092805716741a7858d0b1215ec1a683490676016c2dd85b7041e0a8c21a84cb083e0f9c1f186ed0136025c286812f097e00aa265c33b06920a8c60c8c07183a302437e9166886b16dc2dd859d0b1215ec60f874919da107c15b83e70dda143425f405b86860cec173871f0692132c2dc8521086a0684152805b1832307460487650dfa0b5c561443586860cec17384cb0a4216e42da85890af61d143c784350ade12ec34e87410f5e067466286fd04421ef616b8c668f5f16242bd84bb0f5b0adc6624435869a0cec109843518391e3e1a1833b05ce132c29087450b7216d42c4857b0eca15bc25d869d0e821e3c3d5c6fd19891e3e2dc80a10c3e2c923a0c74119a51d962c6857b084a302416b87968e8b16e42c4857b18321d142b784bb0d3914862dc83490676307c6738c750a42068402d82a48a4316e42b785890af612ec2da8cd50d3a179c290469d8182056c085452199da32bc39285890af6130c624849504fa2c6a265c34306760b9c392871f0b1a15ec1a6820f0eca1484265818100b6301c2128c0903fe0b5c5618abd0c1e2ae2265c34306760b9c1a6820f0eca148426585b10c4a1c9439187210e3e16242bd868b0d3a1e3c5618ac1157e2af435c85c31576290c28684bd01821fea3c7c7250e420b5c3d586bb0f1e2baa3d5c0a10f1f187c636469d8e3e1c8c265868b06860cec173834d041e1d9429085b10c4a1c9439085890af607fc6038c4b05ae1a743088b450d722cf4286805b09791896390871f18d62dbc16b8ac315821ae455d850d1965132e1a1833b05ce0d3410785210eca0d242de82a30b7e189421a8c7305ae132c3c544358b1215ec37e82b704c210d2312c33b06920a8c1a6820f06860b9c34c81ff0dfa301c625878f024e0b5c13e862518720f5c3d4c0c102b604f2290c765069e160c1a18c1f18c21d2463a87a90a4216c466a87250bce2acc13c805b18911ea62c4857b06920cec1518ced056e12ec2b7c50d0add1d9660c8ce719520d543b245218302030429047658bea016c3b2474599c616242bd84c30e891e9e56f8a490b862b723ccc455018a0604345479787e21c9438f8b370c222cea3c9c5b70b3e1c8c38f85890af61a2c3c982568057001c1c9805d00551e563dd86c70fae22523c9c0c3019612f23c8c35521011e3e0508033024617ec8ab44cb86760d2415187250e421c7c5618ac1157a2ab435c8abb07ae2adc2fd84ca8c4b0cec1a482a30e3e1e2c34c862518b61bf41f88b3a8f171c94391871f15722b0c55f8abd155a19ac3078ce28c4b0cec1a482a30e4a1c5434c81ff03ee31bc13d812716062bfc37f842b0c4a202c2094789a15e009e01380be8f0f1c94391878716422c242e18b0a8f0f1c943918a5714b2170452a4785a17a065a3b7c00b210913ce063834f0b060d0c279476d800e0d3c2c483490206009c08f405b82b6016c049476b957a1aec57547698e461c7c3a18a7e8ecb316c6218c6f05ae09e484f474999ce07fc63047478dfa186a02dc0c10b060d0c003813500b603f215bc7230e3e0ada3a2cca91886) (q (ReplayFast.packedGroup 6 0xac03c820d01e2167c2ce85890b06032c0c087d30ade0e2c1c6800708ba453c1b483e305de12320c0c0f100c300ac03c859d0b1a15ec21284f280b70d3419d802b00f208341a486670c1a0a8c02d87d30ade0e3415b405b8c4a199c19d83490c1a0a8c2df834d005601e410680f10b3a15ec342872d0e8214341f2813d027613540a7806100b615bc3c38191008606043358c4f17760e842924625819203c2306c6670b7e0d3419d802b00f20834078859f0b1a162406587d30b7a15bc1c6800708ba0da400583d48a4b1c8c3908b630d722d6a0c0c1fd18c105260c081488a4316cc07882b7071a12c42b78ccf0fa23352279c50d07cd064639287230e421e1c0c8827b0cd629f453c87e30d7231d21a7c85910f50b4e42c8890856b1e2466641818cde1e1a078c02b00f20d3419d80f10b7616dc10a8181091e1f4c3d682b501e216dc2dd85b306920cec151876f05510ad601580f10b761f4c03c833b069a08542db859d06920ad416983e70a220d3c67682a30d0a31cc235c2d70f150b4e07885b30b7616dc015807906760d3410a81810fa632fc15a846b0e461c7c62a8c5f0a4213cc169434f856a32fc01580f10b761f4c03c833b069a08542db85b30b3a16342c1834f08d6334c2b783e3018e001c8a78367080914863928723148e2b5c2e18ad488d70ad465f802b01e216ec3e98181091e01e419d834d042a1c7c15b827721761e943eb883b08d613cc050893d0c1913ce39287230cd2183c574446b8e461c7c56d866915ad0d3e391871f18aa317c63086fd05a7028457785c314a50ad665f802b01e216ec3e98181091e01e419d834d042a16dc2d9859f0b3a1c8438f8407071615bc62a8cd3056e17cc13b81990f4a1e743eb888d10ba1ecc30d90e10dfa0b3c8a04181805601e407885bb069a16dc2d985890af60d240c081d10016001c16982b5018212fa15ac02b0b761f4c03c833b069a08542d982b50fd90b4e1a7857b067603040b142b5805601e42dd833b069a085438f87d315c21c8c56f872515ba16dc2d9859f0b3a1c841c58ac70b82333c66986fd0dce33520c0c02b01e216ec3e9807906760d3410a85b70b66167c2ce87210e3e16242bd82b5071e0e3425f856f18aa333c669818107ce0b4c36a8cd50dfa03043128257000e0404279846a85a713b42f982cf21c214443dd8cd50fae1bf444a86c6830316dc2d98cd3199e16ec015807906760d3410a859f0b3a1c8c390871f06922b6c56b86fd0cd633540c08aae856b00ac03c85bb06760d3410a85b70b66167c2ce87210e3e0d245708521199e334c37e82b719aa060615a82a281e300ac03c859d069e16342c4857b069a0cec0c085b50b72109425d82130a4a32cc37a8cbf04061da420683e3195a0adc0cf856f07960b4c07847698056060465f82030b6a32cc1a6833b00f2084c2bd858d084a1c9456a861f196d14961a68181067600ac03c82130b1215ec2dc84bb0b1a10942928769033e32fc1f8840d056e32b23b4c57b0b1a00ac03c8181084a16242dc84bb069a0cec10985250b6a1da429083f1197d14962dc85b50e4a1c8c38f8b7316f22dd42928ce3199e19ac2e18b11033e29aa235c9cd00fe28aa078c58d0b120f4c26a846b01e200ea3b4cca1081a333a130c26116f111ae2c6858906ce0f2a0c0c59f0b3a1c8438f846b03021a1436a418180561da43e9807906760d3410a846b030216c41a182e7018213543fd856f0c4a33522b7c7230add1da6235802b00f216242bd834d06920cec25d82a3042a1f4c3d646858b3e1674390871f06860cec37382e688d716242bd87dd0b621da42478685097a1e4c3b782cf08d632743fe802a88d700ac3e9807906760d3410a857b0b1a1094392872315aa2b5c52385c3199e17cc235476980561f743e9807906760d3410a857b0b1a10942d8859f0b3a1c8c390871f0d1609dc62981990f3a22343d987f30daa1da43fe8c9c8ed31c9439187210e3e2b5456d8ad715b22ae435d8caf19aa17043b447f3805615ec2c68079084a1c7c391868b0b3e0b3c82f824905ca1fcc55587fd195217cc87047fd881a32fa3f9cceb0bea43823f6c0790e4a1c8c38f834f0b1a0d345698add15c22b7c514860f00fe333c4e485210b8202f401b8ac68fbb00ac03c859f0b3a1c8438f858d0af60d3419d87dd195a317c1aa820d084a338c20682b50e4200ac0fe8ad90e3e2b6c2f98ced0d761db683690e08adf15bc3b68a4f0b8229123f1ca730b8229923eec5890af612ec01580790b1a0d3419d820d084a1f4c15b8277197e314c2f9804921761e7444687b303be32dc3ee840d19391f76392872115aa17f456c47d383fa42c23b7c34d06921dbc0e841498e4605243e947db86aa0e1c2e8d0770f6501861a7858d069a018405d41498e46052486885d08fb30d541c147d382922d5c2e18a628fa31bf4093843518aa09fc61f47c38e461c7c0508ba10b8629da3dfc7250e4202845cd86bb16791ebe2f588368f331c8c38f87988f571b8430f89968f4f1d943f7478f8be21b8486586c5220220d23c4c5ed0b29189e1aa86268ed30d5486b81988ecb21e442b436f8b1a160c1b747498dfa1b1a3a2c6c70e631cc44474027a15e0d3c2c6834d004d1d0e857915a83031c8c38f85890af606022b7c7250e4615ba37acc9d033b067466245e7970a) (ReplayFast.packedGroup 6 0x7fc87a4a578b52073c1df8a5703120e5411b89fa957f09dc3b44ab784f6065a55ac27f032d2ace247846308b92ac628780c9141d22160f28884955f0cfc1a28274955b08cc0f94aab84fa091a554c2ff04560d42552cdb108da3842551cbe717ca0d42550c80b02a52a1e34a864e950b077c0f28189035a0652540c4e5023529fe2218a7d846e18b253dc259031529e613d8a77832e28060d68a0094e70d3c3d04a019402062a536c5b514d929be21e839494db07040d34a6b831a29a616181d094cf09bc1294a65802616bc317823b046e0622531c1cd14c309c451d4a5b888a0c2a443c25f110d29660f5805694af16a40e783bf0bc11d0e3a181aa94ab09f43b44a538196095a528c5970729293e39e885c949b0e6c4f04a4b8b660e52450c3c911412926231845e948f1f9c1b046d58db61b5419282f0948b1b7436982fd0df1290e18186f894830b04358476381960952155c1e10ec60912153c2ab066a0a9a51fc1ad21e928ce1ce835c945706cc0cb4a298b4e0ecc1ba4a218b5611f41bc4a17942e117a282c4fb0a0a164250fc6db0df20ccc3894a1d908e20c250dc45d142f00141bc4a0f8c7e1182503c2cf02712816847835c8e531ca41ae4a03a1c60e1a500c259048527ee21e862c93db438c1c249e18c3e17324edc13702de051c2c849d98c66275e2d285a293a70ad43dc49d187360d6a4e7c00d076a0dda4e6c2b9066127261d78394938b16cc1d983948db31bec36bc6d90b421b5a4e0c20303bd26ce101906a9143003488f48978b66225a44fc6950b91227613f8198913707f40cc4899901a15ca44bc3b3072d1d9e3b38384912b13743584891859e09dc12b488f83fa077a446c39d0709222e18187ac91130e841c2488784fa090a442c1ad0311220e13b81ad0351220634a865090ff043c075877d0e6521ee39b87cd048521e60ad809290cf0b74433487584e206f451d486f84be090a436c5af104121ae22280bc90cf0b8c1a8486583e60632431c53b061203f2430c1bb034d21663f087c490af100c1bc4855813e015a425c39f070920fe13b81aa907b1d6c3dc483b873620e620383948ddf18cc37786da8eb3027c397875900ad20d60fa81a6861b18cc1864833848a078412c81e5031920be34a882da1e22cc433a482b85f207ca414c5af06f1209e13788248bab16bc2ea48258c820b94411c0c704a92086009818c903b1cac40cd0770709204e31990fc8ef7090c3bd80ea902319040618256849b089c12640a38a36028a27bc00d09ed089600682248fff1c8c88e436186a60d8234dc71b0d35050e0b3814286b70d4c1ad435f86a60d7a1aec35306b90e061aa8380870b0d541c2411182d20442089c16902251f5e41687fe80071f5c00147cf8fae1f3a3c0c7d70f011dde3eb87768eab1f5c3aa477f90461dfa3bac8230ee91d6e411875a8ea7208c3a9480d90ce2032402c8851031200e44288128ffb226c40147fb914220723f9c85910dd1dce42c87728fdb21e4425475990f21d623f1c88d107d1d36446874c8fc3222c43647df911620f22cac8390b2915ce41585728fbb20a42b947d1904e15ca39dc8250ae5000e39d800282af05940ab40ab82d602aa1c3c355070d05660b28158870717dc1c1432d88660cb20a7c55f029d0bc638f82f082131c8408447cb8e4644820dac72103690c2e0b9830a822b05cc08a40658022019202fc17100bd051600981448f770be489a47ad8e42444a3d2c3f121d902fe0b980be817305cc05c40b782e602da05ec173017902ee0b980ba8f3b00ac85a416382da058a316c7250c5918ae392862a8c531c9431447998e3a416208fc171023d04660b88118823705c408d46f98e421be235ac7230d691c4e38f87128d671c8c35946b18e461ac2357c7230d5d1ab639186ac8f27031483847118e3e1c42387c71f0e1d1c3638f870c8e171c7c38546f78e421bda379c7210de51bc639086f0837305cc0dc40d382e2034a347c02b0d1d1e2e123876303c11e2636f86da86630cc42b990b90fbd1e1e0a3813a8edf0cc43f087de8ed3091c0f18763a2221f2a3a3c15b0129085e2ca906910ad08461088337042d0ade2f8874680b7016c1f882b68e8b18d42d145218a42316a3a1c277048d1d0606282a484c30f2c00683d280b7016c391871f04c11cb6390871f16ee2ccc35d8b7888a70d542f8872d08a60e1a396c5f10d0b0d543b346258be21bf43a2445387e2452a227c44f0926114a2b7c0a10e4a1c842b7460d8dc23342229c7210e3e114a2b7cb370d762e02292c15b000e049e09381368a4331bc13d8ce289ab1bf4050446b8bda17c466c4435801243221c1c7210e3e144431c86d286d344240cc42efa0fe0e0a15ac8230ec5060624a83868293052421a40f186aa3272015c34d069203c401581810b6616ec0e88191801644fa093c74302050186064874080b71c8c38f805b212a049a02dc6690cde2c4a015c02b01e216ec030402b80b60d3419d802b00f20834078859d0e3e06042d985b70fa631546678cd3228a148466a82770dfa066449e87a50fae20ec15a405b869a0cec0158079041a03c42ce83490686016c0c887d30ade0bbc1c585b7054631cc8a282e708d633b2177c34d067600ac03c820d03221f4c2b785bf01e216742c6857b084a16f41f3879909a906462df834d0676))))) (q (q (q (ReplayFast.packedGroup 6 0x318c26a82f30f3a31aa3dec2610bda0dbc01587250e460d4c3b5859505ae1f9c63984d50dfa31ac5d189d10bb91e7605684ba8ad31c7c1a989550dfa15a23b5c2610c4a148c63987cf048915be1a1833b05ce098438f8ce922c21bf44aa862481a709842f6802b0e461c7c344827701a645846388cc1006a32ac07fc355213d034e391802b0e3e1a241a1833b05ce0dbc39083490cb6034c3ce82a1020203fc2c48583068604d407e90b7090915ae3b580a081a71c8c1b787210cb600ac38f868906860cec17382610bda1c942c48583053e168c06980350ad60f741ed81230ade12148b780131966187c3b5819b031207943de895121891ef63de82608ad71efc30f916f1965034e2c685890af612f4179844d01a645bc1e58b2916e61f02130ccdf0bde0dbc01587250e4615ac65783550a4643741308cd50bbe06b4518916f18c128c60ca81ff19cd250e20387d88c8b1734442860684c30d341a185bf0ad632bc1aa8cdf0bde19144a18a31151609841cd90f10fc60dbc5ba85cd035a06245bf81f296eb337c30f8ce695170dbc5874a31928615ac657835519be17bc1f483fd17fa07ac5818ce6928715ac518894319a928c61b7802b0e4a1c8c2c685890bbe17740e783cc928732542b58caf06aa337c2f7864519d616543f3839d12860d7a322ccdf0bde15ac65783550c8a16543f38a3105e63322518ca8b192a33241b787230e4218d45bd865a8c8b15ac657835519be17bc29190dd0c891a3e1fe80ee8c8b1c8c392802b06de177c0d6916f22aa31840cb82770d1e28c22b5ccdf0bde0dbc3228cd5015a32541a9852321ba15ac673494388da30da322cbd50c8a4554675869517ae33b2322cbd519be1914673861f014216841b787250e461c8463a8bd719da1a54334866b19d6197412c8bdd130a250c5ba8cc897bb337c2f78abc97ab337c673861f0bde1c94391899517a919163228bd7806a33225e9c41f07cd19163228cc906de00ac3a2464599da2f5c66f8ce70c3e17bc1b7802b0e4a1c8c6758695132a41cc2d187650c8a13cc2038bd297af0dbc01585a30c8633225ead07321e21d943f185c907362dac41c8bd3883e28dc1018c1e97970d4c39c4bc784be2af25e0d0f10fc627825dec0c90a1e04da5ddc0af00792ee630f8cbe8e8707d43a141239746048a26ac61f09a92ede0d981949767004c0c44b7786de1c9401587230bba0e6c3ec4b25964a2dda5d6ccdd03d62fe25d5c73d03c12bae34a861f13292b8e392872101422bac35c8ae297530b5c3b44b9f8ebe021a5ccc29302052e2e10b82b696db00ac0fa81a722ad2cf659e8b6c957b20dc84e824286b745741ad44838092021a1b7c36f197e0dbc5cf8b9917522e7c1b784830c3e16a4659448386de16b466087250e4216242c185af090631fc55e8b8a96a300cc392872116a22b625d4c6e10b5a33025d3c7ed0c0d28762f58cd30c3e28743024ba3814217ec019460d814200cc30f860c9743187c48f4b9986de2e6466440f3818603ca5cfc36f196d2e7601587230e3e0a5c3444b998b361664373c7210e3e1b9a5cac3550e710dbe2cd85990a1a03245c4913f08be003c1b74b8d856a02225c4c50d07c9274e4e98088970f423c1b04ab98f2e2ae25c2c3fd07c52e0e2ff85fd165d2e066528c85073e2f3a5bfc0110b060de41ba913f225d2dee231835e96f30b5c84f421b80561c8c38f821a96ef1f4c60c482d84fa20b25bac349067600d425882a496e7002c0df804096e3002c5ae4b6f8dfa33825b6c6fd0ce12dae0158394907300ac41c4b69943a18225afc7e110612d760df8188967f0d7484787b094eb1f943da81dc84c316342c4826094bf065452ed0dd10891f0e0d68a7a8443297411084930f85297639287230e42297424986b9168a2d242e18a5e94bb1c843df8b3f0b8629d435d8a5c967f1c8c3908b9f0d762cfa577c34306762bba594c7210e3e2ca45af86bb16b90eb61ce83ac96cf17cc58e4b65a1c61f623cac79503c52d8e1f4835c96b708140ca4b59a2ba0d7a2b5c56b22de06b46308b5783fe06523b5c7250e421daa2b7c3f10c2215ba59dc7210f7e184459d8aba96ab00140bf82549677184459d4a9d88c617522f3ca9d0e4a1c8c38f85e696a707fc0cc4b518c1e2baa5a6c6950dfa2d1e3398b3d869e20da59dc6bb15c928c66308ced04f631d24fac9f501c228c255ec46d18512ae655c87250e3e2af45614855808a21523acc0450eb12ce666286fd19912af63078abc966f335437e8cd28c17182c2ca4b3585ae011c3c54b33a1e21f8c2e74b27a0fa065a592c20303fe301a205c7250e3e102a590c1ff20d52bbe06382e695d306fc0d34a9f8d7641d254ec3f10e4a1c8c38f8ae90c1e2bba545ccaf192a0e7466a440b953a102c5454a9d87e21c9438f8a9d0c222a7a58ec04703bd2c661ce8a04962b1cf40f14a058fb228143f54b13873a457a588c2c10d652c3e0098374961b0c140f94b0b846218b2584c211042608b40d4403980720b2408f4b0789c213641c84b038c3e28743034b018c7e143c57fc0c908bd2bf604d809515f708bc05f4af98496061241fc1f5107d2bc61ea8579097d227e30f889e95db0aec1524adf838229b40d4818b05762b7619082a495af062c17f913495ab0e6c1cb4ad382ba082c04d4acb82062b1e26f811e958b) (ReplayFast.packedGroup 6 0x1ed407f868919ba1bf44aa907281ff098416b85f5157d016e01a8cd904c217d401583430676016c63682e705ae064c0ce81f50406305420f8ca5035609dc07f419d86de00ac2d183dd006a098416b84070e421c7c09e81f700923054048819d158107de01a826105ae17d401587230e3e078c3b487b304ee1ba434482b719b9067656186b91575064e66c836f00561c8438f834d0676083c8ab8ac315821ae42d183dd1675016e203803504c217d41b7802b0e42168c1ee805b032643a48ab81f703be067449d906c833b455c87482610e3e067449a86b9127907de02390df17dd064e8aa8cdb19b217d4391871f22de0c4c6668cdd0dfa1a54553899d169a2e2c13b8b6d02ea094a02dc03522aa336c1b7802b0b46101c66c82610bea016c8828bef008e064c0ce916f0626333466e8b4d107e2e2a0ceccd904c217d48ab819d042e186a0cec2610bea2a7a0c9cbef06de00ac2d183d9080e336439187210e3e16341a680330dfa337434386890626123c13b90e918ae455c3138acf194a014420f80bb1395016e1ee83d906de0d541a98ca5196e32142308389161d00d6130803500b6064c0ce803500b609842f6834d068607dc88281f283ef4554670836f03ee0fa411083f5001e0ff40c68c8904b230c4236865306c2096e3f3887084431c844918b6883ef4554670836f0e4244145f983f5008e2a640f083ed0f6232243f0801306f2063423182590ca5067601a836f0056016c13087250e460b3c0638255032606740ba85df199e132c110419d859e031c1308493033a437c1fa419d8066098439084cb07e5064e370915519c1016e1b7802b0b46098401a834306760b9c2f6836f0e4a1c8c3908c6f05ae064c3708ce10cba096402d89512141016e01a826103261b846708c6f05ae0d0c19d82e700b61c7c2fd819d152a2a3c35c83db15210676391836f0e42197412c803504c20b5c2f6802b0e4a05d42ef8ccf044209141ed909d129620da0c9c03504c231bc16b834306760b9c02d85ed0e42254c0c987310d89064e390826105ae2a4c3918b4912a61c945a28033176217b41b7871509da150c0c98b2f0a2e10bc0ce82210c46148c0ba873d0cba2bdc0ee8ce104b6097418a8697066106763908725168a00cc5d8836f00561c8c66785df22de05d48748c5b0cba2bdc56081f719c2096c12e83152205064e390895304c217b4093c3e916d1016e1b787250e4216342c481e500b631bc16b83f503ce003c0c48127168a2e0c1ec83db07fa113c5a08c890a82064c0c7916f16ba0f3c66783d5074a2caa0c9c7210e4a2d14215834d069243a456087d3164a422c0e884130b7e2a82093c7250bfa18040508b2d0d720f6c3df405b86de00ac2d1403586de00ac2d18261006a124c2f6871f06860cec02d86b90142048c2fe83d9024e0b9c3cb89552189049e13080350926016c37086b9014217f409183d9024e45540c98260824f048c13085ed06de00ac3928723069a0d0c19d820f08162ae40f982e707fa4554645860d18ba0d4c2ef81ff147d016e1308035092617b4390834d0676016c093820f08a624ec1ec8a8903ca4312093c05b04c200cc37e8035092613b42f6802b0e4a1c842c4857b069a0cec0ce812709aa0d6c5718997168a2e4c1098aef098612fc20f839508be0bcc1f044d584c200d424985ed06de00ac39287230e421c7c1a1833b0d120c4c13b82e715822d144a9819b0c3e177c84f8c6a824f016c1308035092613b401587230e3e049c4fb835a824f09843928721069a0d0c19d8ae3168a084c1738aef2192056c1498126833b016c1308035092613b401587250e461c8438f834d06860cec247868706b62b8c5a2821305ce0674149869c833b123c3908725168a2bbc230802b0e3e1c8c343819d07321bd21adc0330c3e45bc59b419d80561c7c391848f0d0e09843928721069a0cec5718b4504262bbc20f84610de9016e13080330dfa00d424984ed0bda00ac39287210b1215ec1a1833b03ea07fc308820307e21e944cb8b4505ce2bbc02d8313183a107c65681ab0526130c5c984610339016e01587230e3e317c5928687083e123c83d8c4e806b09841b7802b0e4a1c8c390871f069a0cec02d85a306b6135434386890626123c13b820f22aa00d422983dd15ca18445cd44538f4a2d4201ac2610dc23174660803508a632aa26ac05b06de00ac2d1826106b61bf43928721069a0cec8aa8ce90dc213545cd8997018e0f743d28b51041e45bc50e8007001e2eb226ac721069a0cec30f86110c1e2cdc8b7820f15b20f74572435b8e3e0d3419d812307b20f6c5be83f115ce45541078193a2de183202dc26100b61b8401986fd06860cec17385ed00561c8c390871f01a60b5c639868909aa187c3088c6b03260d6c4c8419386de1c9401587230bbe06b413082d704ee148c86e819322de312a26ac2610f7e0d6e2868c6681a71b8439089530f1d016e1a1833b05ce09842f6836f00561c8c390871f01a61a1c2b7865d04b2016c63982d70ad24282179c39b08c60fa41b1835b1919016e015871f0e461a1c1b7834d06920cec26a86fd02460bcc151820f00b60f642d142f386de00ac38f85a307b62d0c16b916f18d5034e1a1833b05ce0dbc391872101a615bc32d865d08c6096413085ed0f7a0bcc16b85690ed50bce2c4857b18e6)) (q (ReplayFast.packedGroup 6 0x2c2d485b514da062c5b88a9183520c8415d8026951b16bc0c54a8b971a216a08ac00b022a0b1415f871f8e3e062a08ac03b022a2dca544c6f30df215d429687130db929c61ea8396948314b437b4a3f887e02fa518c17b034d28161cf8a04943b069c2cb818893fb16d40e082c1035117e62d685f893ef08bc04780ba93b7139c27181448c470ca431149d18dae1b7431986f893971584438c3250e1d219e2a980ad107b136c26c81449073033c2ad814509b202b241ac0130b5e20a641483e5161e13842aa8529087602b23ffc395073216262a985888fa7187c30347c18a7203f23dfc53501f91ef60c682c303111e9600581cb03111e7600581cb03151e5e1d2835c8f2b1364261478f801606fc39647819f720e7c7d5476b8a6202b2396c18905fe062a392c4b9020d1c8e0e085b503511c865b881bf0e3f165c0d44715860201d237ac4dd0d691b9e2b087108d2f1d543f44627873e0d72311c5610e25183616481028c1716ec0d545e7821e009201cc4e9007117462aa855b08c1164618380a08b1b142c507458989b6048a2c1c3fb076202b22bdc2bd0ad115c619181010adf157c0b1456b813a025a2b4c23305f20282292c46d06bd14860e085b50bc514160b981710016141228bc16d02e22e62282c1bf007509762db825c89ab012400144cb85ce04d2249c64308b911ae21e82312255114e2dd8394889f111c314440b8f021fd2201c0110b3216741da826506ee0e5c1ca840308720fd626c83f38ab602b21f8c5f516f10f3e00290770e9a41941c28025032e123c0868277020d0e0e320825486fb419483b83850cda065a1b7c279164d0d6e2fb83e486a319ec520434d89ba1aca1a4c0c5096618ec22e434385961ffa19dc55d064a1a0c38743158bde2c72189c3070ded0bce27582cd023d0b5611e80be85a306cc2e78a5d032d098600480fc84bb12e41cc424d83d6296441e8b1c844313ac35a421b8b52061a10bc50b07c9081e295853108bd07de03a806f046a02f2013c0271551064e01389da82ab009c2824149804e219a091c02702a9033e01380ce81ff009c89640f1804e44c2069c027226d02b601385908143009c1a8402b8a220f9a013c0270bee451407f8c9d0af6162405083830976034c3198cc1196e17bc07890f10dd21f8c66280ad19661a5401587250e460d2419d8cbf03ee172c2e48b91035a0e6c1be8149146e20d415140ff804e17dc8a280d30c66330465b85ef070603c487886e90fc633140568cb30d2a32fc0fb85c907362dac41c841f146e080c60640f1804e17dc8a28383198a034c3198cc1015a32cc34a87250e4607dc4ca40ad804e17dc8a280ff06a603c40568c7e81ff1c8c392802b06de177c0d680270bee451465b85ef01420e0c66290f120ca45bc6298571032d034e01385f70dcd028601385f706de00ac887405b8ba21f62019c3e90053101c1f14027804e098401480330c6a18ec050805b19b21bf466e40a196de33a202dc029004e00cc31d82610c86028416b834306760b9c39287230e421b845a48b4500b6034c6718695199d034e30f8b36814303fc637405b86860cec01380330c860b9c31d80290e4a1c841a68349168a45bc10782a315822c143088520806700a413080270e4a1c841a68343067632dc65f805b0c6218f466082e718ce1b8416b895301a62d1430584ed0c22183c0fb90e3089e2b046598213083e2ddc64e4029804e098401980290c6218ec66086e1196d00a601980a104c211ac013871f06860cec0c98029196e17f43708cc10c6e0b9c63382d712aa148c39e916f20b60772014c0270c8600a48b78a8c80530d0c19d80270c860b9c31a80330142098438f81230bfa1b848b08a95019200a40034193804e09840c98207199a333c65986350c19081e1a1833b05ce028401382610e461c7c0fb8635040e31b466d8cdd05ae1a545a542078066028430f86e119c107de5dc8cb68327009c13086430c6e32dc3068cbe81ff1bf4639405b967232fa01ac0450e6d00a6009858d0b0601a42024027806a009c0648cb6804f00d466c826100561c7c02d80ff032607d48ab820307e22db41898c1519ba1bf40d58007012e0a4c0138029188227f41038bce832703fc02d803519b209842fa8baf0e3e1c541a6833b03260b3c24982d505a2095c13b81f7041e315c2f3856b08a61aec49e8adb0856093485f41f784ee336413085f500561c7c2c4857b06260a4c66e86fd03ee0e6424784bf0cee14341a78993106d07de0508c4119ba2ebc391871f0e2a16242bd8ca5098612543968b9715c210ac0cd824d14e1064e07f805b006a336413085f50326078c3d99065166207dc1898cdd0dfa1e5427682171882098401a831319ba1bf4015821b04ee19dc24784950732329210dc0070056094c0bd81a8842f00ac1a6833b052606ac292821283ef0dbc0158cd90e4a1c8c1a6833b041e315c2f381f718822e743768cdd182a1bf45ad80a1035a170c2ef8ccc83ef066413b827f043633720c9ccd904c217d41b78001008e2fbc841819318ae003c83690f5033b22140ee419384c200ac1898cdd216e3214312859509da1f9c1f083e906ba0e6c1ca8b8081ff016c01a8cd904c20d0c19d8c6d05ce0b5c3cb800701fe011c0078bee81ff00d41308c6d05ae0d0c19d82e70bea00ac391871f03c6) (q (ReplayFast.packedGroup 6 0x30ce619803e99b3333401d4ba78be61ce23f2cba70fc9335611780a099a717bc39c4a898bde2a2234bc10f074a30dc34b802499a30a543464ccf8be617bc7a64a898be64072523c3e9148d1b5654486d4999b045c08d84e9007d332626c8484998b15d42bf84bc99830e6c2478c3e997f312c056841707c532de20e8c4a90d701b4435807499670b1c35a4caf858a137c8864cad82de05cc0364c6d873a31b2246c4d9091932ae37086c4995317d44184ca5873a2d661a98b58994317cc2914c9d873e1ca264ac58709853236194868899170c640504c4b87f2312a2b6c41d095215b2644c31919112bce2cd859715e520b634a882c99130c6c3054af3893a2b6422e43f387ce053c1f9460d851218340d44a2f863606aa516c5750aee12324f9c5810b0e12324f8caf3145a03844f849e393c628bc06f89f2990b3a4434a8e8899030afc08d49e381ca038c4f14c7388ba31cc2304c7f864e058a63bc5eb0b2931d611780bc98e714a42464c7186521c42637c52d0de131b61cf8d1898cf032c633485990b2194a635d08f186d319e14a8252877f313c1df8ae5038a105c0d381a916160d442f242cb85961ad2631c293184131862e9868c98bf032c1294c5b8be6316a62ec39f06bd316e2f78eaa98af14a429883e4908b1d544224c558bde1652629c35f23020e121fac50b042e0fd41f34c4f877e0e5a245c4b9072d1226245857f0911312e1ff80ac989316241f34c239c6e11b474d49cd82d227325bbc5eb16ed2cf62f88b3c8e530d4c3944aef86322bba567c5b7159d274e02489d2849b011c1264bc18bd62f0252bc5b314ad09062fa8240822b06fc08a451d82d614722bdc5ad0af52b062d78ac08b070ebc2c14835906a0f8a52cc04714b1028e18780a2843f10e46114153843e054a623c3550005061615e8184977700245dd42ed88520bb20c0c35503011a6e26b869a97e716c45f94bef8b622fba5c9c5ad172503d632180f496fb0f145be4c45818a41ba170c63b05c1310e115862c8a2f030c28b431583d60c52290c5a90a41085e2fb82168da30c7c368406b860a01aa5dfc4e3177d31062dd839895cb16cc5724b9b86562e6a56dc32b15b530fe2dd83969527141454942cd89ce0d0a110c2cd04410d4626e835085ab112c16a44938196124a61ec5370625294e3218a52961f16bc58747638c861d8a0dac53b03690df61be85ce9873123c2304c37874a0d7a61ac007007a0304619c2c9023530c621f80ba985b0c1c615c5330ded30a62dd85a2984b16b41398186984716042c3843b06ea0dcc2d584869843030c1294c1f892a0e1260ec205217617ac30d87650f3d306e31b866098330b1413a41538c26054a60ac59d0b2e0fdc1ba843b07c51b463688c118aae1c4234dc2b90d351e0e8928782981b066c1074c099062301e3f08652980316e42d14b218be62c825fed0730f6a223a4e6c4d713992fe637e867697ef05b40b781388f1b1fec3c64bf582e605b45f344f58a321af427a4bf38b4a1a7c2ee4bef8b4a1a7c2ef46178dd2185a5f5c6fd0dc2267a18bc5ed062d2f9e0fa80928fbb1be436d46798cf21c4a24dc7dd100a126a414c3fd002220a45c24be385760aa25efc5f70a16085c22c853117bb2b6405646ef8a561bba16cc0c705b209525ebc3531ad12f561a98fea94e32ebc538488f8092223a3b3c355073a1d9a5e7c2c509ca047a035c06b0f812efe16386570d692ee611a80be976311fc24080ac975f0e5c21d8398975b046426f84e508b1274e4e981e2829f0f9421c83e681ef053c26f80f7066a046a5d1c3b5072d2e760029150973715943874b998be616525cbc52b028a11044334b9384de18dc3314b91819213cc2868b8d8b42118242bc01110ad2e0e2d085990cb60b1c3314b81818e095415d825696ff0ff41f0456d8aee15e42b64a458bee2912507c3dd07ae20d22bdc319031a15ec51d43f5887218fc103863f141e0fd422f4b7d88ea447a5bdc5eb10610b86170829114a52de61a9915896ef41cc5bac765146d2dbe2d983b30b4e17825b6c0c722a52dae0e085e096d300140374b5d841e024a5a8c34b0672084a5a6c04717c52c6e0238bf4947b17ac58149ff82da05c458d8a3d01be27fa5a5c5ed0b292d26023804917b12d160b9816d01292d0e0b9816d1683107c04a4b3b82e605b40b7800516752ce60b9816d02de012459c80471682003c59dcb3b00dd2d061a3834106960ce42868aa296770f5c04a4b398a1a302a59bc2790331154634f865c862f1b845b441578aa20c5c0ab4b2f8e964332596c5a50d3e178a595c63704a51cd639a824696531b3c3884b27874a0e745df49f7887e27da592cd691afa0e746ba4b0585860aec0d44af786a61cda577c0a105b20a92573c15b0f520304297c1350a5e03f2572c3bf0729131601d804108920c2a0c2c345067a0aec0f98184898313142bb84c095c7136c25d451d886214743ee4ae1857a08b40cd81d095b715940b1445187fa114256cc4e109b20e5a567c6910d12128c35a41f183de07c40504683864a1574341871282130c0c0844ac3883e0f8a560c38910722c3c298814494df18bc537912a957f16ec229839909b60f5255dc5b922312ae626e86ac95531d2c0114aa7853206aa550c46d06be036454fc7770fd12a662218b0a952b10f43144a93837e) (ReplayFast.packedGroup 6 0x4374002915509aa459a8b8c3530a46437441887df211e1154002841f072a0e6c1ae835f07d2118c2368ac307c216842fb916f22aa0bac8b690b0a2df0014592916b22db187c5e085c9035a1a4c3968a410cb545ae0638fc6a2d30304724516384e606328afcc65004d455613c8abd0f86065a8a9c2c7069944de2fb9136a237062c88d81a8a1af1b7c86b515184fa0fc25b1c39b16c5453e2fb863f0b45435e12c8662a17300141f08395157e04a4224806ea15f0d3432d508784f2421a293c0c101923cc222ac52708aa42b2293c4550a4e3af27eac59b0b2e12e43464b2386521b9a329c3531731149e22a85a920d2059c85c811305d703040648f3e8227097c23683530bd62dec8518771211e1f8406d80d907460d8461b86510ca60bac29382b907da044c591814296eb09e443d4a4785ee09d23c4d113040a17ac5ba879e88ab11543c480c9024e3b923c4c455218217bc3c48a4708aa0d4c8a79150948f032422a907e8e6b09e439a445588aa1e2409383530b5a42bc13c90d70bea17bc811901f1faa403410b846d148d435e2d6812701922f1c80850af88aa049c063915e88ab1e241a9915308aa09e47ea8737009203248aa4fd58f9a21bc8574455a2d20d4c00187e922a616b486b80cb1faa11b422a50d7a1ae454e3c483530bde458c13c80c90b5a45ac39b8049178e454a8b5c7a30f9a21bc44d9152a2c7458c8b4c0492282459e06480c71cd91e26064878888ab16642cb8353219e0d7c1f4839b07ca11541cb50e7a1ee181a3c4c78921ce45047c591659cb643a62f790e8a1cf1e242cc8ba70092459406390e6a2cb0d5c1a980490b5a454c8aa85ef0b5245048b28e951d32101c8a88b7703aa428a8b2c5a90b32165c1cc839507c6444426d84410a0a0f525d3c35322c62e9c81b51638bde2f2a8b0c5eb146d1e2609385ad202240341a9859b0b3217bc0638ee51f6e097c236900f16f6428c3f082cf05ae194c3c49014a2bf03247db515b88da30da8abc10f01b1108e1d285e68837108c20d80ac97bf12d4211839888cb165c1cc8baf0b362f7a1d1c3a308ca0d7a4fcc10f13f12f7e20e8bdea2ab450474b5153a2823a6a873cc6521ce39b28a8c0c9228238da61acc35007d453e13c9149a17a226a8a3c51107c92e2e2f88b8aa28b144436e51439d1a187c74447e58fca0d828a0c5990b2e1ffa89dc35309a92a2e2f58a8aa26f44ac28384ff197d2a2e5458a36a2671c44344513195b604e2896c2d7048d44ae1f38cb707c9448625183bd072d44761d28bc08fff2b0c20f8b430ffd446e13b8259157944565a190e6a22709e485d511187ce43f41f148999132103a885c1ff216544263469103864a1b9a87ec3d708a6162462050f384fa2fe2876c3bb21d7128c1cb47ff8ffe0f9a874c35320d5439e561841f08a6312462050e585821ad284bc0c7212d42b606490aca1b703240608f22a1b303247f650d181923b0240ac665102942e606480c1217131360648eec82cf03240608f3a81ab059c0b480d48d371a6c6268112a1330d5484c50c181923bba857c0c9218141a606490ae9d7b032475e4b1386aa2c4a671c2bf022d334e0f581e0824f0324093835519c6011c86885a91c1a334c7054ce3a0d20d542d78ce2a16b3f0c0618f3aa0d341a485a50cb83d641e285ac5a921b642d486c90caa1b7049c2d490691c1543661f6902ca1af031c7e250d18b5e37ba834c355000641a2865c3551dda431623690cea18316b481c50b98b5a3d0285ac127216a42fc85c835520d2011c00150bf8b5a16bc7f850b98b5a16a48185069873a166483450b58b5a3842858c0c11e8142be0608f3c9df717bc2f98efaa15b0304854c0c71e313af60608ebca14303240638ddea12f030478a50958b5e36ea848c5af1f5942362f78cab808e2e523e2c7710f8930c611c8c308e6317b43988caaa11708dc895508987da28ca550d0a90485049e2d780c9024e2a840638fa8a10313842728bba824f032455085ad1fe23fb41aa85ef0b2a166c2cc8ed921461cdc16782d703a63fd428886db07ca1b7c0934ce38e7217bc7f64c558f9a09123c4c5110f112a860648aa10b5a16a4671839d164a41fc236835f0fce0d540638c551f8941fe0638ecca0c7442c3ec4ce3818e3f0a592c0c71f912a860648b2520c616a41aa8aa1073a338c236835f0fce16545cc90718bde40da671c3551dde334e2f78cd2954303041aa85991d2a40b47768f3b0bde11b412f8aa11afa02bc8388ce2a0c716b42d49031207217bc1aa8cd38b2a0e742cc90e30fce418a592c0c920fe0d5402484d50fd2334c1aa87330ee616a41bd800508da097c670835f219e036c06c839b164a0fa409f810d008205e403a4cd386aa334c777507f8b5a40e402485ef172941ee0fe9142a0f317bc0f04a5f8c3e06cc52f85cca0e3291c2ca506f8bd61ce2836c35522b941ae024873880530fa401487d8a0d31fd43f490638fb200cc5194b198a160fa458c50618ec2022282fc6930b9d416e2f785f31ff941660d582bd034d4156057806c9fa717cc2fa90549d5717bc2f98fd29543043c5504ced8bde43c25a7c27d169d33ae14f81a899d3032473c4b1987ce101c58c4ce784be0362671c00507ca04a40374ce1873e149266dc0af000a336a66fc39f0fb13376236903895430e7c5504cdb9776)))) (q (q (ReplayFast.packedGroup 6 0x1cd639c873503ae421a853c18d214e06228e2c23b14dd470e119830703e5470620283e0a37f111c53e4d8f8bde363a8dec44709b60f32548c5a915210efe2da83bea37716d42fb89d8838b16d40e281a8a373073c8dbc00b031515463188550946f09ec44d4029a1c600a23d3ca370f4e1f628dad0dd14f146ce36685a2a28f17dc8a3402b8bee00aa8d8c27921e21ce484f906503aa066288cc5b1223146be0608f3890671ed484e883294ef09e453b51ad83fe06761118259048a1f1c3e490650f6a06740ca4223831606340d681e5044606528d5c4d90d1946a60c5818d037a07c28d3c29b041606aa8d2c44321ad46662ae8c70a237178c86bc23b0c592a462da8a90a18318c434f865a8d8b4274169824521ae1b12600c631180141a62fa85f3205132c637e86c0977708e405e4a018aba1c2a34bc44907a9076e34b9069031e446c8c28a01196207660ed81d921652b7e32e879d23311a5e0898f8b047e41a406e911b08aa16ec56f800508aa16ec8aa906902261a5c5dd902c8d2f43042f4919b0be6204c34b4bbb800a11542dd91552182044c1a98bbb21e206b43a684231afd468e0fe8e98a14f09640d690a6940311541a9800514021cca8d0c2d72155467e1958712a1a317cc86847498be21d228b2c5f122c9433e02390cea17709ec85d519d8bee204a8ccc4e30d65280684e8a0106dd465608780ea95bf001456f51518382062288dc4550b6e446c85c919aa23746642db90c1232a044c88d4697a05e40fc34b8d80a237001422a915501ba0d4c6bf9151205a0e942ca919d223542d631890b4a3330d4c22a8113232a00148cc469788da1a5a8cec753035a179a8cdc5f50be6410a8cccb251f15430608990c0a32f080c0f1510b84f2442a83fc5b720fd442e16b910aa0d3044c8345195818246523b6c5f50ed946560898f3c8edb0b5c3b651938a6a12128c7c25f231d46463e7918f85ae09128c6c7e7186d462e20f825ca31315743885187802e33f28c2c27904fa3e4285ac69f216a19748c1c533090945fe0648ef4a2fb0324778517b883e0e628b7c46322dd45e61dd86a90bb944268848686a2eb1a7c5f985e3047627ea8b7c6930cc145a642386048c8b17ac32240ed8efa03b28b2c837069e2fe28afc53503ed31ae2fb83e6953f080c4e946978d2e2a7c61b469788aa001434b4b7b86a631ac5bd51558a0a455234bc10f0d2e1f0c06c46458c3e19128a8c00522e2457a88ec631216943b61f483e0a1d3030472650b98bee446285ac69f0cc131265a1841f18922b0a858c10f04b20362837c39b0bcd2a160ff8a848e871a7c343411388aa0d4c08980c90e8616ec2d9902f1f1217ac002916f02cd1d0e837874305d541be3a180c90226115485a90b1216a1d0c064811308aa00148378166a16b0d4c06487430bd6044c0b390730a461ed406090dd215a30ec0ff84d5062a06648b48dbf04f6107c7a18395073243b425a9174a16308fc06190b522e23c1a837c0c122be3c1a3a1c0c9022611543a1902f20de42c48b88f8ca163037422a800522be3e32837c0c90e86031c22a800506a63f1c2f78b249963115488e4743822603242f580dd08aa00141a9906f0e86031c8af8f5f18a232c47c982d7216201240238e5b1ba2107c1ca8399076e136c8b684b522a23e42858c7370f721f344194cb18bee14441f3841f22c91d0e2f58455000a0d5c1a98cb11f12031c8aa8fc321d240d416b87430092011c74a8e0b083e0e5485890b88e871cdc3dc87cd0e8543a62fb911521d23a528b8c005038206a4125818aa0df044c06485eb08aa0d4c8b880c720dd45de34f818d22cf1984616865ca0df17ac0028b2520de43c42918c65008e41948b381ff2142107c44e839507323f2c1db84db096a45b28bac3b722d945ce1db862ca2e300148b7c0c7164a3f0a8b6cc4b015a14041f047438e86078a887c5f7221d457e0e08a910352062c0c4872d0672163c1a3827514fa2fbc15251558f1e2ba40df8b710352062c1158321160a028288ec00506a62c92881c4570b454346878827f20ca2d4a548ca6d0382062c5488188a163110455f50af960a009a83fc68d0d0e440c1cc41138bde044c064907f06a611542dd8bbb037e06b4778911d1a5141fe22a800506a63af483f90d1164b42f48aa4b038db61b4c1b0c31f0e25044e2f7835310621d2c08985bb019211545dd81ad037e0d841a984550b762eec2918b0316492eee002818b031206a40d3911b160a092c190915e964b0d4c0d681bf17820e9426a8d1696070d4c41887df211e16ec22a8005083e44541ca85a10bee0e6c1ae835f17820fa4231846d035a0f8488d916e86c336041d285e705d5044e1a98523106203248b6859d0b3e16dc0898f8d1f2203040638f071ebe09f45e38f8f06c2135472d411386a6148c418908f164a0bac8568113216245cc1b0c61f108e423c2df8455000a0d4c20f8ac307d20d741b08b030c060e6c23181e50dbe0e4c3de90ae964b437422a800506ae0d4c06e915522ce107c56183e707d214ac1ae836107360e94231846d07262c942a984bf0b0e137426f84050cc22eec1378d58a2db0d4c29188310fbe423c0648455000a45c47c684d51cb6107c1ca839b06ba0d7c1f4846308da2b0c1f08f8f0b4217dc8b6517186a6148c22a917122ce45ce26a9168a2cf) (q (ReplayFast.packedGroup 6 0x28e45fb8b3902da05c46418c910bda07ac3c58a2301be27a25ffc3e9228d2f361ce91c897930b9c5dec0c7026d2d7604f88ac950705b40b78bbd026d05e60078178947300d461d8a1382da05bc064850d026d28461cd8144935b18e434647a78bd61e9a28bc3e9161d083683e8194806b00d40b6816f142500d60b9816d06960ce45e4851716ba14344d6800b135a003c5e4851718a22f0c5e4834b0672145c106816d02e2030c0818277068e05cc1a0834b0672302c55181fd013e066445680350f45275683381e2937f080c5f849b1936226fc02989d4935b42145e443d182e605b40b789ad07a228e4541804d142128e603e80811471226e44d90e0979303045dec511099505e60b9816f195a05e40374a0d8b52454240cc8190f8d20761aa881c937b0db422f49bb810e441c0ca49af8c6617dc61444cb82da05bc1a0833909950c362fb830c935b05cc0b689af137a26b402989b5010626ea4d6c17302da05bc4d68083135526f60b6816f00a201fc0278a08935f26bc0278a0c935f05cc0b789bd00a626ba5dac49519852d466018bb510fe2ffa59dc0e10f212c9e447889ba0ce226a509c0c1026d28360b6816f142601f45064a7584fa2cd2513c16d02de0d0419c80c9177a132a4e0c5f31381270e0b9816f16d101a60348006936f0d4c8624457881a0e1a0bcc17903ca05b40b784570a1a2ef45fb858b0afa05b41a0858f067226da22bc45706a631446058cb50bde2ff222bc17302da0d2c19c8b5c82f301a40f283e902e605b42828179000e2d0c0498b3b03ea2fdc167913f197632645e185f314ea189a0bccb5102f10dfe2f781de82f314141ab89c300d2162c1bf85bb14da29c40d3800702f2044c614845719690dfe4e1837f0b2e05e40d349c38b1615f40b683410b1e0ce41ed85f717ee26de17380c703250dfe2c781e514fa163c1ab858b0a0a0f341f4857d067210941f38b39136e270c2da85b90e262f345138c0f1792327c206839f06fd289e2c783570b160f34593861f07562b2430a8b609387163c1ab858b0a0a0f341a98b6b144e270c66585f31625289e6518a3d193d270e2f583530a4620c439e908f0c4e27045da49b78b1e15f421283570b160f340b9816d194e2f4460b839f144e0dfc4e18083136d0dfe0b9816d06fd2f362c7857d084a0d5c2c583cd18262f346518cd7073e10341d5425b986e096c44051b98b5246e2929c63d04a5494611981d09967276c16683b319662a32533c63714cd493e164805ea49b14c42435235837a099c38fd2350e3d16460098a8d031a06ec2c8524b8b4e178a25fc55b097d49262cf819f04a5217e2dc885ea48f48fc0d583270141306e13785ad183548762d78013038e48740214c53873a314a8f7c64301960c748f752458b52072490e5243a472046a920c40b07091be607a920709b2156c26146f58b720a5491f46f38de61be427d8533240d1ace32180cb0d66319c5df826f0dea124a359c6b3069a138c22e523f835208b40d5523d8de6290450c86f6a4770b1462f523989be139422e4a1d846a287291bc63d20ba47f426e8cb2a46b00140d4859f04a548ce11c80bea46305d40bc8662962f16a458b522f89b214cc0564aed84922bb21c1c2db070503ee07d8006a45b1f041f04cd586423352915c129000d48a618c82a8a44f16bc0c447418926116c22c863b0e8148961178212a447160407e453b8a761be2910c2a1054a16e40d3457b8c6e09bc2bd521f84662c3290ec2350311486e29a8486a43316ec8aa5217860203f290ac3010f7d286623d91e685a31a541d282d0857f0afc50c5213808e1caa645c2bb191548462f781e290c316e41048860a1cf439c0ef479b945606cc3cd8422a41f18dc12a50cf87da433a906cc630526167c0d44a1989be28624f8c0cb0c8621fc39982770ee642c412949e393c627c2905c5a7078217822abc5290aae02b25eecbdd0849123632180cb08c212349034a8d80262a32904c0050319481e32180cb08bd477662b91dca40b10f4585520384ce0a1c62f520184de16b40c34c21819630828ffc6e10c9d47de14b8690984312cc14b810a8c1b0a0c061860d23ee30828fec63d052a16e43484be394a62f8c3b151fb8dd20ada8fccf6d1d8211b47c751f7850a47d61628102a3e7130425f84db072947c6063813523df0c8c12b4c5f8c86317a8f6c63d04ad30862cf8c20a3d718f4320870ca3d30a4c0d1457b8af609528f3c63508bd479612187c720ee307a8f1c32104620282621c1c10b52061c6218a6c8d5b139c35651e1894a047c08151df8b3e16741f2845f08c214c48eec4d907e50bbe1d082eea3b714a426c85530159475e8eb8376a27b053c89e83e6a3b316241fd80cf07cd475e1bc858908bd1dae1bb837509b21daa8eac3fd06e9474e0fe82031f1947462db85f8a39f107c01551cd9482198a8d8c0670f811cd613c873503b246c28bac5b122e946a600791a8a3970d5439b51c986aa0bba126c5ef04992cd62fa8b34a2e316d48b851798b6645e21fac5f707e904561a28114972f2e5c2ea4a578016295a2a8c5a50aa1469e2dc91a6a18316948604fd38bde3f4a890c5b72241319e31d8c6682a710ac0a940a5801a0292627c5b3189d122e2db848aa29707fc2f9914a842b0c9c10a41238776048a8e3c2cf029604f24d9c5f31365) (ReplayFast.packedGroup 6 0x489c5e4c32113fd2f0e23a80ac977b430c4d88b7e976b03fc1f24bb387fa05ca5d8c27f092a03aa5cbc43f24652d464da814f0962107c20e845b18ae269a5a7cb4f15552d362738b49887602b25a2c4b507312d0e0ad8102967735541ce8d568f031e0459cc3a1074a3e9a58dc4ff07c92c5e7f68cdd1ddd2bde115820e95df08f431647d1899a1f42560c0c9027502ae11480aa95470b1408b4a9b8b7631045d7855501592a5e61084b302da04c407a4a91824e168a547c13705f60b9a018c29f097216dc6208c3f035606a40038031151e29c42ed89ad16461a2a547c57709ce26b4638868a8c2f187c30b90f0950718ec065829504ad28e621c8a2787820dd2512c55b06ea10e43b54a138c6a11f42bd44bb89b212ea507c1fd13a5282e2fb87fe8af7282c22e401f803e15ea505c01f23ad27fe00f90ae93eb007c66a476b803e1daa2c8c01f0b2127ae00f922e93d3007c8f149e3803e47724e1c01f22790fce00f83f2936b007c8ef4557803e155a4d8c01f23b526ae00f8c8a9353007c8ec49a7803e2f724d0c01f248d048e00f812290cf007c8d44839803e2a4241ac01f22d920a600f90fc8f23007c888441b803e106a3acc01f226d119600f84648b1f007c89543f5803e0fd22c5c01f1895162600f8cb68b0b007c65f4583803e2ec22bec01f105107c600f81f08ad3007c57744cb803e283a201c01f0b110e0600f8b9686b7007c560434b803e15a21a3c01f10cd0d0600f84028673007c41c4179803e160a0b9c01f1069009e00f802682ab007c0aa4149803e0522067c01f019d03fe00f80fe815b007c05640a1803e02820b8c3f707c505be00f839323b60f9a0b6c29723d901b60318bb8806b057c57e401f82f205bc0b9806502da05bc509801f059e2fdc09a8511018e319416b8cc6803f284c00f806d06aa1cdc3dc8035067104ce2d58c00806b01b48658cb4803f05b40b7813309da04dc0648005067200d41f4806d02f205cc0b88a8f014a2d045e189a91816027c451872b0eb21d340f2801f035a489a19cca1317c900d619c80351426302a01aca1317ca132c01a858b0afa0d041a58a13068e12f427681f3026601b451c89ab070201fc59d835a870328e44d5838101c205cc0b789b089970dec09984ed068d0e060b98171134e26d44d04347a28e0d1a1adc9a700a2132a19cc06d02f228e42c5817302da05bc2c2834b0672284c8a38b45080e0d1c27683dd02660d541ad8135000a049c001809306f20dd43fa820f090e0e6c6008bb507010d6e8a3834709da0ce42be871106820b9c51c8133168a101c01a857d1426162c0b9816d168212f4036834b0672024c10791fd0f210d1e0b6816f06820ce45e4813880db05b40b7834106722ce409c8137018e01b41ad82e680db05e403683fd1672278c0b6816f026e05cc049809508d60f6401a857d0192162c4e184bd018e04e41a3834106960ce45a682e7041e049c55d82a50b1e011c5f48bed0c3e2fc24f1c16f02f205cc0328b4902f2169c01a857d02da05bc59c81370192162c4e184bd018e04e451c834702e60d041a5833902e2025404983fd07b20b9c107911923760a9458d827513c6011c5ed825f17c1270e0b68173168205b40b78b39026e01b44e18b4880db01b40bc834106960ff40f9406d967205b40b78137000a05cc0368b489353032451c89eb184d26962d990fe8717165c1c58374934716bc5d94133951e284c0bc8173147205c405289a3178604cc0878c269347284c0bc816f02e601941a3834106960ce4551413394262d0c605809f026605cc0b88a13135214446328a1313d20b3c0b7817102e6228c0bc806516862d2466385f52136268c0f58cb4826705e40b7817300ca2d0c0b880a5142628e411f8a831786302c5f28c27013e043c4d485110266331c16b89a493d7043c5e149e58bee142c1f349bf84b221b24dec63f08b1163e51c816d02e2163c4fa89fe8b1f28e40b6817113fe039407189e487a300144de4179937e05e41e8858f0b0a10124efc00b162d27760d689b983fa424c44749b580a6268a4d0c17302de05c44d389dd00a226821e8d14707a126ae4d589b4934f05bc0b889df02e605c44f5804d134d26ae0b9816d02de26ac505804d137126ae0b9816d02de014c02889aa94470d4c0014a098be22f2a4dac17302da05bc5128a09009e26d21e8c3d1137f284c63d4505808e2bda265c16f02e2277402789ea87a3288c26583d1008e0d4c513907487a3289c0fa89bf0996012c1a98a230afa0d041a583390a0a0f443888c1703e6304c0f583ed152e185454d43d1808e426c1e84a8f94263262282c1f5137e132c0238353006a162c2be858f084a2a3c10181ff180a16ec30582770a0a29b45a8848f14e12a3e0fa8353182e07f462c85bb034e06b4547850517a12a3e51c809f151e007c0878c2e951f011c59749bf8996288c0b9816d144e2f9c4df4a278be617d467249bf808e0d4c83a44cb86a6288c265816d02de26fc0bc8bfb17b217d45fa907516722ef24dfca2302f201241a98bfb0bea1cdc3dc89bf03c5288e26582cf13d305b40b780c70269132e1a0833905ce0d1c1a58a270996270c63289e915451e465da879093d32fdc59c89e903ca31ec0ed8cc719320b5c2fa909893d3288c64882d713d1288e66382d7196a0fb40f58a8e93d3))) (q (ReplayFast.packedGroup 6 0xa4c0834b2f86a6043c59750cf86a6433a82fc005142716cc5094bf386ea16c482f8bf30d3e15e486b924aa4cb001491dc09b012a2bf491d8afaa4c744dc4d84197a0ee065c1c25261825e2dfa92fc44901712bf68378afc832f419489180eb003a065a1f9c55307e549761f6824ca4b707fc73f525989b61124056525784f609f478652558ab60f8a924c1ff1dbd491e25180aca4873b342368fa88d3709e413d869aa47711141ba4499900a126291acf071f2212547bd4f9583fa080c7ca522f8732107405643618aba0d82913c31b004d48262958553015947f611780a0a3db07ac42a485990b209124f6c9ed21891f4e2f587d2a1ff0f1c0a284e50079319e63382950b7243fa3e8c2970c7a05b42db87d10b4509b614d828b014109a6134826d014147ae2fb850b07bd22f649a88bd088a30028f2c005197e0e5a8f1c00507ca16641bc51df895e10742db8b4d072d47762f88a11040647ec3d951db8c7611828ecc0ef11420f244ef91b9039e018c02191d7858a2a02368c2030da100a61a9839d162600a42ca4a598eae29625b2cb65218947061ce89e08f3709e43cd4c0d845a0c8460642c98592045a8ddc5bb034d040e149923f020602828d8c69f0b621d0c4d68705054146ae2848b7ea353004c2d78b24a32f14345c483e10b42107420b845f08c2312c26c85350159419e5ab906716cd33962208b1989ce0f32177c35505dd293e0bc837894270ecc67245178736145a3c1c2170bee2c622b7c5ab142511c610189c1149e4582159c3270add0446060810681a3034415984710f060442342c685183d460655781868d971b2c5205173860246c2577c44b15dd45b6063801ea2a3004c41c513d818a190c14990ff04a544de2bc8587097928ce519918111191b263648ad0a257033c1ba511f87ee02b2888c39d0a49328e2fb8b8523aa430c21d8ca285e7001414f82f2a20f08145bb50ff97b2294a87ec5030af215d48e050e18a0615e42ba80f50ab64702865c47d23cd43161aa859482e3105c0b850af94ce2c4460d509b8d1a1a2418f918897b348fc0d58b0517b1421617b85bb191248fc84250998952424e23c80ac96bf2d7c440508987f60fdc20e81790b6e43ac0565085960a028283ec5990b4219825a2c5b7168941be21d84490129417e1bb8bf30886160a32ac59b0b2e1a3432a825299cb169c1cb83951472169c65f44bf872e12fc1ca4c7f8ac6024463f4cdd891e2e42597cb2f0041334686183fd0b320f8a17dcbe50f520bec07e4c75835a2a32179c10705e61a325aad05f0d1910fe21f8c748ef31d2c3bc4af984a6095416782771135217e2cf859b0352062c0d38bc903111bd62dc91a7247e028236ac27d23c91b4620687a68d9f0a5442f43298196007a178c0a103e207240c442db855206ec050424b84961b4416d859d0b721b5216dc2f1065247ac66b82db0e2246243868577052a334439186b50b5a09bc9048a6685b7092c368832905b61b3c37a86d58c460f9a125c32919ae47ac1788af904d609bc050822d0496095c14a81a10e1a1b54887424b800a092c0c48597247d2be6128825503362be2178c32919ae08ac050830703e21eec01391eb16aa094414a819b05e21c3439685990db50b6e16d80a1041e335e14192348dab166436a4af9800a2be266ac39913922ef2665c5b7095e2ca6230855588ba0e645d785550a522b6405647d18b4216dc1cc86910ac20c7c594416982d21f424d5c2f71355331e27386b0998716cc2f191730bbd32fe2ad876a99771a7c2d286310b6244241c49174996f1a7c318911d0a66197265ac319031a062c15e834a995b16bc8aa4ca789c646aa3a1c5b10e85328e2fb858306c6141c1f24c9f800a090c3e287c708c61d3483783768f8b090c3e29156993308240d14c81a4861394640923a99230fb40f58608942301248cb4821802616bc410818904b206b48ab85e708c62842645c50d07fa0fdc1fd8475015a320c2af85631721320e09e813705f61f021e8c50d136a001c1fd83d106ce0e5c2d0849d07e5016e4e0840d00b531ee1f6862698eb023c63a4b338d2a2cca5b3c1ff16cd2f260d08bc898cb16ec0d44c5984f628aa628c09f04992e5e2298c3f08720d6a049c093172e026a1e5c041007611241e54c4b826e0c7409d4c3ba1c61f9c3ec803306b9309e1ce8c26986f422467e4c2f880e00aa613c3a51ae9305e2cd850d182e1182610c0b100dd19465af8650982f166c2cc850d1827278c22f4b818a16117a58dc45d09f2033a54bc0f513c6481a2a7c0c3152d105606382551702009a187c5f71635054e215861302a6202c20a4159861e153c0ac4c0f8b0e137461f842498170ccc19f8212980b44d411583330425294613283b514a1300611780ba8e1f0ca43874a1788f2300450b8c038b420f92600c59907c92fee1b98371000a2fde2cd845e97eb0c641a5401f803e299a317c23b0c5d2fc61e2911e97db0b5c7f4462f8bb218ba5f4c41f07c12b462cc8ad0863b0c740b14be7805e04725f2cb9d21912f862988bdd888202b2036c44500d902ae21b80aa946b038451a4bdb8c7612ac230411fa3a6396a081c1ab064e2c140d481030216137c0df811e97b30bdc18d80a0945f06340c5824f24922106517834a8fdb187c2f589e10c0e1fb44204bd1802616ec0d381a9151a) (q (ReplayFast.packedGroup 6 0x3fbc7f681eb13821ecc83290bb1eda30bc1a98fed03d627043d9875f040611c42418feb013e0efc5eb44bb8bee13fc4f185f707e613fc25d86d30db60d842db8575063e19e44708683258e20f41a9914707f63fc41a98e791fde2c2410189311272192449d44bb8a6e0c3a1f9c4bb07e618fc96784fb0bee1b4c29b8216a59f0fcc31f84bb107a291428583f29f2b0fec1874ae386f2100c1bb43c3878602b225dc35306aa15747ca929f1fba12ec5718144a3d7001409383769693447c23c91eb16920dd27cac35306aa1a0485c85af182e3f7241ed29f1079232e08788ca994716ac0088ca2907b4b3c1f9c83d228e0d542fb83531fba447c1fd83f2907b0d4c1aa883d1fb931468168e951c1635f47ca8c50a5a3187c46a51458bee4512967c5f710260e3c01552cd8b66276288fc3fb223d4b2e7da86fd1f5d238e43e8bf891bb043c451404d91ba0134027891891bb238c02888dc91c312bc1b048b1929622c402788e0a593285c05648bd86a60f945e98e791fde080c45e52c7958614ac5e952c582b641ba604c46d18114b0e62284b10b3e0e62960c5bb08ba14a423052af8b662ebc9578396a57f14344da52bd8bea077a438cdcd19f206cc6f8467d8cfa21c295dcf031a6a06cc79251c58a5610122ecc5d923892cfe1f68b3ea573095c17b8252960f2c1c24252778a0649da83dc2d720f529ce13f8a7311394ade13f8ab514e729cc33b52b5815a10142a983de967f2cfc18a52b3836617325eec395073212dc5ee52b18a621012957c3bb01592ede0fe8bb6a55b06ec0de80a0a55706ec0de85ad10ce4aa613980a0a54f0e7461d4cc19666330441746ab8c6e09bc60d8a6704aa44743559228a54b10040088070974b1c7438c871b174949361bb924d06e94a8e00581889637032c1fa402f805e13a41ea45d1824e166c2cc85d118ae2c6c22f45d1824e166c2e84c5798ae138405645eb8dfa17aa950c4e309250cc637f83309787140c27c8bc30925088614b82208e4b0664203872496ab123c5aa5275982e38327eac127065d1c960fa86ec8443049c39282211fa945ce8a381b48de718ec23085b124e90e0e06586f306060e0a64cc00505ca20948a3851122e604ea0e1c1c31931272e19d89cb0731485690380c90ec6485409d47db881a1f6c508489b8bea09ec16b889aa53f03241fa50d384ee434a94ec1270b36165c938d27104a5296e222920880c7018c52d4027858a009a94dc2bd0586317a94cc61f0b7e0fa41fb87d30c52213c48f8736897b136c25e47458b5a1d12106c04903fa0832363c5f50d8d4a5e0238738a52b16a480b529383d6439a5a3c695168d457e1a98ca099ab049c00283fd2186475466a83e104ca0e2c56c83af083e10748af80ac99ab049c2be859d07ba33525dac3fd176a2e12948c42101594a3e23b849f08b12d168758127000a0e545a28179015a44a41f0528b83662d5a093c5af024d4a2628080ac907706a40d581ad03ea20ea943c3fd06e54a162038470a1d70ec487546178dc2265a2f5c5eb0c2d20ee5bb883b178149fe20391608a770c2429d5141889e2a541ca493f927e436630f900aa17f0ff48a341278192049a674c817092d11560608f2c824f049c22a8fee82fb17bc7f04127824e115406490be824f45046748455024e05f486c92891fba3dac06292871e42097c889827915414366945817d251e4504674845521b64a1486c878901923db20bed28b228233a422a812701924a149438fdd0406436493f861f04be16fc2cb840716ee458442e87cf082e21bc3148277127e05f40d4528f880e49fa946c6e90c3145068a08455024e03247ee4ce988aa33a2944c455024e4a22945c0c708aa03247d452899f4e032c7ee528788aa032476c52858b5211540648feaa5071ccc3b99156a4ff165c93f8394a5030124863527f8b32165c1cc83e708060f8a8d2c5e3234a177293ec1b316b549ee2d485b32237446c2ee525ba4f2496c72b527983fa080c7b9527789f202b293ac69f0e861a341928c10a4e7197433184e3162149c65ec8256a3c34784085437d874206cc3f1837ca2631c4431c87128aaf13842ab50ef818244c2075c0eb21de0662294c52915b22a6a937c1c10351216616b86e110b149b634f85a50b622fbc2f18447079949ae2dd800d17460ed48cb8cbf0729465e10f89c896a303145a850e78bde439a85ac5a5216926ce02489b2990303248cb4471809211c2068c4d301a1303e2738c0e85b70af416d4b3b8c86320259ccb39167505be20f816e806b15e401a5237852a48da2c8c5af0b2145d62d2917499630d5441b47d181861f422f8c5f1196143fe00690fea3ef18f48fb43d181920f42648c5ef1921016e024805a991703246454031818200c2934c35518ed47c616f91f08d67335c3594b6b8b6a2daa3a1c6310e8532de2d28cb6995b00346564a118be628425c0c63f1701270602489c0a433002c90c4a398b4e28e2576c31915d9475600891d4a2ab002c8aa51718b5245c28bcc5a522f144762d2911c97eb0af45fa46cb85fa1b2a60bc0c9182d2f862708be082db030c0b6519f8aca467a5efc5b717bd2a162f98a8498031a7c31885a50cb60c0c88e4bbb8d1a1574344410581820412476c449006e2eea041c91b11da01fc04188ab1802244a933c0a103e207244d1524b8186) (ReplayFast.packedGroup 6 0xdc79080b51fba031400392bf09663f9c2568fe106c209dc0d5870f038206f40078177069a37b40f589250cd6248205ac35506a63dac7ee80371e4212cc7f380c506c23fa45008fe30dfa07fc49e822d0422083c199831b21be2b9a01bc1ad06c20d4c00083550b2600dc05a8fdd1fc23fa4255849f017e101c0f38f6b1fc62d5c0ff879f0f6a1d9418a92bd2422186430d8ded0bfe1afc286858b12c90bb606492be83cf00dc1a98355016a3f7424f84ab06c2079c7f140bf86a60d5405a8fe306aa0d4c05a80bf1ed600dc7ee849f09560d840f3c35506a63f840c981e503d637b40e081bb001e162c7ef862b00ea187c0da89670c02265a0c9c35506a63fa40c985b91fba18ec7f081ad000241e43d987e3038206ec7ef862b0c3e172c4a8891f0d262fd484d419386a60d547ee82cf05ae2a0c7d340bf806e0d4c1aa80b51fba127c2558fe1035a02fc6f684df1fc502fe1a983551fba162c0f440b5806e06b41a984af094612d405a80bf03ce3db441a858b015a0d4c7f78001080e107c73c820516b626ec3d1809d056a02240a585010326051c5b441e7837e00dc25184b5017e02d441a835306c200dc2578ff51fde00042c9841f1cf2079c3058277052a080c154cba91f51079e01b84af06a6107c73c8407094612d405f858b1fde3fb421f81c1001e3fac03881e508e102fe05a8037096a128c0568353095e3fb40d68361017e3db41a98def1fde079c73c841f258e469c2cc85a10e2248642299233157e025c2ed8c0d20b9079e0f58353037e07047f59285157d02fe1a98def1fde137c7f640b5882e0d4c01b84af1fde3fb42db81ad016a37bc0f590671eda114c1cd85d9076e11240f38fea816b00dc257835306c23fd47f780b51eda442c8828fa8816b00dc257841706a63fbc7f685b701ba114c2ec83b707723b649278feb0b8e35a201bc1ad06a60d5405a8fe71fe63ffc24e84a9006e105c05f81e98a1a0f820f3c61f0fda22fc48f804f04662c3447340bf86a60d547f38417200a162c2208df908a607ac8338f76806f0d4c1aa80b51fce3fcc254849d1ffe0d4c7f9927706aa3f9c80280dd006e02fc0f48df8817f0d4c1aa8fe7035a07ac18a90670f663ddc37481bf03822afc93f8ff8806f07d40ff82031eee00dc74140b5835a0d841a98355091e02fc7f490011fea12742549007121602d405692770a26079c7bc82a903ea080c7428037883e025c1f0803708a50aa61a98361091e06b480083551fd23fd424e84a9121649dc056851303ce3de480382a91bf60c543d986e9037e070455f927f1ff50aa61aa836106a63fa47fa84a9093a03740f4c58b12060f820f3c353200e323c64980010b262ad495b827f03fe1e7c3d087010e0603ac3da8765069e0dfc18a867503d2079c6fd82b9139a1dbc2c586211012259c30c82ed131902d61a983551fd2401c06e81ad0002105c2c284531ef202d413f81ff066e0d1411682a9124d16161aa83531fd2401c1cd83b707723fec6b989e110861d4c2f38ee2816b16040d68f79156a09fc0ff879f0f421ed41a7837f062a19d40f28dfb0d26003c2c5858500e216742cc80b111da02d42ee8a6a92170d541a988571fd102fe06e80bf0476215c48584c30af218b2485c0bf0b0e435a42bc23b0c5e27ec525862a817f06b41b08353091e280405f8fef0dfa4adc42b8f6c8b1f15d42bc85770aa6156c2c792b490af0d4c7f689990c3e07047f5483d8c2624f205fc83d10ae14342d0859d09520374064845f017e0f64481c41f190102fe1f08be1072900de11c80370b1602fa42bc83d0952127406e88d90ffe13cc20b80ad24ee226442b8b8891c32664309897a91b30e3c2794899824e440a43ecbd314b62d0242bc539189520f61b08a01035a0d4c1aa848f1fc23f8c37e92b713323dac30f81c11fbd203637080188eb30d5444c46838dfa231200cc8d90032257a33cc6e1013e230a326c47917ee11e442b464990fa1dfc8ca45c7821e4b4226fc1eb20cd12ee25d899512ba171448644bb8976240c2e0890a8977171c2e1895a87e7247c49085c311f90d861f9883d0bee12ec26f863f095212bc2858a4506c2287a26fc4bb07e617dc41e864d02e219e43418629115e473c47084df0eb202b429e85530ab615742af9255148a167c26884b7097d134638d8355076a497c1b18649126225f445f898d12ea23dc268816b0a2a10b403f8573101a104226fc3f3097619348e788e10bee05c4457883d0cf21a0c26d84d909be47ac86a89c100224a1a4e0c62901721924498895b11aa22fc00c8d850d2a360a324d0311d2a382c6be809f0c9124c636c89310c3e1a5481c4931a07e1a5481748e187e617dc25d864d02e22384056855b005523861f9864d0bee05c441e84bb0cf21a0c314899509b6136426f84a523d6235c4708f3f000e3bc4006810f1b0123864708f3b000e3bb4006810f1af9238630f8f3d000e3bbc006810f1afd22be25a92468db340ec820861f20651a0e2d983b30b4e446a33cc17109ba02b42ad84b5138a2ae2326c02b107a0d4c7f883f30976156c20b8389015a13742518ff324f619e2324c8b90c9a19244578a43118519e61a98fef1fda2a545758fea89770fcc41e8353097618fc31c86411f2a13fe7f983bf877e3ea2241c2cf0db10efe2bf875906a637bc2fb92c71cf2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37dc60586e10f5a267a269c08306a637bc007818909a3049c86f44c186d60e341a98361091e14ac414850d1fde3fd47b68fed03fe07ac6f782af07f23c8c45784c11fe50e360f2836b01060d4c1aa8fe1071a154c20181eb1bda003c1fc858b031213742d48fdf0c5212ea260c6fd14e50e361b5835306aa3f747f081e5010607ac6f6800f031216642cd812718250dae1fb836b0806136c88f855f071a12de1fe80c919050e361fb836b09b6447c2af840307f6033c1c683b307920ff4041836107d20d542c9900d202a1e8425b86090c0e1b8430e901117de233426044b786aa35d46fe884f0eb6215457e8e86871b0dac20184db07d2020c00083550b260e341fe911f0abe12dc6fe87a109a2213c428875b0e7a01640f0813f140d13461aa900d20161f4c80744b786d6100c1fd80cf06c62bfc2d084f2871b1c3c1b584db071a12d488f438d86d60e241b2836709b6020c1b083fd223e1574314838d1c1640d48169033205e07ac37e899912f6249456b87ec871b12dc314836b09b6447c2af855d0a7a0e341c483fb17ba100c1fe836306ca273c1b3808306c223c45d288090f420fcc5dc818b15462d04268899b11f225dc4ca898f12fe235c4ce85190c1e10ac269890b82ca1d62478cc3d134520261b18ad113511e860f289a2896f020c8a98a8c86d70ff40a28c8b096e05141b5836d0f42020c4048856919b0304641485786aa402c25d908b031120260418808896f05141b5836d0a621e8426c80ad0abe0fa404184b710ae13dc8eb8a8c90af18a426c9099197e215c91d80b890af114c0418b4118a212ec404cbbf15191e861fe814506d60db4041872d0312062c0f98345046e17842f285b10cae2252208c5a108bd0d1e2ce8394845b043c46d4083806e020c116834707f60ce21a3c037068e020c2ad822d0f42104426d80cf24ee285a3d0c4d92125104601b83470a1a2fea116c037010610e421d8b0e81070d1c01b808309b6136428691eb08be05662d083e681070d1c01b87a107ee482404180c92195020e1a380370f42447c256855f0aba14f41fb920907f60ff4387836106aa1bc4404924f045a20ac041807910ae25ec47d88db08561fb42088c0d101e252413180df02b1215e1aa86110c1e21f449788f1119a3ce460680df128120ae4cf860f12f108b61aa9029203a380c41e81eb133e264449186bf0bb6254a041c361006e0d1c38787a107ee482488f84ab0aba0fec3788809045a157c1fe8355107a20ac4bd861110fa24bc8118e93180a17f4041483d90ae40a2415c7ed03820842116c355059620ac41e885710fa25ec4c987ed0d7a08b4109831b12a921f635c860f12e5215e80e86e1204920f61aa899f12f2266c3079027204a1a5480c482ba04640a430f901a90130d8401b87a107f61bc41a3911f0aba0fdc90483fd07d21c3c000835521ae25d44c6899713321ae48118e09205207ac30a90e68f431e841f047ed8c1e20f23d0c50d068d1e2e2fd891e8e1f1c3c254849d223e105c1c4909924ee2fea387c4a9093a447c2ec859d139212a424e911f24ee0f822ecc17124ee0f7a1a3c037068e02d42ec45dd83fe047a2ecc5d9006e0d84009870f0bba410c16b916b000d1c3e01b801306c240f416b84731f8917761a380370e020d6c1c085d9059e0d842ee81e503d621b470a82d71bbe4284135922d027517761a380370e020d6c86b83810bb20d842ee82d70e1e187c00989c508e63f0a387c91f131a470c35e89968bbb06b470a90671f2607042299035073643b43f645d9868e06b41b080010b261764821903d1c2a07ac2ee81e120ce1ecc7c987e30382114c52690348e070d843078613124a46644894701875e0fdc58745d9868e00dc2ee85d90703154c1c084d91362447c33ac3af161d17761a38037082e0d6a2ecc3e1068e176401b81ad06c2123c1f483fb07ee22bc86b8a010bba176c33a870103d636fc7098e0f0dfa21b495b8aed210a3742380d03720763cf405f92b7169e3e2c7e2886d0492421233ac0010b26078487b866b8b26247c492891d12361ae43078609206d17764a78951129a255430786b9206e383c4a981eb187a24521a3c5d9006e06b41b0800106aa331480a900d226e16bc19c8347177a37f40f583e1201e435c8338f7b038206ec80592990c3e07cc8e18997131a0be435e89508bb708cc41545d9806e171e00990c88b0b033c8ea452d876a2c3a252ce99013e360205fd03b0dfa40f205accd5216d00de1b08353006e02d40f3837f09be171c79184b914023fcc37e84a51cf2080c49e822d042216ec0e08feb14de02fa252c037016a079c1bf85c706a63c8c25c8ff30dfa0d8450084b7094a137c20f852d258a0e542ce85848a5b107c1a990d7015a2664963861f0b3a3fac1ca85db0bb225b41f085fb0a5a267a2ecc3530a6e2f84568899f0dc23fc22e3c037016a137c1bf81e706c20d4c24e84a9095e12c45008f2d10ae1bf44cc861f1e4a16cc2e3841f0ffe0e542d083b7876e49dc05683e10b97032410345c78b660d4c7228203127a303493782108b0b2b0c0ad887c89bf0d4c7f684b11e4d0dfe1b083531fea12c479741e786a63fbc2588f28817f187c4cc40b586a60d5401b8f21016a3f7406283611fd23f840008593257e001c89e8fa705ae02fc3c581eb001e37b205fc35306aa) (ReplayFast.packedGroup 6 0x2394475866911d101b64c9898306a6263c89386691fe5018e1a9841f1cf23fbc01784c7080e005400080631eda30fc10183bb17aa2a2c7f640638a360d4c63e8c790002164c1028089056a216c30d86190a8613bc3fd873b0c423fb2018c353083e39e47fa8fef083a101c2c985970b3e16ec2db8f6d040a00c436e82cf00c6052c5074063840a0d4c7fa8593026e2db4002819d1f5100c68cf87130c460c94477893511be24cc0518926805f10741a983d907ae10e400a80ad0a6e14c40218ff5005e167c2db8b02805f0d4c00a83d707b2107421c80ad0a7214c4021841f1fea14dc031802f01ba2b6c09c8c4b0d9a049c2d1402f8df60d4c20f8e791fda3fbc20e83d90872101c00a8f23072e01b47f990b90062049c7b68007183a09dc4d681110ba600ba036c3531e46199c389831f064a204437783be80c70d4c36986410c7218cc27f40438192116a00ac35306c20dac036814301ee0e3c20e83d707b2107c00a837f02a63fd200ac36b002a01b41a9814301ee0e3c20e83d707b2107c0d28389008608b437e814d1fe6128c45780630b1214dc0d886b90dc226347f8861f22ea3faa0d8c923132e264430886bf12761eec4a9414d893a12c40a641a586a6079c7f7815381ba12740a6c0ad0a72226462540f782860d4c0368043045a0dac1b080f703ce401c7f784a9095e12742c580ad200a48246fa8531240e29d496540f782860d4c03680430df608b41b58361029a187407b81531fea1bf47f984a3187a4824055882a82a7010c0a6860f0c2224bc116806d0c3a03dc0a184a9093a162c05692090f7614e4560414d808608b40a68615123629fc4ba414d845a00541f4800121cd050e1a9806d00860054116836b01060d841f48593084e10e42208443088a114c0a68c3d02860dfc8038ff51ef212bc80481530c0e25d4424861520ca22720a9c3530c1e187c45b890712ae3fec00d8ae51ae50536041835511fa247c48d891701ee15340a9414387f2110c21c80430df608b40a1814d01ee01dc30786110d7625343dd892e829b050c03684390882109c1a98043045a0dac0418fef095e401437f81a50d720534286891c834b0d54487897912be054e207880b0f3105361b5835300da079c21c844108a63dcc7f784af200a09fc02186ff07f208b404183550b261aec35c850d1212253c4b989590f76171459381531269050e1fc844308720d4c021822d06d6265c48f89750d761ae44a8898d0f7624dc30a850d1fdd01b602186fb045a0dac1b0835306aa3fa47ee8fe30dfa3f9c255863b093e018c036843901ee30f403b850d015503de48f8703123502ae35c887d131901de415899680db0d4c1aa8fdd0b9602b2031c44314fe4824056891d0a6e1ae4491404386d6010c031835306aa3f741b08fe90aba0cec0418fe3231231c4500831f0d0212cc52981a51e423e9c8858f6a80c715741b0833b045a0dac041835318ca46246388a0106660cdc25184af0b163fbc7b681f303fe244a021c22d124a010c53f899880870d841b5835306aa010c7f4822d124a30f44cf806313261af400a86e11fca187400090790f662cc40368fdf0c3e3f8a036c36b06a60d547ee86350106123c5f785a51fce19c434985df0cb616744f1406386c208b44928c3d133e00541b5835306aa010c7f486e30dc23f74041891107ae100c226897b12c2260421585c5099e0e9c40a846e808708b4492808312220dac247835300da010c1eb8403105225ec4b085c500c61ffc52585b717aa3fdc7fc8f6f0962184c5398f2480c71714215835306aa018c462801b075220043eb814d10d202ac3cc807f0fda23ec1158214808701b41b0822d124a30f44cf87190106244400a836b06a60d545e9899300c61464462816b086e0f9c1c4896113c6006c2e289810752133c3fc8665224a15cc23785450dc223ec6b980f7008501b61a980831222089c1b0822d124a30f44cf8719002a0dac1aa859d0b320f641ed897b13261504215806d23761fb449e8f73200e321c207927902a607ec372880f03621dba036c993187a267c03b822b11d601b4025814312aa0c6c10789ff10cd050e17a851909ea1e340a1406da26a1eec396800502750056116836b06c20d4c1aa90011fc23fb425484af093a3ff45008fff0b161bf44928c3d14fe267c4cc801507b20f6c4bd89930fda1af43dd8954802b0d4c1b0836b20020d547f08ffd1fda12bc7ff86fd140208b44928a7f1332020c48884a9093a162c0368015056625841c48c4912f630143f642b386a60d542e2832d086621a43eb83a880db08b41a9836b06aa3f841b08fed095e28048008ffd1ffe1bf44928083122212a424e858b1be635b403688c5013e006c73e8c4912c108b61a981e506d6020c1598599098207ac11684671bdd08b61c6836b06a60acc1ed84c103d616640f2808306c21e4c25484af093a28042c58dfb1bea36ec6fc818725461bf46578cf9045a36b2260c2b307b616641a9838d03ca0dac041836120023ff47f684df0f2612bc5008fff0dfa061c9518caf1ada08b476e42b386a60e341b583610b1e13045e984d320023ff47f68e7d095e1274258820314023ffc2c588d90dfa24f444c82b31905134e0f5838d09822f4c1b5858f06a607941b084d3095e1274500858b1bf637d46cd8df90406236437e8745127a)) (q (ReplayFast.packedGroup 6 0x10e00c801508720f5c88f802f06aa01048058031201a131c4ed842500f2403c54a861f131a26144cc88f7132a150c33484971036098c0ab4041802a10e41eb8019223e00bc1e28043001a228427284250146010400340a3811a00f2021c01508720f5c00c83fd223e00bc1aa83c51dca00c46fe900d080e0fa46ba80430296028c743809102b6403c798810f014a04b427582c90bc904b646a88db0c222322052d0d714fe268a051c001013e021452c875c8087447c1e2801507ae0ff40178c83008347ac23f80408063050400a843907ae00641fd911f005e0d540188ee508fe4044020832b018e3edc12f8127201a0f64096900f233e1b9c89891190db618a4445893e808300641aa90111dca13942708463002a031c2938fb70082234467388c70eea03943e6886e80830d5400c8527000a403421c8015021e35d4020900f21ae010c30f81cf201500c6093800506aa00bc2638bf106ee402c1e38b4d09d235d40188ee48087261407088f680630d4c1aa8527021e234446988cf11ae14fc28a84f1103e200c402846f0d2a125a017c475008500661eb8015083a006401781790062447a017c3d907ae00645a88015005e1adc20e8353014602942bf81a5029a3c942d983bb072d06962db863b23be44220a6c57f255e1adc38580f5029a0d4c7fb8d6b1f563fe437e827d12920a9c61f84e911b6043c76d414d8d6e0d4c62783bd22423fdc7d58f251ff230fc38586fd04fa0a9c4a440a587ae006420e8439002a06c2051c019083a0f5c21c80150b7e028c05280ad07aa14c422c859f072d029605183d907ae00645a8802f083a0d4c21c8407002a02940a68f291a6a06942708c3f1e06081493e879f0eca458479341a586a63ca42df86b708b2167c31d8635072e1c2c79686ad1e561bf40d2414d8b7e03d41a9814d1f5e35bc0dc84590b3e18ec31a8edf072e40143569003021e13a434a88d683730d4c23184e108ee30fc8018edf1ee6097c13c87c4829b03d435b841d0372010c27184e5029a16dc31d9108829b1adc1a9870b054e05347bb8d711dc23ecc13c88ca829b1bf40a6898b0cda25220dcc57f083e10742dd89a70085069634a899c817f027c46e40a587b20f5c00c8015005e10e41f48353083e03d47348b511c8a39fc2bf85bf083a2a5473e861f014a26140fa81a50b7630fc3059059134e13a43a088d505ae32241918a348147006420e83d7002a02fc05181a5883e0d4c92d40a3802a00641ec83d716a2107c20e81a50b7e03d454a81b9077a44841cb82a70b3e11642718211014506e621c81b1815a14c402141a587ae006400a841d017f30fc5f08042803300bc20f841d06a60f5c00a83e9003230fc0bc8fef1cf2080c05f8bd5014a3fb205fc353083a005400c8c3f02f23fbc1ec841f1cf2080c01786b707ae10e462792af17ae0ffc29b80bf1bdd006601786b7083e10741a983d907ae10e400a83e90032447c2c480ad1fda3fbc73c8f6d1bde14dc10280a51fd6313c5eb80bf8172027c45e88ad118631c435c88c4803300bc20f841d06a60f5c00a80191fde39e47b6820506a63fbc21c83e91fda02947f58c4f07762f5c05f90d7153206e4456892b003623fa05fc3531fd60eec7f68fef098e15fc35b835522f23fc437886e1132224ec4c4895f132e31c429f8433133e0e9c37e8ce90fed029635b84070b2616fc8b0861f152a214c4c68937108e31c430186b9133100662bf802f0d6e107c20e83d90872101c00a83fd02f2225c54a80a5017216bc0a289db09ca11fc3788153017e16dc24590fb034a06c400c8e9b1d2e203468b401983ce027c00c8e0d0dc238420f3cd7f1a9634e43c48d58836322fc45985c11181069674a902d1c1635f433c9030817f054c35b870b01ee02fc7058d7d2066027c34140bf897606b405f4153a06e360481f8e0f0cf23a6205fc6b701ee02fc7c88f8f17d63e2a07bce9b1d2e2fac74e40bf8b2608145ad879f0eca186c8b080be814b43548f584e509ee30c4052402f883a00bc0bc814501ee1bac017414d933a261c33789448287267449c86111329044643687bd148d03de00a83d7005e10740bc911f00620fec1ec905f23d642241cb8a9509c611fc2cf8063148a1c4c199831f0fb9018e81e9043206a41245759046806311d48f5845a805f107c1a983d907ae101c00a802f006203d45a8806315623a147da8f2f01ee3de42dd8ad9008503de000827906d242cc06491c681470d4c49589331272249c49b85c10cda3fe2031c41f07b2018c31f84651852496a031d00704063a12018c02f083e0d4c7f78ff51cf200c4101857f080e00041a9841f1cf2164c7f780630df6186c42d82b50112052c42e87cf21ba0f641eb80a3027a049c06390db1f523b648898f6d135e2aec7f888871fe5018e1a9841f1cf23fbc1ec83d7080e018c051c35300020b3c16e820314221ecc3af80872272019c1308def013e2f5a031c6d706122742018c063002a0f5c1ec803106a63fd420f8e791fde101c0518127236643ba051c593027604dc167814b153d01b685c871280c700541eb83d9005e00c403184e7072d018e031801507ae0f640188353083e39e47fa8fef0002164c8938ff3027204dc5b682cf21b63ea41018a5480c700541eb83d9005e15fc01883531fea10740a58397169a449c0368ff300c6) (q (ReplayFast.packedGroup 6 0x16ec04181a682472a5403fc0150b4e03bc1d985b306e20dd400889c5112e2b642ad836101062dbc16a843d213227ac2c1841f02a6410a02ec52b0a62116a020c00d227d00be37e893c803318543098998802b006400a8b91005e006400a835306aa3f746208f6d1fde01041cd81651fda01740fa807f22f605642d98bd514be35a405783bd168215642c5407f80320d4c01783551fba017400a8c41042101761a9802f06aa3f7400c801500ba0f9c2ce839880bb0d4c017801902ca3fb4020844106aa3f747f78015188201fc02e8c4f015e496c0ab407f86a600bc00c8fed008211041aa8fdd1fde00546208f6d012e39e4102892f115a01fc47785590246055e5ea86290c3e24da02ec353005e00640b2804108820e6c1aa8fdd1fde00546208f6d00ba07fc0ab917b0b6e05e20abc09d17ae0d4c73c80bd02ae49147f54179925e026c577919f0fda24da0b2c04108820d4c01783551fba00540b28e79238a05620b2c353005e37bc1aa8fdd1fde006400a8c411eda0fa400082051fda07ac12690e7013e187c6b48a571fd5055e93e81b3229901061a9802f06aa3f7400c8015072500be00c8015005e01041b18392829b187c81a40bf8c1e01fc47d40ab916e22fc30788c481473cec74a8d7d1c1602fc776405788ea49da020c02f0032005405180410a06015a020c01500320ff401780a307260ed41b28367029a269462083f707d20104055414d82b2156491d40ab8a7a18a462880b9042205340b281570ab21594055416580023a5c6cf8e5b0c3e07fc949415782ae187c6bf8f8b1c1a07fc5ae415792ea23dc03f88be829b164c81b8e0f1d3236047c681eb036626e2055c9931302262c4bd8999118a1454264842d0e3a1fb40b587588083005400c802f014601042ac83e707ee00bc00a801907260ed41fe89a50c52310405180410ab2056405c86fb06ce0d942bb83fb0b3a16842fb8bdd02ae02ac348868706460614150916d196502ae2d083b5015632cc5c187ca81571bec0a6865b00c602ac0a9415997a6029e2ce917a8083005400c802f07260d9c1b283b507fa48ec00a8019005e028c37d85670a0e0f6c1c98365076a15dc29e83f7134a18a41fd83fd01720104053814d02af30f437b8141860621b2020c6fb1882199c2db825d21f617e4637814d0082396c74c8e9f1c92442c73640418e2e050402088b9116e22fc453851f099210ac307890a80831c5c1aa816b008225d44b784370a3e132487c40a7814e04b20a6c0771186129470740a78282029c4b780411171029e0a0851f0992029a020c16b00fe23cc47b851f099201020a0c8bb12e201fc47a40a7828225d445b816b014d05060a088bf114e0594020414182d601fc05388f6825b3a6474f86fd1d39029e36c804112e219bc3348941162225da020c71708560102052ce970c3e3a52051c179072500be00a8019172200ba046caaf00b30bfc0f9405782b21162017c3fd06aa40346fe81eb005d01062a6860f0eb100be0178355201a00641f4859300823edc04687b1108e182402b8058811b00041aa907905ae144480a405787ee0ff41aa8dfd005e02342d580411f6e13b464d8c97201a0fa400085930a22142480a911f0dc60b5c59a86e5098e07843dc87b10f6e1d6c423909d05a61b1402b8607048a1b1c318843704520ab4188833120250236284858280830d5404683e900320fdc806802f00820b3c063826f241d023601784ed07fa0d546fe900d00320fa42c990110a22405463786e112f21824428884d0e7a0b4c18a86c10c2a403a020c3550002164c0f087b1108e182436f804100b34044370802b202901062848583172500be1fe83551bfa403400c83e90002164c0f5802f00560f9c80a900f0b4201047db80c723e204dc09d82cf03c21ec442386090c0e187443e80430cd625ec3dd87ec80871594388404180320d541f385a10b32403c0159015201a0ff46fe81eb07d200042c982d703c21ec43db8847213a18243e982450dbe1b84805825920221544331901306da2aac018c527000d00be1aa8dfd03d600042c9813f00b21d6c3dc884f20f20c54304860706aa00ac80a900f0d7a184c4b9401980620ff4017856307ae320c018802f0ac600641eb8355008212dc807404180620ff401784210aee006420383e906aa01048068dfd1d0e00141aa820303d60934238809d013e402c6ba83c918690106018802f0ac60f5c25b4031805e00641eb801506a60d547ee80c908c2116c31a8a2c805f0d4c1aa8019005e00541eb8fdd01ea3e9c1ec84390062359c0208127018a3b5c790808d1fce010c13e89bd08c614c43e280ad04be11dc7f2408d86aa0d4c6b38ed71e42043c7f08fdd0c76168c5d685b11fc63f7c54a92d080870d4c1aa8fe91ace3b5c790810f1fce09f47f1870b0dfa236c6718948808300641a9802f06aa3f847ee83d7087200542c691db08c2116c7f48fe70c6a14c47f286f1015a1b842718989133619b433489470cfa267a018c01508720f5c017801906a60d547ee913f000a0024958845a805f00641eb8439002a0ff488f80310082010c01784c70b5e004c4ed808d078e051442b84e5038e028c05d90fe811b0d548058dfd1936325c8068d75084a0244046900f152a050c003861f131a26144cc88bf0a8619a40538497102e1cec090851b11cd) (ReplayFast.packedGroup 6 0x274c86990b2814705b405191f6832700541cc859d07c5056600a914680fb00540d2807c80c3006400a806d180a01820abc01506aa262c4c0896d133a236c462854b0e36038424c851c80fb005403e80c90a1a054e2088b8880fb143400a807d07c1028e18f871080fb01f400a80a3020b03245c68b88814711e400a80a281f700644c8893b0d7e2c8c4cf40a3819e2c3a03ec159002a0d4c1aa8fe900fa028c16782d71f4e032c529850d027a04ec23083e10ae214d426c8076814714342c9800100320d541a981e30f661ba47f081591fd200540518141020a3f8c07d8143803200542c986190c3617ec35c8964820b0d4c1aa8fe3003224ec18d859300020d541a981e30f6e0b4c0ac8fe90d863f8437e8fe7020a187403682f90456028490182e682830bf461541058b26000400c81e30f661ba400a861901f7101c1f040a380320d4c1aa8fe1002a24a403f8951240a0f8203fc015129617fc2fd8915185a254a03ec0150b422e22036c01500da01f42fe860112cd01f600a896b0bfe265a031c01100e90186496893b0bf624da02bc4790a1a305c07a912b16fd00de1b983790876174200cc03700c601fc1aa805700c207fc101801922a23962030c05700c601fc1aa82031d15006602b80630032056401b80150baa11e40098a2100c201fc1aa86f104063a4c74791430c2d015e00c8037002a2c3c2ea84e108f207d403b83e100ae112404b407788324a4200cc037002a01dc00c817280ef018c1aa819300fd01b600a89230f16246200cc06306aa01f4030806d201a01fc0fa80150b3a17dc1ee81ff1ef606ac04d855906461c4400c807712ea17ec4b1407d80c60d5401b807f002a07fc1018f7b1d0e0f941f0859d01f501b60318355006e01fc00a806d00fa080c2ce8e8701460f8407dc41901ef2c3c2ea8cad22a213841e940a380fa17dc01b8a41060e050203ec037002a05ca036c1f900c700dc00a815700da018c20f838107c1018e01b801502ae018a036c015014e018e03181f52376177403f4053809a22d445280531155018e0f380830b762ebc01b8c3f0762310420e80ad03ea02d482c860b002a16bc00985d5037612040318333051a09d44324063841e07d401b808303ce30fc1d888970b762ebc620841d015a00542ea84810596182c2d7806d0a66004c01c80a711da054c05a9059030a018c07d810480c7018403f81f502860a940b180a3221e24c4031807d01ed083e0f385bb0106310420e80370b5e30fc1d88897175e02b400a85d509020b2c85c907f0b4205ca036c32500da1b9a03ec061117e01f447b420593c221142f341e7802a00dc041807f161e0ec405381530bb9018601b801500c2079a0fcc35503f23dea100c34707c507e60ff807e83cf00dc0098037002a079c1ba85990b4e07e20f3c037237e268a0c9c2031d0d01863178b0e806f01fc0fa835306aa064c01b81e703fe3dac1008061034e08ec31689fb0896025a030c35306aa01847ee4201806e0d541a9807f03fe3dac0c981f5002a020c0d3859d0b6a07e654a83e2806f064c0fa801506a600dc92d8ac3083e029c2ce8599072a025c041844f047a175c6614037832607d48dd80370c5e30fa0d2c50d17120f843c98902832701fc00a81930c2218544ba81a5083e07e42868b890f2632020d2c07f032607d41a983551fba05640ff8fe91ed61bf47f385b90c76069c01b80c90d31064e00a835306aa064c2d081a50b4200545618b8903f1064e0fa83530326496c0f391bb006e07e406492c083f301fc1a982031cf1079e03f835306aa080c73b4193802a0d4c1aa81e7032601fc0fa835306aa16742fb81f91fba3f840ff8f6b034e06ac01b8201064a1c32100c5f700fe005400c896d133225ec2ff85fb07ba24944cf8c2d08b107e603f8015083e029c50088e0832701fc0fa801506a607e42ce85990bee064c05384af0106069c0ff8f6c832701fc0fa801506a60d547f081ff1ed6469c0d3819303ca07ac6f692ad001e1c5443341f9802a0d4c1aa81e7958606965c48fdc80ff01fc1a98fef0a1a0d4c03f83551fc600540d28be91cfd069603f835303ea49e41a98fef06aa3f8c8dd8037187e16ec5d7801515d229b41ea8ad9180611620bcc4e109b6124a040c5750aee121a03fc07f03ea0d54807815902f20694231847908fa409480e883d0de2079c02b843b089225e44618081012e3a320f3c3551dd6403c0ac9029002a06c47de80f50373033c1f041b184be21620d2c0150ba90596002812706e9056600a8216824749dc1f2408589f2285a03fc07f076205e203fc15902ca07d403f812302f206c41d7839b002a0614817800122f632f46c08e99034a31040d38407083a02d40d68039246602b47788e0f03f2080428984a5116a22ec45f8023114610bc3a78753021e1d844218f3f010a173c553854b139a0ba495641a582b205940d8917b034906c600a85bb014e06968e98e98830b09942cb8ba282cb05940bc8389002a0f820b2c16502f3005458741658aa60ebc9444159802a055e0a98475076247ac579837082a7054c0b885d924ee107496441538e1e16742cc85a1143611d423c8153075e48ba0a9c59d072d048e03f81230e1e054c54a844f0721054e2ce81710c51029e0538ac2824701fc00a8123158616748a0412383ea3a6409191d31882)))) (q (q (ReplayFast.packedGroup 6 0x24ea02fcbb9009b1124587402f80fa005c1aa900d00fa005c1aa83531fba006400a802f126e2994587402f802e01f41aa900b002a0064496801d06a63f742ff85fb122624ec8e188ff151a17542e18bbf1271007603e835306aa005c7ee8019005e403c806801d00be2e142cc91d50782111c026405f803a005c03e835506a63f74017900d201e004400c843d1472013686c8936803b005c03e835506a63f740178011002a00742fb8b8508760594003401d802e01f41aa83531fba00bc2bc900d201e4054638804d23aa0f04223844920160074032861f036a04ac4cb89990d762542026c01706aa01f480a83531fba00bc806900f0b0216642d585a7170a4044378900b08d61eaa017c07d06a60d5400b8fdd002200548a39015003a142428080ad201a00e480886f1005e1b8402684e109c60dd44af899b0b32169c5c2900b08d617044cb404d802e01f41aa83531fba0074284900d002a451c80a8501015a00e480886e1005e1bc4008837319a2430c5f88b4d09b62c8c2cb859b2016266c3438695202500e62d5847f218500be00b807d06aa403480a801920221bc4370893a803b005c1aa807d002a451c80a83531fba00642c98b7f07ca101c80685992186403c00e892d126a00bc3d986e90c3618640a186bf1276050403f402f803200540008593257a078c0f2860100c606d407d401d80fa005c1aa8015201e40341a98fdd16fe101c8a39015003200042c98b23240a0074805861f22c226644c6885d0d7e2c5200ec07d06a60d5400b8fdd16fe00548a38b2307ca16648ea90c309c2403c203901500220064000859301de10fc0328071028e486c0f280cf03be1d0c3d991fb2025005e00a8017005e00745a0841f07c204bc86f402f802a005c053836106a6107c1f08553003a025c6388b41064e2b0c2ce83950b4201f401783af088e3fbc7fa8def02620494055804d1162105416b8fa8805f005c20f8015014e2b0c2ce839509b60f842a99288803b005400b80a7083e0f842a98ac30b3a0e542809258802f00540178675003a005c05a80b8802f00bc01c80870b5e017c2ce857d002d017e0418398802f005401c8087010631041088019005e0074587862f126e17544998017124e24bc456867500fa16742db83df0aae24f43f6866f094a389a01cc015005e19d420e805f007230fc1d880ad002e182c2dd923f010e175426581bd0a6a302c10989a1063604e201cc02f00be021c05a841d002a19d41a9801900260e2c58785d50996084431789a70b0614cc49a892d115a24cc2898039059a2e94030853f08620fbc46487fd02d1021e00b8c6501bd017e00a802f0cea0d6a00ec02f002a003452881850716020c0448224802f00bc05a8015005e14b40ac807d002e361c74f86750032385405c809f115a00740cd80be803b0054017852d02b201f400b86751b0e3a7c70a809f207a410c00c80b9115a2c2c5b7814d117d005e017801d002e066c5e84017805e00742dd8087016a02e402f8159139601f400c9059002e24f44568c3f112e24cc09680e3013e1f2c7098669127100760178015161e16bc051859d0afa497c070401780be00bc0ac807d0032020c05a833b057e23fc49e88c901c6005c00e88ad24be24aa071cd810dfa361202fc5b700be028e05180e1817e037e017822500fa006400a80130baa268c3808a8d145208448458bbf179e23fc4568937127223242e180171af902fe017815906a6006400a8083181a0af40c2892d115a004c2188a2903a2086411985d510da244c0848051100e24ea051c02f002a02244768b0e811300bc05a802f010e0c2c4d14087882e272202fc5b70536017c04392252375021e04188ed072d017e2db802f21d602d41458295053e0a6c333815900fa006400a805f010e020c6068397030a31045d7892d126622b408e841d0dce05ac21888c902c602b449e84cd11de144c2a480e10e2e126a043c015237624144548c0b04260b9c115890111fa014416b8dde80bf16dc01790eb016a0a2c14a829f053609dc0ac807d002a06b48dd82251816084c88689e905ce08ac5b7805f010e19ec35a8c41175e04cc20e83dd02c6160c8f1813c810f02240d6801507e6235c4b48087118102260d680150d26170c1f988bf12ce2354043c051230d017e00c80010b262ea47e1402f86a601f40ac8ff5005e020c04384b9096a02247b682110b6e01f41a98e791fda3c8c00c8ff520f63ea405182770c7a164c0638af904ae0c7484d88ef058e037c02f88c8814701f41a98593164e07ac8828dee8113028c63240878106123c1a98ff51cf23fbc00c8a011fe61bf449e821118ca09dc2b8832117f2084c43b8231045e1d944cc88c5017e0ada017c35300fa05647fa8e791fde00640008193080e105c20e802f0b7630fc0718ff30e161bf415b91dd10b60b3c16b82b51f52021c04480c7013a052c09e81350a0214a40788b4d098e13a40ab40e3987e16ec1a98ff50146182c0d48b230d221a2c3188c0f0685028e00c83530002164c13b8295055100be03e835302b2064c20e8e791eda084401785b7014500be1a98ff51fde00647f9870b005d028e1cb8019126601f41a98ff50326107420380010b26028c791907b1f52031c31e8af9000e41fc1638be711920384071836881470d4c7fa80190b2603040518fa905ae) (q (ReplayFast.packedGroup 6 0x136e007801e844f0a5411341439526050a088c5af022111d623a8b48824711d409141038186040a26bccd709b512de31884d688370d5c25b42158c76106a0efc12703bd053610a814c80af004402b44f98b6e2d1227ac12724c90fc609391e487072d44961432b88ee0fc200bc383002d010e195804289e3032c59d43d58c76332a14bc5b3052d083e2dc820e820b1434082419587aa0652042c3fb010913be31d928e889b113493143d187a20692275c5a916d510162dc840489d316e467544e38be646b226fc127193d137631991b089b74a7451744d78b5245da179c5a517e50ac62dc82f2847b0ac411e44d585963c42269c0c909fa2862267c39d0f4d13365ab8a5d13c1132e211874b056d131e28782fb1601130600480af19b112ee77281db1db103ae08780ea8973033c8df8bee896f490c7e442fb97ca14d417d445988563eb206dc0db0ee60aa21ebc04907ae28da10bd0e31111033e2d88b2c814718fc28585f7000a049c10b83e701460fec22c80cf06ed0e3e2ad838f084912d62f983be894b0e8425244b1874a1292257caa9056d12ae864806717c912960d982f4893307ac5b344978bde0efa237c1fd06de471c23744938bde0ab2235c0c708d5122e06090d488df01240fe9061056911ae64c800688cf0e8495943ef83d60fba232c5b72171114620381f50ad5113e1cf8c3a889716cc3ff444383fe0474448836e887f07ac16a4033873e327401991c8861f17dc18783e307ce141c2c5430f884201dc2c5830e887b10b479443f787ee37821b5c27b06d50fde6f4821d1bcd0e9e20683a681470fdc298850b014510e62ae8a448867367c1f68e968863416c029442f84f63a42216c1ff0be601b2215c5ef00a502ae86a80ab02c9109e2cb845100222ed220dc4ab145a116220ac22f0f710e5e13d839686ab07fc1aa43f387e6337a208c4950701103e13e812c88170b5c1ff8112880b030c107440384fa09321ffc83f06d10fe63f1826287e741dc13143f18c764a3c35086c887df0ab439e907887cb08bc62a43df8c7a426c12b43d581860f5214bc63d052e12e42458c610fa10f7684782a687af08bc3d143d589720a5c32a87d08003000466043c5800230221e1c00116bd0eb600083ac877f000494b43bd80021c9a1ddc0010bd50ee60008ca8841b000410643a980022d1a1d3c001220d0e5e00091488727000441d4391800242f21c6c00125050e2e0008cec871300044164381800220ba1bfc00123510dce0008c7686e30004398436f8002431a1b6c00116650dae000887a86d3000483a436780022d2a1b2c00124250d8600089f086ab0004843435380022dd21a3c00119410d0e000916486770004868433180022ff2196c00116490c7e000876c863700044d9431780022f1a188c001062d0c260008b98860700045bb42ff80020dba17ec00109a90bde00087ae85eb00045e042e980022e2a173c00116790b560008a3c8597000431242c9800221fa15fc0010e550ade00090cc856b000439742b380021cca156c0010a450aa60008836854f000441842a1800241ca132c0010b29098e00090f08007000400142618002428a126c001213d08f626b869a847706cc0c24233801a2e8c1da8a25072908be000873680bf017c1cb422d84f60472114c4b1188a03142aa42278c1618f41258ace844b2e5c587421583820852110c5b90d122eec63881aa843319245fc4215a3762fbc34f85a50462330a107c63d052a49c20fcc00120d5079e134920e83a300342db83b503a1078e000873483bf16dc00281d1872e465c25a876a832b12e411087d0832706b4012418580021e120b6c00107da4562078c69f01e21d0a0b4c1c104de0ca49008763001e1eec5364163800245746704159892a307c205919482af0794900414d8b7216b48aa81c122a249b20a1c5b50382177c8de8520825b000455e412b837e1c8491381a2823b00048a5411b8002194208cc10f1761044e00083f080bf017c1ca40fb8026284a078c68d064a298c15040e398be32d43b140e180022b1206fc001164102fe247846318a502de27d8a1881570f1c1e140a784060004940403d89ca138401e40a38c7e101423e84750bee270c5224089986600f2043c15d0135020e547813c80ff0cdc19f82e680fb0bdc173406d800243d2031c58702350186297813c80bf127420d40599406431202ac11303b63f12029c0010e71013e0008a3d0a2e2f02017c3b90159007691c8118803309ec5508198802f1bc46378479240d005634390e50d2100060178001045601f400b8355003a37f41a98fdd003200548068059062a2c3c54687b3073606b483287e3032a3dec8a8900b13c2403a000c07d002e0d5400e8dfd0002013c431807d002e0d5400e8dfd0002013c0178015201a01b4902823107c218b49118c0b024a0252027c01500a5000603e8355002e0054017801d045e37f41a98fdd201a403c0f5800101de402c3158ba080030274000807d002e0d5400e8dfd002a00bc4fb83531fba40340f58019062a1ee43ad8055027e0f841178afb05aa02dc224806d011605943658134805f01f400b8355003a37f400c802f122607ac806402f80fa0d4c1aa80171fba005401780ef0032007402f88ad002a01f41aa8017003a00646fe892d009e237c1829223201a29f449b85fb22e6) (ReplayFast.packedGroup 6 0x196c600923c8c1317d47fa80331b0d0d7669280291a55054e836839f0a1a032462e835d08c60fa40a946078bde47b43ab82a68c0717a42d082fa8c03103466f44278b3a109a24fc49f24d916ae2d5847d218517fe2fa85408b0b0ff42868c1701920414326858516fd027e02485f517510116022809e834b0fb40d245fd845e3aac13241a58092080c0d2409f813e12ba2fdca8900a50fc6093857c82e316ec09380050bee05c43c8841d07e2315c52745f98b6a18d44eb45eb89da1d222f0c15b026916562f985948bbb0a7c1e845d99fe600047f545d787ba1e5a2e9c6771662098a2e8c2f913d1172e2f99070825f04bc1f045c58842049c8ea90c309c212042c1807724c241ba2e1c3bf1c2917061f680470e5116fe2fa83be88b3376c02384588b4b0e844f64009815e002401d45a3a51a098a2cac5f51fb515a66fe8047085640320f3c56903cd164e92091948a5714ac2f0458f877e37922aac5a50aa9070e0e180a0890f16042c384868757163c5648acd0c1e0eaa2c7c1f5075618543098b60852f09cc33140d3827a034c09b4195852e06522afc0c50abd13de1fa8127229d00f6044803c846706cc106416f8122320a044c089024e43520b2d0c118021bda044c3b50466273c380816e807b1c04006848b076a02d400391eb02ca049c01e80890176493411c84e509ed05be2ce816e87b30f643764269866a09a22b2c49521e50a162008a2684d30d1414282688ab716c42f04539808a1592274c4950a7112ae1ce82b085f70e7c158c26320ee0e145598b58853f001c25582fa805b12cc14f84e9005a0ac222fd2070f2a03d21e8c50d08be118426c84c30ab643f2083c39f07a1019e03383e0805b00b408342fb8a1a056c64182fb02a512ae28684ab17390ac631d84b3056116365ed858a895712ac0a3810507c2128403b426984d22caa2c4c3cd223515d60159147080e0fa4502457385ae14e22b8cac70d3915b68a385110955157e25991da889b1134261855f026d15ae149815b0d3a18345654565813e2e7c15f456385ae0fbe2f783ee88ff11fc24085830a0f01dc2838c6a8abb250c5bf4559808e334a2abc07700691556354911a8aa70ee4370916887df011c1f744e7808e139a2a6c3a114bd152616b82608a834644156453d819214ee28690ca8883494c22083de85a3011c168451f87364752210c421235513f634f909a89cf105418a44d5881a080c18144a9808e472a241c0c7041d02fe90380bf01e9110612c86930c9d0f6657d874680b30f84203805880af143490380f509b211e464583d4806f0ff40088057006e33421eac07707c10f4661d8264876f0e8440e403d807a30d2044c00d076a11fc04484450a3d0e661968f2e859b002c66d80af073627840d6854882bf00bc3a38399012a057c8f9422987da0b520d2c61f2525017e3e791b4805f08a4017405d89ce0172017c3d5005d017602e82cd0a81017600a84410d6900be02f853d00ba017c065864305da0694103802e81db03b4159405d80be017420f856d05da14340d2839517c2481a1c8c5f30bea401a173cbab055909fe0d9806c80bf09fc02f42d183d6037a13fc05d09fa16cc20f844b22f6292c2d084a9076d017e1e8805e845b0794410405f87b208b402f8f1f1e023c6c89f834721ba4a2c0058d3280bf0f6411682e71f9e3ebc7ec8f6304fe44fc02f8fd705a2002c6af42e7845a44fc17385f306763f441c8928b0016358a173c05d07b208b47b38f6100be3d9434a854d1ed20b9c247841f1721116e86e915e845b0f64241822d1e1a3d5413d81130a9a3d5a116c48307b244fc1168f111e5a3d248af90dd2516002c6a0422d845a032424183d91e063c242f9805f1e1e1a542a68f1305ae135417384ed091e116c23084630b3e2b545ac448387b2120c29d8fa104f2044c2a690568a77495c0f1854d02263e8a241c3d900be078c241805d1eee194c3f3841f05da06945b1839489070cec13e85f300ba044c2418f971f4a107c66e838889070324558850f091e09f42f98347049a0aa43e782cf069e04ec29d84828a9b017420f89e480bf134c064863500ba0bb428681a5005e017c88b91e68a97071c951454994c233622a2c15d027901ce092807287b303242dd805d0ffe16841ec402f805e2ca224ec1ad07360bd2017c4a9093a0174017805e87ff0ffc126448384fa2aac24186768a731bf45a742e98a720ba47fc83031ffd14e67fd830320010176114805c88830cd4388405d8a1a069417680c908822e4402e845b082e10744d3444181920bb40d2850d093a12a46258539015a105c22083948a8711b4867454183161cb435382748a7f002c194453d8e021c3c5e180f48a6f028c2c645318a1a2a5a297c5f500a508a61768228870742ec86e8346845308a42d0850d07050f6660b81a50a1a4b04614845f09520f645f0845287ab03241ea452da13a0aa2295ccc70bbd102e2fa840a8a530b5c0534523868e35ba28fc0bb068a08e454084f68a3b0b5c0ce451b84f606160c287c30259146613d90a68a2f16b41964515845e140e3d187b915090bfe17f850306a5144e0c5925103190dae1b58ab70a07096463a43318662221410645018316487c0c642c9891e0b221dec10f077913fe8c6826489fb15fc2bb849d255d13ee3e687b905ae078412281e5137d))) (q (ReplayFast.packedGroup 6 0x112c62d8da31b4207fc13f44158862473c33643698006065c1b4802f082a14660238dde882b000c0cb8369048d0fde20f84f9000d0ece20f8b41012e0c9c57b42f387660bca1b4c23b00263f4c1b486d90662074c6d483f71b45074e3808fd30026107c509800709f210540ce82d703a6388c70e8e290c42013a20ac1f503fe025c7138bb90a310fde0ff851c86d3011c36c430380260bfc337423b872208ec6fd8df505ae0c7c0ff910b2156366c6dd918b1bf108ee023841506d1065e181859b032e004c18685f70c8e063c2c78049008e05cc60a8ddd1bc636641fd823b1bca199c25283f68b1f065c2fe4303832e16542cd8303008e14f46ef4303802608bc281858e848f165402941978b36065c367423b80560c3423f807717e216f20cbc013032e028c2b741978bee1ba402381730bee18cc00985111c1a17bc11d866704f614640358139059e067412381ff0f8e1b947018495032d04e636e919f027108ee2f7830d060609e411d8e0b0b62384a181c3032192371a181c02b080e17dc88c86e503fe0c0c375d0c91b811ba6009822f0a060bfc21580130dcf43247a646e5a1923712371d0c91e911b3e2cd80130d9e03242b746cf8b361b3c2f780130db2011c35c46db9b9218946e246d980260bfc11784fb0a0643247ab46cf8db2011c36746d98026388c16b84e31c3d1b3e7e9801305fe08bc27d86cda1923d422cdc59b00064a7c365c6cb092e37ba365cdf3008e10c22cdc0030722166c7d38cab1bb5166e001859b0722014c023866d1bf60a7c363cdbb221637d2304d0c91e5d166e00185431bde000c1c8804723961ee41b4c369200212648034369808e0b5c2ac836903fe3ff22a1cfe11bda2fb41f7425da1923d62019d0c91e89000e00180330b5216b412e802f19fa000c1df85ef0be6362a12ec25d24ea33ec6788d0519fe17bc227c46d19490976023825d172a311c2f787e91a5a36248888d8c84bb349c6bd85431aed000e019825d0006113c93a849305fa1b1a227c02f008e2e9a001c0330b5216b42cc800324ea17bc13287e7089e36bc702915b1bfd000e2d681270b360d5c0238bcb000617bc3fa87e90c120e7c425835f091e118c22e8b168c134a54774915b203d05b6236816c83af07fc0eb45fb800a0fd20ebc1eb167e497400d90668067097401981d70bf618246f285f303f21b268e78d988c13011c017822f06123f1a2fdcddd008e000c2498fba83af09742fd84650c12075c02486c68033369c12f81ff00311b1e01791cf1b3d075e11780530f461f3418481d71c4d112e2fb844b259a3692304c465008e00bc11780530f461f3418481d7208117ee12e80330bf64a7c6fe45fb8066011c2fd425d8066182412e8ddd005e377a12ec6c7005e385418f82d7005e367c707841f03fe442c6df90ab04ba384a363ce09063e3674701910b1b7a0a7c6fe4609806618222dfc5bf1f811b160fe85388c131824017919b077d182683483be806700cc94f86088c270ee42368b8680671824019861319ee342418f8cef053e33cc8858d028c2700cc65585f51b1d054e13d912c80671824019861302a500ce0198caa8d7f07fc4ea8b528d73385416b84e31c1d1826304861599fa011c11783091b01075e13d90a503ae0662304c6090c2a17cc70780338bd200ca30ac5f719560dec34c46098c1218521eec3dd18f518567e685f50d7918261ab86090d721b1430a8d8719fa0b5c023836903fe360230ac1631956385470882d7063e367c35f86151c251afe1ab86311c1e07fc13f90b31c1609dc88e90b50b62329a30ac39f04f6429430a87c70d7e36fa362ccab1b6111161ec84450e8d1afe83b90650e4a337a35cc3570d7218262f485f51c2a011c3044033808e00ca35cc6b90d7b32ac6ef46b984b232ac122ce1505ae09143e784931c191ad621a8e448d5b0cc473a442f885e04b201dc1890e5a03e401d46a989660d245df868a8d37180c083469999fa041c6fe46959a2e041c7434683888e177a340c32d1d7919f68e4840d20850ad615982b505ae20ca33cd0c91e6d186e0c5861b031919de2fb92cc8ceb0ab486e818f0cea01b2258cf491a823d542588f4e8ceb2cdc95d43839e523cb41c18e448cdf08bc3d185031eaa28dc726466d8092011c6cd466b83e20622334c6df0d262bd2332cff3146e39e2331c047188d145602385148cab177c8df85e28ca307fc8d145078aee141a2e6c4011841159e1c287d9091e101c2b343f987f21732327cea905ae39ba326cfbb1d16408c44d902084a7094c91482548c930cc473546398662390a16acf4b05aa3d5a317c18d0c532a3428085db0275156616b85588c4b0b5c27146238f461f3453b46219a1206cc70e461b83ca27722aac5870aa9089e66b8226828716a40a14111802604421c9c5bb072512fe01784be852f16b414b45e18182178222fc02f08bd15ae060856a805b031401641df805e077a27cc70109f117b601786f8853f030414f45598bde156202ac02f00a9074601781d088df00bc93541db805e076a0b5c04908dd02a60b580a882db17b40b642178bea0ac2098d0c5092a085a079c29314a603d409880f28c2f123c3674615892a206455546138bea17bc71145378be617bc70f447588360d7a21cc4790a1614dc21c84748c2317bc7e2460f81920ac2306c69f0c6a) (q (ReplayFast.packedGroup 6 0x11c01781d706fe3ba41688eea86ff032c321802f08860d846bc41d79e6a34dc0eb8f36838f38146d78e091c02380c6de8cfb0dc207fc08789ee82f705ec90041b98c860e0c1bf92030142071c278800b037216a401d41b9805e03d426c83ca817f004c89f40598196190c02c85af002615ec23c850d191603d40dc837480b3190c1c181ed019600bc02c850d240e43843df8137077202fc1e843b98a1a481c07a80cb0c8600bc14f810114ce12344f98207084a0f8205fc6430706032c91e850d01ea02fc1c3ca6704de19ec57a40bf8a1a032c32181ed240e485416f846301ea136424785310bd2305c176802f091a27cc10383e1080e0e1c23987eb0fde438c00587710eca0f341e380bf07720c2482843b98016153c901864302f6446c2ad83510c3a317c1dc82591b223bf48ab8f52878f37dc02380cb0c86110c80140598c86032c32385310a1a17a407a848d091e081c02c43b983fe18621c1c26b05b105ee0bd81c905b2028201fc5af007d085e1cf821683db003c0f6437f8196190c148830286ef39ec7408a871d050bc600785a901c6099c1784125a40e28b422f4099824a02621b5ceb907863aa21aac0a103e2152a1a5cc8502350c363708c0707710c0e16f8256856b00f46ef803d008e16fc2ca8b9485570c342fb800b182a05cc23f83fb0a0e0de41bb83c7223d00ee00581cf13be46e4396803b01f20b1466641d5839e12e44ef408d81f2336201ec03d0083049c1978002807b000c0468041005e00f2020c08d000601040f1848b199d00fe00581cf13be0f2439680f9007d0106046800303aa2e540f18047091601020eac48b03aa011c0f18dbc83ab002c0f1822f0a0619e2020c0411b7d0236001808d03aa119415581e3001643248e7838283ab000c155800b219207540f1852f1e5d0aae001808d001605f60ed8006811b0ad482d817d011a0ad4655929f1bdd05f615a817d056a0234001800b066239dc0f18f21060607941aa8ae705560b8c12c818b0f3a0d2a1aac2dd05fd0c0e00587a5254606340e3814915ce0c042f042ab9bda011c0f18f2106620aac73b82cf15cd0ad615a80030be60c0a15ac355056a0234001836b032217dc0148e0a86d7000c94f91b904b2002c1b582791c1e2a845a9436ba19236fa1aac00300161454181c1e305d60cba15ac08d00060ad418185f31c050c0e0f18dbd00160cc46ce84c71bf90ad6046929f056a000a17fc3050bc10ad60058515201d023604682618322000a046c08d0006002c35c42478a5e3fa2046c0030016145404641d38bea0ad2046d19b1956403a00cc9df011a46e2001c0190006074c6aa8cf7008e004c2d7822f0a06357a0e9c0190006074c2d78cf9092e35b20e9c1d30032000c12382610026028a130ccf90bf60982123c1d30032000c1238cfd008e0bfc009822f0a06171c69e42a3a19234da123ccf9048e0986023822f0a0635ba123ccf9008e00141238d6708ca35bc6b885f303fe0d541eb8d351a2633e4023818f02b6462c6b8827b0ed20b3c5738333067a0a8c8f04247808e311c291423b8a7a0766064808483a7006400181d30026076468482d709c6340a0ecc1d30026011c11781d90a06364a0ecc5f509f5074e67c8d73008e17d416b82e703d635b2088c39b0c89028e051856f02d5006600180190b2e16642d781110ffe416c3368052822300642d485af0006044484881979f4e3eac2528fae822316bc2d4818f03c610c40239275212a37b44388df107160e841e790c88033006408881970026074c0ec8049008e36620ecc013045e1e8c2818de51ce207f429c8bb7080e27147e741d3a39e284c7e981d8832f00640018458803304440cb80030476074c123846504c201240238d951b4600646d24261848e11940e9801321920c0a123c1d300263f4c36c8049008e36a416b826083a7473c7e986d9008e074a11dc02f048e19b411787a3047611943324247a39e08ea0eac0470d8e37ea088c197048e04440ea801302d60d4e28c85fc83b3014c156804721ba37949458de083ab044412380031f4e376c76485f706ca448c83281d51f520fd408c909683ab3ecc7d7911925163eaa0b5c63f014610e45c041118006065c1238111002617dc0b5804703aa0d4c13d81d903090d4e0098e21219217bc1bf8dc683ab011c88c853704c20754196827f0dd505ae00982ff045e1e8c281836b02d643247aa416b8bee446433c802b2192101c1778f4682230d4c336929f00561444088840702d636b43628e3282d708bc3e6886f04f2436c73c816b1fdd0d4e1a9929f1db10d4e94f851102220d4c0238dee86a7097c1a983e5059e1ea47914111a53e3fc2042c08500261434317808d242e044409d42478a86065c0018247008e376c6f58dab002643246f18db907160d9c3a68775104242846ef808d0a1a18a2123c543048d18862ca859b866239c22c7c0c90c7629222a1c5430026163c0238fd321920dfc36d4261833a07fc71282611b65163e2a18fd30db1150e0cb80030a86011c6fd8dad1bee15262fa85488a87000c2a183911729105612f83e486d33fd47f8918f1db1065e20a8369032e163c02480470d91163e001819706d210542258013045e1e8c28185f7239e4b347388bb71f9d112e6ed8faf03fe139c7d64415832e0da40018647082a1ba40248047239e) (ReplayFast.packedGroup 6 0x118c18640598b5e028a020c047082900c60f18f208033006426880190036010200cc01b006200f400c8efb001e1a0400340318032006c768803100b23b2c0178ecc80b3006c02c811b1d99016600d8ec90bde000c6d583ed16260662018c01900363b442f780311d963b4c15081ff0f6a0c5405a8daa8063004c00c801b006242fc0518ecc80630dec009801900363b4476a836721c600c42c281fa806344fc0ca40198036006401e805900be003c0f1817d0061017e00d8019007a003c02f81e30bde17cc373405f8032016402f801b007a003c040929f00e902a661784ce8103016400d8019007a003c04085f50bde078c3664081801e046c02f807583c643247a0405f84be036202cc019003600f402c90bf20b6006c02c8019007a42fc007832d06620ab402f82af1c89017e02c8019003600f4007805f0479016600c801b007a003c10a80cd00b20e441164059801e0ff4861817300b202047e980a90b0214d45bf807503ca07dc007832d05421ed412341f7884a0d040fb4247883e19e485b81ff235e0b5c0ee42158036006401e8215217e416c007822c847b006c01e90bf20b6003c19685f7047607fc21681ad03161cb413a82c50012432479691190ce908ee8648f28845b073c00342159fa6033400d8019007a098c1549077213a0da40fdc00f07fa47540b9839b01521572066c01b003200f400780cd07ea42fc82d81cf865a436a066c01b003200f47e9800f065a003c58f858500433ca43128f2e803303340fd8019039e0082108c01b1f6e015484141cf8036003c0448fb6819b006c01081fb083603347558bff16f1033600d802103f6106c00c800f0b2a0cc45ac839f073a033473681cf1f8507ee00c811b801e44fa066c01b1abe35846b28d5d085a11b40d68a7b0619006600d80210006002c047841b003202246ee90cf1f75022602a80068033023c1bd81950bee006c001802100321844044408f80360982044c2ad0cc600a46f040218036046c7d48089001e046c00d83fd217e430c8ea817300b2118c040839b0152160429a853316fe01940fd80b5013a10947dd8fbf1f823ef4057808f07161b8418681ff1aae1d3450a80cd004107ee044800f07fa046c0b980a916fe101c8ea839b00363aac5b240898236006c225801b0006022475582a10f6a07ec6ee8fbb09323ef20fdc01b0d79046e00d811b001e16147d685ef04c6419458f8f150a1a3ebc216833b16a606b47d9827703161cb431d821504ea0bb494f8335058e44ca08dc02f0036046c7d68fa7211a376a08dc01b0475036623682a7062e046c5ac81630ee20e7411e80d8839f134400781cf23721cb460c800883af031486f41af886a394a077c2af1a1901a68ec89df01de0314034419980323b3a0cac01b0569055e12f846d10b1037e06f8d7c803711ac00d4151801e19aa01dc1cf0b52130401d41418b5207240c482370a55037e81881d71dd902ee137920f14ce16b431b927302821bdc2bf90ae8173308c2198b78816744dc25e876a81530f6c894805986ea44bc1bc401b80360164036c00f22d9016603680591c2a011c00d80a9000a45b2054c05904de299c9078277059e466c35f904280db006c03680591b62011c778863722da0014221406d803602a402c801b04de01b42fa863722da0014533920f04ee0b3c18c8af90172011c6cf8e0f0706107c0ff81990f3e1ed40ee81e52402303415e8097014202cc91940b9803601b48b68005003617d4137920f059e299c13b863700b22be435f86370706299c137920f063209dc6c08e99083e02e405d8f3f04d21bb48fe87468177299c137920f06320b3c06e82db02ae0b9a05cc1950b6e3cfc164917a80db006c03680a9801645b2036c05900da17d400d826f22da0014533920f04ee0b3c05c8dfd0152403a05cc00514ce09dc05c845b16a502e602c8e0f1b020f7481b40a983fe2d4c02389d480db17d400d805904de45b4002801314ce483c6f78277059e011c35f8fee8037441400d4051821e438c3a987750fce337c42585e70042455c3138429081212440d784690151006e0a880592336170c02c801b1b623bc41688eee8037016406f919b017601641ab84890036384481f82d12071006e0c7846d0c260a845ac83e90f6a0e6c100841f082e084432880b900da271c00d8cfd00a22c7206fc0df02a3002c23940df80b202ec11681fb00b202ec11685f500b2054406f82471b060f7481c424788da058c8678d7e845b0d5c6d88ef51a523b942fa839f16b20f7458b41fba02a411c70a8d8719c2198c3f4416d86ae081c8184151a02237f40b6900c81bf38440b18cfc8177441406f4089801616bc38083b50112273c92690ff09ca487405d40df80b205446f78fed008e07ac06f8fee804b098c3f182ad21ba09943a990e3074206cc13f837d11122edc515928b08ce1f642e78025004607ec21b85470572104c14087d5101d081e2368b59184e075c6be41ed8b52099c0e6818a83af402c0b18fea838f0acc15f82e70ee61d3411641b990da176c54640bf802616bc28083010f7e1f041bc405983da0164172850f24290166321838303da032c0178059017e143407a920721c2485491e87bf026e0ee418e83d10372071c0658643070d071e90384f108c603d4247802f0196190c246820707c202440e38047048e))))) (q (q (q (ReplayFast.packedGroup 6 0x73e0d78fd3032f07fc001800f003216b4198832d032d06be7e9817f8006003c00c85ad066205fa0cbc51d035d065600180190b56003c2d681cf210505fe19690e9000d036e00180230032003c05186310b5a036c0a4c30f0d424204330827306aa0cdc382811b8bee14440a486dc81b700940328fd301b6042e0ff80190b5a000c007819d065a0b5c01940e18032000c00785ad033a0b5c864839881b700642d680031fa60094011805100ca199c05581e3197240dc65e900f073a1d9c1d68b1316b2151c264842907d6126a055c003001e00642d6832d0475019600d8019000616b4755800f00ca02ac06ac3311cd90336066801b068e0bf473640cd8036006400185ad1d56003c2cd40ab80ca006c00c80031d5618c42d580ab019a0e7430740cd8006003c00c85ad00361922055c01b0032000c755800f0b5a02a61988e6880cb0064001800f0046028c00d80af004a02a47e382111f8a07fc1ce84cf00ca1332054c0190b5a000c02880af00363aac00780a31f5a3ebc30f81ff085a168c032c1ad080e0652028c3fd2186120421080aa804b046c0014023803216b4001800f0036063c011805108ca0094066825900ca3b3c71c831f1df1019677d8065015207ec13f40658036348c1198e3080a300642d680030046003c02880651a5638e477b8ee70092103428190e30c021f6428f8eda80cb000c0118efb00ca17dc85f80d501b606cc77d810701c10196001801900463bec032818f001e033412c80a9036610b42a08efe80a3000c0118efb00a234ac773810b0bee42fc0838eda82170064001802300a216b477b81ff00363b3c77d800f0a3a3be2028c0190006008c77d80510bee42fc187821f01aa06cc06d823d01c310b477540dba4923b7476f854d1dad03561ae8d2680a30064001802300ca3bec007818f019a096402880a90366065c1d281e303f102a62a08d2e8133134c286809909de0f52032c01b1da23b4c76584a51a45008e00c85ad0006003c0c7802323a211942f480cd04b2009403280a9003216b4001800f0662150475440a9803216b4001800f00360cc47374065803216b4001800f0046063c0128465019a09648e885e900ca00642d68003001e00bc19880a90ca209fa054c5411a3d01ee66a800680cb00648e885e90b5a1194001800f00ca06cc070817e80cb000c00780190b5a006c1988d10804b16dc20f8bdf07ee45ec1ca84a30d2e162c1d9807080470854011929f004a00c6001800f003216b42e583311d29009610a8023253e000c85f85f7004a06cc1068c5b0d2a042a012c003217e02a46898d6f1ace0e9c6b64023842a00947e980230006003c00c85ad00360cc4751864f09c5008e018801900063f4c10a818f01aa06cc032827f00a60994153925b0ea61f7c1d28023256601ec0528e9880cb003c06682590b5a3f4c86191d50072118c1e9844900ca04fc06d410b831e496c73b8e7f0a9a39f206ac031031e0064001800f019a096401280d50032000c00785ad0215085600c8003042a0c3c10f822d1afa08e42fb900b047b172c08342398032000c187821f217e3faa116c019042a000c187821f045a08e41d281b30aea403c266900c84730064001830f043e000c85f8fed1fde12947ee422d80320854001830f043e08b4054cd751b0235fc0ff80a8845b0064001830f043e42fc6b4421f8a1613ba10ac0250032000c007818f1fa6033412c8031042a40d4001800f003216b4312854120a5085600c8003031e003c066803100a2096401280d50366065c3cd83a503f3000c7e9800f0a82432410a41978366000c7e9800f2192045e001800f003216b4196843c81ab00642d680031fa6199c00780b1065a099487187750fce03541d182a3073a2c4c3b387d916b2151c2148469178a126a058c003001e00642d68d730c4a35ba028c271001e16b48ea803900a20f4c0f880b1254900c600c818f0006003c06682591fa600940eb803103c615047a54031831e0064001800f019a065c5348271022e16ac0db82591fa600940fc81b30062279c0878541042b3d442668f5680630e841d2803083f3000c00780190b5a063c06682591fa6009419685411a8507be6b98d35221635ba012c0250101042e1fe91d500720f4c10f844907c248ac0374025a53e0064001801b1d56003c0c780cd04e609c40cb80a1021607e4012410b8966031414e86a90086042a0cbc271001e16b419b81ef02a208e403880998a1a0324277858c8103006c0408fc480a318c421383fd2186475401c84810cae0f4c03b81cb0b9a02c404c83e0804b063c00c8003001e033412c85ab032e006c755804b04ca00946348fb91ab63f3c78d878100a1009600d801900063aac13287530b562ce410a81b30bce009478b4215800600642d5801b16723aac318860f1aad065e00d8fad032e35520bfc0190b5a006c310408f85da1d1201ec17f22cd000e01e801b000600642d6800b011e377c28a8fc683fb03241e841fb83fa07fc71d41f7808e074a0e6c5ad04e207340c3411982321dfc31141cb864232320ccc5b10c6226ac27e41958e8e1302066c6310b5a0634066851282fb16b425c818882df003c53185ad03e205440c681c92551036628b8018819b1a8c8b3403d803600f2051c1cb14c102067e38d591f6e12947e140758a1a2e240b784f280bf) (q (ReplayFast.packedGroup 6 0x3140a78c6b071e10944de87070dba1b4c16786590c36088c0ff8038804300cc012801900620084001800f0b5a006c021864d09260cc43e78e9102a63a4a021c003001e00642d683310006010c06d80c50006003c00c85ad030a1a6c13d8d1c8087006431a8003001e16b403880430092140c871850d019230e422b40438006003c00c85ad0086189472940718006003c00c85ad066200e6001800f003216b41968e4c8067000c0078025003200c401085ad0036192400c80330006003c2d6801b0072031406d83310d36344201cc0190006003c2d6801b00720cec31c40398006003c00c85ad00361ab2019c003001e00642d6801b0b3500c600180330ada009401880190072000c00785ad0086146c7a14033806200e4001800f2192000c00780190b5a01c427182d7008600ca038cf3f0087000c00780d880730094018801b0006003c7e390c900363f2c19d8f188063009401083570032000c011800f14c6075c01d863502de16b4176850d019200c48f38461031a11dc32b84c30af21622018c4d30a1a0574064813723ce01ac23b83d4804b00841ab80190006008c0b78337001e08740ea85b102fa17dc25b8175004a21ac0da90c10a6a44fc24284e10aa900960128003001e00642d68023043a17dc25b817d02ea06b4853827921be10b417540258032000c007802302de08742fb8337096e0664012801b0006003c00c802302fa06b42168fc6804b143406485448043000c0108fd3217e416a010c039004a008401880431fe60f5c73c4065831e496c05440438032000c011816f066e003c2d68ca307fa0a1434780bd00e20794032809b04f62c9c74680431d25026e815831f1d210196001800f003216b41fe802321861a3c0b78337050a02f403881e50b0646ac2b0850902c247541cd8ca30ace1fbc3f887f521c61ed484e90dd0c46223c74c84e314f20b5c12e4031804a0064001802300623f7400c8023004a008400180310072019406e90db21bd019600c8003004600c40078a630b5a00ec7f98ed91ad20464791404383fe0902018c00f00c9008601280190b5a008c001800f02fa08742fb84b702ea16c40ea8631007205bc19b803100a221ac0da802121820a746539192806300642d680230006003c0be821d0bee12dc0ba816f0d3e18c42d881cb03aa00e401890a704ee1a3434480430042129c04d917508320f32010c0190b5a008c001800f02fa08742fb84b702ea429c13c802081530064001800f0b5a067416b9009072e3a12051d0092216401201cc01b1d56000c00780190b5a006c01280a30c920064001800f0b5a006c05480190006008c0b78337001e16b400d83fd2186475401c828509021a3c1cd80ad017a46ac038840703ca1f643f787b5111e39b2051c01b1f52000c0078023003201962d6803080a30ff48ea88ed00e100c68618039050a120403b91ab0b05008e01180310146014403285ef1d420f5c82640658032014401880230006003c05540518062000c0288065015f076c86f409583c6333a032c019000616b403285e90afa416a032c0a30062000c03290bf039e000c85f818f0146496c018800f219219d2032c0310146065c0288003001e01ec157806480a3008c00c818f019a3f4c051802300a200c4047c003001e00642d68331030a09ec74e4051814600c40118003001e00642d68635012a014419980af09a6023c28680c90dee17a423091e715be123c12c83310ece10ba057c095000600642d580310722065204ac003003216ac0518031001e16b47e980af012a078c19880c50a1a479c23184ff01dd02be7e980a30062063c92d827f0161028e01880190006003c2d6801b014602bc04480b51fee416c0ff819d05ae473c7fd40af804600640c780af019b17dc2de8812815f028c05785ef0bea413a057c0310146008c001800f003202ae2d6832d04c60ab483287cf14f21b8a051c0a3239e000c05180310036003c04480b50155028e0118019031e16f48ce802500620064001800f0b5a3f4c0519083065a042c17540ab9fa602aa051c0031fa6003c05190c9012902ae05581ff01c1028e0018019001e16b486191d5007212041e980770b9a2dfc09490b70005025601880230006003c00c85ad00ca0cb413184b120ca09ec62c811d1a7901960188117036607ba018c03100363f0c011801b00623f4400181d71e360cec7e740318036019401780030062003c040c0891f5101960118019031e16f48ce801b004a3f140118fc703fe3f2c1dd8fcc80a3003c05185ad03e2458c1aa40318062006400185ab019900c600180b5000600642d685ab00a20202011c18f0006003c00c8023006202542d681d10036420c02a846500ca3eac7fd831f1cf501960c78003001e00640118031012a16b40e8801b210601548e885e9039e019204ad083083e02bc04a83b302424152032c0190b5a00c401181d1005e006c001908300aa47442f49121001e3f147d7826306621f8c73482cd01ba425a018c0650032008c001817f253e00c42d6800f014618c40a4417f80ca00940bf902f0032000c00785ad09c60b5c81a417f80363f0a06dc0c52105019606d8065003216b4001800f035e17dc85f929f0b9605fc0fc865306624a9c74341f98046073e001800f003216b4198832d0d6906be06d8065039e008a0cbc197035d) (ReplayFast.packedGroup 6 0x2d620e5ca7115e212fa0e3c4830b76335c31b826f036206d40398c1b0cba2b648c141b5869a1f2c61f41b388d63a7a0d8c26f038245c4536821b09b61eec90741af953626c4571419d93d214aa0ccc08f1795065e74f8d9f03ee39b2012c08f004906567488e3f1d4e444474141858312061c0028b05041e09d208bcc6d022e344a0bfc08f07f105f6047864a82d306f4582818682c33a0c1138e6882a7023c131414f808e014a0a4c08f054d04763188551196e0b6441286f6801b003472d4119811e0992014c08f0051036e06d8c670231036e06d811d1526046208ec11901b600bc66b811d0b6a07042d481218a5603bc2908179088e45441e640ef912a4a8435840db8232319c06d80130b5e038c13582590196190c2bd8463023a018c66b802f029e0524149828d255a05440778120829f023c1a5414981b6004c2d780e314a6335c0958121811e036c00985af01c6032c321857b179e118c12c811d00c64a7c1b5830d054e3a8404787e10ee2220468e8e3f0b4a455c247924b1ca1036e001800d19ae047403181210292317c529812b01b631b4047864301960bec5ac846d1a15036e0478003001a05245298cd718be04ac09086b31cf6344c2d2861701b5052604781210006003408e806304ee0a4c14a81491cf639142088e828293000c006929f052a0a4c13b812102923aa47258ea7092a0d0c7514149811e000c006811d052a098c83b8121054e423c031839d2222052460f8e3e8293000c00682931c5904860478003001a0474031864301964a7c0178e771d263a240908277052a3a4415383810fc2123c06c846109da0dc47454121823a018c66b802f18be294c09582591a2a38d41d2846d0a4a096c3f48e910eee10148ab8e46823b4a7c085811980060032085c0cb0c6a042a08bc39f074239ea08ac49504fa164a085ca6704de0b640b48295017503161498a6680c73a6c0628013163e023c0018e63018a3ab474d802f1d1e393c0858ea500c61a1475a85b91c7a32b47588d1b022a06b41024115811e000c731929f1d6e03145468c6704b2150473940638006398c06285af002600bc747839b0742475468d81bf022a018a085c0031cc6454406240f384fa1dea077ccd7037e018e0318b70818b0314747802f1d35031674d808f018a393c74080ef1d4a0e743428eb50006398c2dc863b0162049c54891551a36032430140ef811e000c7318a931a360e7c3428eb50c760bec0028838818b0314740832f011e031434d8d1a81d7031c18140db9d06023c73d83a10b4a1a1424780f31c890036047929f005e3964733800d1cca03ac06586431cbe03bc72b8265054e0bec87188471a1e14fc73186e11922365c06d8e41092a223472e91b904b20f1471740ef9cbe03ac32180cb253e399c00985af0a7615ec07180191cc503ae0758e54810b032429d8585010903ae047802f1cb20034732929f1cce0ab4131873d1662397c0758e4101de101c2ac8d9701b6161468783f31cad03be047802f1cb24a7c733800d1cca098c598850d01d6390472f82ad0e7a2e441f084a1095a162c2ac8d9681d7159473040e1811e2e5206cc08f059e1d8c529825904ee2a1c35d83a8801b0324717800d01b23904687863b01d642dc6cb804701c103ae0068d0f005e396431d929f1cce085c72b40e1811e0adc3b8929f1cce16bc00981c703a615ec1678e5508c642c43b140d9a53e399c2a78e5506920b5c06c8e5708fa398c717825f07ca011c2c28d9681b34a7c733802f1cb20034687863b042d003606c808f001a395c72f863b253e399c0178e592372277c12c81e503aa398c186831106b20ac206cc00d1cae39740178e590c7602c206ac08f089d0036006856f1cc618ec2d7857b08c6397c2d78e2f001a4a7c73381b11caa038c12c830c819b023c30f81eb07da1f9205ec08f0ecd02c604784aa815f06fc8db4053811e014a055cae10125026e04d823510f102a60608b4281470aec8fa409b8dda28fc43c40958b0e15e488f8172811f023c2f785f31fa6000c7cc85cb0112412c02c878320b5023e544802f0b9502262da84f680b317ec85f8058810f003c2d6887525560542031ccd9098a018c18540738b5e01ca040cdcf008e10ac7bf407b87de3dfa039d16710d901c602384271ba1019678590bf092e36da02fcf05005e3c1a021cbdf0b6e45ec20f84a3072a20d42c5844920de0f841d98072807314342af4033a53e3e1a018d27717b500961df8da08047127c37940218b6213f200dc2cf07dd006612c805e8007006401180210cee3f4c0188021000602bc00c8003001e008400d807b0062008c33b802500c9006e018801b0006008c01085b3001e284c0448a0b22f6123c019827b007207fc8d080030046008452b800f1dc618240758d72807300c401080230b66000c0078a13003600645058089083e05bc2d6900705ae06740fa80868067008401185b31416000c0078007003602245098019004a028c22a40318036000c0118021005e003c5098080804b295c2d9802f02de0cdc00785ad0c621a7c0be81cb08ca0bcc65d84b702ea021c43581b5218214d458340218042172c00d80031d56075c04a4021806600840188025011d00ce01080310006003c00c85ad00360352010c0310032000c011816f001e16b431a8033004217dc4ec83f50a16))) (q (ReplayFast.packedGroup 6 0x12c0938005195a017406591a7006a00541f480730aee276c05987110d1609dc03b81eb08163d4203bcb3505aa3d42039c3fb0aae447a00ac05d024e00140b9837506f203dc2d084e10af244dc3888014806b21848d38127000a18c443a80a10e5a09cc0c680730b2248c44ed848100ee00d427a911f025d032e068800300ba32b40d18047024e001406580ff07d2074c0b340ff8c620344001805d0346012c093800506f203dc2bc913701fe195c0c681e5180a06ac13b8b351e8903fe110868705361c42065c0d1195a011c093800503260fa4065405d818e049c0028701044a13e407f908906b610748f181730b06168402e907e8347011c06380051e023c7c78e883903d63c6c1b9804f239606b45e88f168327102c0b3cf511ca6181c6a140d181a2436a0aec11304ee0e4a0a3c5ff0f860bd2068c0d1019242b40ed8527000a3d148a3800307d2051c41c81d502cd034685681db0a4e3af40028003028e20e40b3839d01d607bc3aa846908da03242ff8127000a096406880af0316064c69c414781923c1a004c0af037e002426041458bce1d340a94141824e001495680a1031208ac0d1413d835a06fc6c284cb057e3fcc3a685e707360e84112901282131d8c0849206824b04f409d8b9b028e12348fc8489171d02d67b880b503d6437c6e640b59eee1bf47b880b502561b8417b831b05a600340b08145059e13b409e87a902ba2f8c7b640b58dfa18dc26d8a6704de373413b920f008e0b3c0a087b30f6e2cc416986730cd2058204ccf7f00923964064850d253e161414f90831d7e3e1c7b58d491f020264095846d02ae2dec7ae8f7d0c860e0c09280b505e102662868f81053e3c1494f8f870192136c31a80991eba11847c2848f0ae5030e8228ff31b0a030c779423ba27603aa0f0cf231fe63fc40f08fea847306ec8c042358b6a07042758ce50bbd05ee2758b190bbd032e1bc848701ed007e0e6863705be05ec00f40ad9d8614f409580cb0b5e00640b58ec68063004c5be863b0b6216bc065826b0af6028423c81c9031208dc90580310159078624a81e082d714f42fd85f7176605aa119c9fd0bbd04fe8d3808681af00a47c4406f80063d72026c401009a01ba035c13f00d62a7406b412b9f3e037e0958f7501be3e3c01780c91f06088c39f8d4e825704ac7c740df896a375203cc73d01d5014602890bf01bd01467c7812b1f1e44fc7d28f8f1eea01e4028800d005e3e0c005800f1a9e3b146ea839f008e0a7c7878b2f239211441b740df829e3752047c08f01bd05b6047816c845b023c1ee4227811e175a103c08f040d088e047869a843f023c34a421d811e1a6210bc08f05cd041e0478106842b023c27f4211811e103a107c08f0ba5083604785d8840b023c2a941ff811e1a120fdc08f05f507e6047840283e3023c1ff41ef811e2d620f1c08f07590786047838883bb023c65841d7811e0c5a0eac08f162504b6047812c838f023c58e41b3811e0aa20cec08f0541058e047860482c3023c3614145811e1b020a0c08f03c1044604781dc8207023c1264079859e0b5c7b280cb0a1a12343c3811080a33e940288f7500922822028c0790b5e004c18d81e5134601440814131811e0fca095d29f025616146ea412b811e3e6c7d2804b008e07ac28682e702230b3c16b92151ec9040e6ea81eb1f3503ee047852c81d7023c15640c3811e058a05ac63d052203aa00cc0130c86038c00c857a804f213c42180130baa05141f48110804b01240294009858a0b0c004400180023a1c0128027018603ec09581030b5202d2095c0011d0e009406180fb1d3a12540138d171d2e190474f8367016a438c0e0884b151a39e2081c0c301f6335c08185b5038245c40d8821b0a561c8c53685d104a9040e01380c301f6009400080b51d0d03ee66b85b90c7a0a54929871f04a2001409388410319030e013802501ba00047438cd704de09ac061828d052a0b6c05080b50b6a16a40a0852b046228c2062c5870d621482061c027004a00047438723018602d668b8e95016a3a72061c72304de16e491b824b035502d60478130804f009406e8cd7001606fc42f802704d6336405a812b0173031c12b40b599ae0a344fa8a1d0141009e7ea80ae804b0094724800b037e217c66b80c3052648340958256804b023c0008e87004a0a34724840501861c8c062806304c63a5c74e8d171d2a3a643f183a1113d009601284051c910096047802500023a1c72480c30e4603140318e9d1a2e3a5471b83a10b4a058c1b6848f1cf206b492589a3151a009c8f4402585263922000c001024e16b42d7808f21be02e473c400188d6120c0d985bb19ae45540e3806300020964135802501f602d474e40fb8b760704391819d14d902d674a808f00c60f0c1548c23162e1fcc3708376804b023c13585bb19ae08945e880fb073606b408181d504ca1d4c012836d1a32179c71c40259a3a179c71f4001811e05845e881ad044a0e6c00081e508d6071c0318483004a0db4757804f1d6500960b080fb016a00920eac08f1ca20db472541618002079423581c70366335c0b0828d03e239e40318e9708660c420b0c00118ca05dc06384d6800316ec0c6886d030e001400780010c16093c6448b088003023c0e081ad08d6071c11f82770172023c0318161000239ea0e7c08f1846) (q (ReplayFast.packedGroup 6 0x20e40c780c700123f0c805802b18990026004805300960114023804d1bf900260638015000a049c00481ad0312062c01a85b904b201547e5805103fd0156025818f002a00ac038812c8013014400a804b031e0374063812700aa45540578b710b7209640f2805d00563f1c7e5805b183e39b483b800906ca377a02ec015018e3b3436a8ef280ab031c0288127000a015402e8ecd00ca36c402381d3239230bc8bf406580960114026405d809601140c78015077a00ac023804d21410156025818f018e0152028c04b031e031c1cd83a123d6014402acd59005634a2028c01501ba049c05791d716e5012e0028839002a031c093804b00aa01740288fc320661254032839b073e35f40578b7304b204340794065818e001441c8fc3002a049c36a8259015e313408a8d7c80a30154025812700a245542ce802880a3012c02a805d00a2005403280bd03c6014c24a8407008e384c5698087018501ae30f839d024e001484787df108e0d7c8e085c908c606b434981890cb6079436f816280cb005405e81e3092a103474e405d80a201540258045000a20e406381270b7245540db80530092011c85c805d073a02f40f181d50052123c20383e90b420f840328e6d1a2e3a7c052807680cb001441c91a710c218ac60885b9024e001434883ab04da066c396405d824e16e48aa8045000a20e474a8e0b189a04fc0b64055808a049c02a85b922aa012c02880051072031c7db915f00a60bf40238e871bfa04fc25d820720210156028800510720114805804b018e3edc00a81272026194c108875304b2062c05781ad1aea108c25d4051808a403c0258051000a20e400a902f2082125405e4051818e3f1c0258045201e049c2dc90b92086001441c902f000a049c2dc81d3008e0b5c05e80290bfe040c24785a104b209dc3488e0f10ce06ac3848c7080973fbc0228fdd000a20e47f580c71f52049c02885b9217245547fa8d6900963fb2028c0451fba001441c80c71f52005406e8ff303c2125413e88750ae63fd43198051010e0cdc10786fb023501467f98015018e3ea40228fdd092a001406e883903c221d47f58def008e0edc0328d68808b049c02880450b76001441c90b900aa076c7f58fef1fea05747f6405580a2031c02a8fa880a3049c90c8bd1035a08941cd8095000a20e4093921900a23bc477680b31ddd01160028839002a031c0228fcb2066076c7f98bd11de604f4023805c808b049c0028839002a031c022806b013e3ea47f8827d041a1f0c096409f818e0152035c5bb008a005406e81272432001441c81cb10ea06d40358259018e01541088fa880d7049c2bf85bb15b200140c686610cbe18cc1894045824e4864112839b17a206b404a8045000a20e404f806b1dda3bbc17a917c813f03ec00a8127243208941cd8bd1035a025413e912d02e2361a035c01504fa049c002810f0bce137c3a882590ee61df484e818d01ce2aac035814b140d025606380151ab23b341de804719aa4282038c27d1de5017666a8e1280a300540018bd1035a08941cd8005107200ac0a28d751afa36040598d7e806b05d40d48bc9034d00ae028837b002a0374002804d005621d405f80350bee18cc2888133027206e416e82e315da050201ac05106f601340028839006a030481685631c1500d600a80dd06f60134002802b10ea019430a837b009a005406e8005005621d4032812707420454038805d006a384c0fb904880e3049c002804903a619f202ec0c7024e00140cb402b86f6013401580d100a6097c02382448057005409385f700562aec203811900a6438c02381811c25014600a81271f1a3e2c02e805104be075c8c292690bfe3e4c85c8071239501767c68015024e017485f91d51f260e6c16b85c5001a047c3ed8049081a027c072906280bb3e2c00a80c701ba049c0028dd1017e017402384e703d6074c08f82171f260aac16785f70c66451c01585111a9602543778407067204e417784dd1f1103460938005208e07dc70840cb85ae03060028f93107240d2046c0031ebd01ce00a91850259017609380050119005606080148097187c03b4045844a0ebc1d88127000a44a40d7401581923cf402e90a9009603440398015019603ac79b8f570e7a33542ac8dc4802b001441c801501a2049c79987010b7608942378cd517a248cc1cd8d3b1b8206b40228e4b083e057a065c0d101d61cf40598f39009a15646de40b3844a12745e8408d868a0cf40f987bc80e7034402e837b009a01cc6df4065824e1e3c032404d884e0132039c0052152012c093804703a63d12032c127000a2dc40df808c80bb000c783404b81a2049c0b5804b1e7a3cfc06885f702e60fa41f8812702d636fc21f8f3a8097034400180051072019200ac0c90006034409380150bee2aec03240158006034406380150b72109c7808f131e16158c6db4015800603440638015009602cc06580731e0201746dc40cb80060344789805d1b9102ce00180d11e16370c02ec05d009901ce00180d100e632b402e804d1b8a3704679861f1b7a01de1d0817f1106044a026c127000a0ff48ea80f7009a10ec0948b7e80e7034409380051e1a36dc78491d50736051a025c003000a20e478340158006034400281a3002a20e4025401581a2000c0d1801500973c4c2b18f0a802b034400181a3008e) (ReplayFast.packedGroup 6 0x199c0308fab1bb6052430f81eb108e040c31a80d2803b046c0338029013e018400e8faa813f01846aa401d80d6187c0338029074201847d9863b005e06dc00d806700523ecc764802d10c23c5400e862b13f1019e00d806700fb319c321802f01a5006e03580290036000c0278f6f022a3dc430f820503d6012c6e6401b80d600a4001812b0a7a3dbc7b8801b001a10343688471074207ac6a38dcd0a7e3d6c21a8022803714f40018029003601847ad401b800614f47b8806d04de373400d876280d7013c01481190952012c6fa40678c86019a014c04b0052053c70b809f00d603040c88cfe80d7190c31a863b0c7e06746f08e191c36387488080558dc20b5c02a4067800e319c017850d00fa2bfc03585ed09b2019c06140a3855e008a04fc14f0096001c015800b1a01020e23190ce80ff03946a8407d80fa318c149856b02b6028c05e81c280fb0b7c05c405b8af23252016c02d163d0126001802300b6014c024829f001901d6025814f1b99016e02d8061853e008a02dc0230e460a6441c800f152616a45369151047e00bc1098c0b253e08c403f8235020a040403040338436195c2868afe8047012c0198047004501061cf839d19fd008e011803381c201d2011c007047e00cc03a80410016004c011866d19f236b494f850d021e37ec6fa82d709d237e48d3809f0106123c0a580e90efa0772011c0750016008c02d802919fd016e0158074804700cc03a800b00821c8c13b802300b60e7c94f8db502b2164c2868e2b091e027a02dd29f1a11008e019823f14da1c8c190827703ea07042d485b50026002c01786b705ae44b43e487b5022207940c3816900fa2b7401181850602143402d407580660104017814f0096043494f80071c12002c00982d719f637b4286811f1bfe0704536872300ea16840fe806b00460d440a1411f805e0e940fc81ef0b1e381a086c02f029e012c6ce802f029e012c0248033253e0bb42058e088163082410580a080f707ac11440338006012c0208033047e010c08a807b008e0b5c8e5821703d60c247cc407b822a373403d863b0182046c67a407b833a044c3da827d1bae15647ce4029805216840584033805e00cc02fc09900a500ce0178dcf005e00cc16b807a806700bc0194041823e010402f8125000e003c009929f0236049c0868d431b9208b47a841278c6a00bc02380b11b82033c0fe410d80be049408682d7023e010431a80b1045e07c47a388930b7201dc2f58f48823f0494003800f00264a7c797811f1b750106003800f00264a7c0938f2b1e5e3aec6dd82d70081049e02f811b024e00ac69f41278236017c94f802b1a861524690412580be046c0928003005634c2092d29f00063c4c7818f0b0ac616146db405fa53e000c02f802f1e72001c0078dbd023f011c176840a8237002c0034115a53e009a086c5b50815034601780031ed5033e0e085ad029a034427080ce80df00bc03740db81b639a2081cfb51f623eb4370816281ff00bc06d8e6a81f716c414386a7017d02e614680b881ef14848df85de816f0a2414c80a0810b18d404280b708f64732028c5b500a205a2079c4470c59031602885a9038216d429591bf018a29f2078c5870d6101462d4805113fa46fc29040e5806a375a002c005024902d600280b4803f001400f40d7800a094a051c005014502c600280b08033001400c4023800a008a069c0050bb901d600280748177001405d4061800a018200ec00500390346002860c819700140694083800a020a064c00503cd031e00284408187001422640c1800a07ea05fc00507bd02de00280b6817b001495c40b3800a1aaa057c00523c1027e00291da812b0014533408d800a15ea042c005143101de00289b480e700146394071800a1172035c00508c10196002813480bb001409b405b800a04ea02ac6fd02c101460de85b50465013e0098006804f009c0a78dd8808b07ac18d4027804e01147c340279f2600140138f79006a088c6a9404d8e8e11141ec84490401012e00290de808b00bc7c94043982e0212010c631004100460088284802f14f400b400181b6000201ac005210500ae0028222804f001485b4007800a001a00ac14f1b95002683b87e316aa0e12002c0c90012031c0468045001200ac02681db0006049c01a8f6d03a2352c0ef839b002a001402183bd035a062c12c80268087011c0248dd100860032013c009008a00ac02681db0006005409380351eda07446a58f8b00963e24117838d08c6009c7c640358012014401a802b00063dec0ed8f6d1f1a00240018f89024e00140398259031a062c0f281ad009e3e2a028c0350056002402581db009b000c7bd404b8012000c7bd905f1ed9011600480031d8100d600480c7011900ae00a837b018e037400480031d823d7c0158f6d006a46147c89235017a075c0958045000600240638f5f0196040a022c009002a031c7af863303f2083c16786fb228900d600480031d82031c7af802b1eda00541bd80dd1f1600d42478cc51992011400481270bee451c88c83e914663e22022cf8b1f26055c05e812b02ca3e2201ac00300123b040638f5f00563db409380350256055c7c985f72232035a01ac0090006031c7af802b1eda00d47c486310012000c7c6806b029100d6318801501ba031c00285b101e100260258045000a)))) (q (q (ReplayFast.packedGroup 6 0x36002804b0ad1000601280008017002c08d804b029e341a005c00b00060034002811b1a9635642da8723009616a46c08277052633f48878d39008e361c24a91cb11c500360028f7b152635d2005c0130016046c00280031a95002e0028007009e002c6ac8d291aea35a406a800d1b05005602381988027012c003800b029e33fa008c1c12376114c90284ea801b02541378637104e0a5416c81b10175001600d80110026294c62f80050b6a2f62002c003000a3e64006812b022a00440098c5f04b2294c1678643061a0dc423184ed15fd0036008801304de317a002c0110026294c16780a70022004c62f826f025605243f08005253e009c008801318be0964529801b001a3dc400b80b4801b004c00d85a9253e009c2c28019029e374a002c00d253e009c00280110026317c52982cf029206cc01587e105a6005400f801d0dfa0584370826f0255007e14f8f0a802b00140a487e1001a00ac94f80270026006c06e8015003a3e746a680fb00750076008801318be0964529801b029e01fc00bc0270b6202fc010869323fe04aa00ac00503660d3c08c90e30022004c52982cf00361bf40c082cb03fe125420384ed073619c41f383e100ee1a4c2cc91a48027006c0248003002200540e2814f0025005600a80030022006c02487231a890056002802b0006004400d8049002a14f400b40158006004400d8049002a005e3918f5a802b006c2d3858503b1004e01a8dca8023006c2d480150c86007c29e8013011a07b4071826b0022028401881c901de062432a82370b3a17941e083630245004600e8011003616a400a8003003e00fc00980ad0c860234231853d02560014147829100523c2c7ce8dd31a9a125402383608023006c2d480150006007400f801301c602b4135824904b2190c046846303da14f40958b7d002e09dc0029267002201a41478291064a008c013830d1e163e746a6849504323e62011c1550dad007e00d85a9002a0074011802d04de1d8c00f826f0ec60ca42fd806d0c8600f417c82c1010a035c28680fd01ea040402e402d805e0054176850d005a0d4407a402f802a190c00d929b03920e0c28680a123de032a011c01b002a190c2d882870522008c019802d03920e0c050402d803616a401785e30bbe19540bc844713be0f32011c26f0239005600d801d0092000c0258014803b006c017801d004600dc31d9151006614840a1802d09c201c2019c63b06a21a94039402d9526148402b83cc8047006c2fc8023029a0cac0674023803614f454981c10b5216d40178023005a00cc50681cd0436309451889e909d608d402a843b03d100ce00d8c0514d900b629e801b038216a42da802f010e003c19b8a0d031603dc022862d00a9008e00e801b038216a40288a6d15ba02c461282f905fd0076633801c800b008c00287230035008e00d8005005e00cc633802d05160a6c01191511f4e010c04480ce808700bc7dd8fbf0b5207040a88ddd008e0fb44db8eca8067001400d8043006e14f4002801b0b6a00bc019805514fa2c2c6218a31141901560e08a930b5216d40bd4033800a006c02181c1006e18d42da805700aa0cdc19f816f034e44d40194055803600140218057058200dc022805480af07042d485b50d06148202ac0050036010c0e080370b5228ec0c3800f161a29b41908add0f76178410940458c6a00bc1398657016e016c0384037838216a42da80c50472086c15d852b006e03c43164043800a0076141801c807301e40e340378a5603cc2f1401d803616d401785a9152607040d88120800b00bc00e8043005e00e494f80031efe009c7c286fd008a037c37082f705a601542f8816100de13b4167803702120012022c0a300da01ba021c0390086000c31a853d005e3dfc6e781eb0636034c0064043805e000c7bf80df1b9e07ac02381490636085c423800d022a0b5c370806f1922015c0684039808601bc01c80228087000c021812b00da000c01780430256373c001802f0a9e006c29e80d11efe020c0594043800600bc040802f00063dfc00d85b10b52003c071826b05e20b841488f870dc200dc04c80c701a2288c439402980320164013401b809e006a00ec0031f01006e0258029003a006c017804301fe017c63380451fbe3f847f18fe704060eec58d8fe8808b00bc014805f18ce006c00e804301fe01146ff8e031c02381c10183bb16363822022c02f0052017c00d8045203a07ac1f68b1b2052042c1889024808b00bc014805f0086006c00e80ff008a405c58d802f18ce4084811810b203e052405387e101b1017e00d801d008603fc0178fbb1f4e37747de81a51f71010e00e801b005e010c7dd8fa71bba3ef403d8fb8808701f4014c01d0006006c017806f01a23df47c08f7f0052373c06684630a1a481a014c02f0006017a00ec061253e006c017801d1fc608ec746401d80360074017819d0a521ed474585590096367200ec02f1fd208ec749401ba53e006c00e806b0052018c6338043005a008c6338e691f5a13547d54063803a01ac01480630a7a067403387b501b639f474285590096366a031c01d00d600a4027802f061206743f3910100ce036c03181951cfa0154742406784061034174401d809e00a4033801d00c24a7c7da401d80ce00a400e80611f59007635b8067009601ac014802f003a) (q (ReplayFast.packedGroup 5 0x46c00985ad04e618c400580090059002e07581530e7a1f8c005839d0b9e45bc0f740138236001c391804b004100261cf800902a5002e67f83151b11001e0258277000e0964005826f025a00141a9400b800e012c00e8013047e120c146826b01624ab48dd8005001600341cf81ef029e2a92009c013000e096413b804b023600540028aa5025a378410a8cf68027001c00e8a6d016209cc135811b009609dc12c81f5000a004c017803903d635fa009c013003604b400c401b800a1ee43db87e7213a090c23a4007800e070410d801b090606c4062401b800e070410d801d14da082c058830500961eec0fa811b00361784152401b800a079425c8039154a00bc0f7801387360e7c008800c800f001401180070096046c0ad80ab003e165c2cc85ad034e006c0fa819d0f6a0c540098d7e8047001c025801d004e0c8c011818703764ab4014823f090603241c185a1006644540054033800a00b408c82150a0a2a92016c0050057053c7054029804e012c19180070046061c0cd819f029609dc00e82a5005600b4014804b000a36fc018c005044e0fb479e402d8096046c6798047006100ae0c381ad009600ac025811b005a00c608d800521723564002840b1b0d00be0028cfc805b00140238cfc805700a4015802d021e108c3bc80e6805b011c6d590b9022636d2015c3a501da12bc247809d012e101c5e6917b001900a602980471bc242e40898e1c804f001c025811b003e008e2cc85ad0236012c0a7801b8036046200fc1870336024a00dc7e7003e44540064007804e0be4182806502b6008c199801d00360244003401b804e0be4182806502b6008c199801d003607d4003d22102ee001a00dc02705f20c14032815b003a0ccc01182a50b720c1c0f2804b0236006c006800718820e540c1867f0cf60e6c32e8005033a07bc3da81c71549006e0148149211e006a014c005073e00e40f78463154a18c414b4023800a007408d802705f20c14032815b067e0ccc0f2804b0906032441186af0b3e001c0bb81a703ea31fc045802302be023a013c04b003a046c05881f301f22ab48dd833710c2003404b84070136488411f813100150076025801c804700140d08c7f0116057c006839d03aa06740f783e90f6a118c0e38aa520fa0f8a010c149211e053c00fc005154a01041af401d868a0cf40f9801d0b7605a42cc9114803b0d1419e81f30236007c0b4859d000a007200fc0050b3200760298047043900660028018803700146bf8c371af900667e283151bbd005e02580050d95000e00b800300e9005e003800f002d004e08380130019005e0028003002a3742009c41f0099) (ReplayFast.packedGroup 3 0x46c0048025022e00140058e95000a16b400681d502a607bc1f487e308c6345c05284330262172400784070d261cb410f83e10bee2904568400b800a3a62004cc65001a00940028117039d001e00180170012001400c8013003a001c025811b0016383c1c98e0c8017001430581f5074a2cfc0238c65035a3bbc00584cb006100660028013000e046c6c083931afd004e00280070e46012c0154009800a000c00b80070e46012c08d800d0012004c6be8e0b045a40b2009c005001a054c83b8013029e2224709848f092a1a746df4013800a1852005c5710151002600385b9035607d40d481ad003a1bd400687230096))) (q (ReplayFast.packedGroup 2 0x3a52005c5c1047600140054009800e005c001811b001206f400780130b76182c05783271611004e00481c1004a046c0068005022e3a5c2e0800a801f000c00b8007001207040d6811b001e0094002800d022e38dc68b81451c91003e00180070c1607d401280051d2e139c005c04b1b3d00263918c65001a) (q (ReplayFast.packedGroup 1 0x3413b800f000a05f41f48e6d0226451c74f400f800a0e7c68b400b800a000c00b8007002a002c0258e0c8017046c005839b002208ec0028d17074a) (ReplayFast.packedGroup 0 0x9e000c00b80070012002c08d8001004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38447 : (runProg 6 (evenMask 217) (s38447,get4 s38447 0) p38447).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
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
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 44] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 44] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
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
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6511 := (m.poolC false [24, 51] [63] 0 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6637 := (m.poolC false [40, 54] [15] 0 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6639 := (m.poolC false [40, 54] [63] 0 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h41 h50 h51 h57 h67 h74 h77 h82 h85 h101 h118 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have u13 := (R u77 Z618 77)
  have u18 := (R u82 Z883 82)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u82 (R u65 Z866 65) 82) 113)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s38447 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3660,(R Z7762 u118 118),(R u1 Z14 1)⟩,⟨(R u21 Z1162 21),Z5046,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1963,(R Z6104 u74 74),Z1963,Z1963⟩,⟨Z2754,(R Z7004 u118 118),Z2754,Z2754⟩⟩,⟨⟨Z310,Z3859,Z310,Z310⟩,⟨Z1383,Z5417,Z1383,Z1383⟩,⟨Z2179,Z6548,Z2179,Z2179⟩,⟨Z3042,Z7134,Z3042,Z3042⟩⟩,⟨⟨Z557,Z4271,Z557,Z557⟩,⟨(R u96 Z1557 96),Z5657,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u101 (R u77 Z2330 77) 101),(R Z6726 u118 118),(R u101 (R u77 Z2330 77) 101),(R u101 (R u77 Z2330 77) 101)⟩,⟨Z3228,Z7321,Z3228,Z3228⟩⟩,⟨⟨(R u82 Z927 82),Z4671,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R Z1787 u3 3),Z5833,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u112 Z2478 112),(R (R Z6865 u41 41) u119 119),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3430,(R Z7601 u119 119),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3741,(R Z7789 u118 118),(R (R Z163 u2 2) u3 3)⟩,⟨(R u32 Z1215 32),Z5192,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u101 Z2018 101),(R Z6172 u74 74),(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨Z2843,(R Z7029 u118 118),Z2843,Z2843⟩⟩,⟨⟨Z356,Z3881,Z356,Z356⟩,⟨Z1407,Z5498,Z1407,Z1407⟩,⟨Z2219,Z6580,Z2219,Z2219⟩,⟨Z3081,(R Z7158 u118 118),Z3081,Z3081⟩⟩,⟨⟨(R u77 Z645 77),Z4359,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨(R u96 Z1603 96),Z5702,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2361 48),(R Z6748 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7353,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z980,Z4733,Z980,Z980⟩,⟨Z1828,Z5867,Z1828,Z1828⟩,⟨(R u113 Z2515 113),Z6895,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3503,(R Z7628 u119 119),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3795,(R (R Z7828 u41 41) u119 119),(R Z191 u67 67)⟩,⟨Z1255,Z5312,Z1255,Z1255⟩,⟨(R u112 Z2067 112),(R Z6276 u118 118),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2937 113),Z7055,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z4039,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨(R u96 Z1446 96),Z5540,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2239,(R Z6644 u41 41),Z2239,Z2239⟩,⟨(R Z3126 u57 57),(R (R Z7220 u41 41) u74 74),(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨(R Z694 u13 13),Z4483,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u96 Z1650 96),Z5745,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2403 48),Z6777,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3333,(R Z7380 u41 41),Z3333,Z3333⟩⟩,⟨⟨(R u82 Z1019 82),Z4812,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1856,Z5996,Z1856,Z1856⟩,⟨Z2645,Z6926,Z2645,Z2645⟩,⟨Z3531,Z7704,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z288,Z3827,Z288,Z288⟩,⟨(R Z1329 u18 18),Z5372,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R Z2135 u97 97),Z6448,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z2996,(R Z7103 u119 119),Z2996,Z2996⟩⟩,⟨⟨Z519,Z4147,Z519,Z519⟩,⟨Z1505,Z5576,Z1505,Z1505⟩,⟨(R u112 Z2279 112),(R Z6692 u119 119),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3163,(R Z7255 u74 74),Z3163,Z3163⟩⟩,⟨⟨(R u77 Z766 77),Z4587,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R (R Z1737 u2 2) u50 50),Z5785,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u112 Z2435 112),Z6836,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3385,Z7582,Z3385,Z3385⟩⟩,⟨⟨(R u21 (R Z1067 u17 17) 21),Z4920,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),Z6058,(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨Z2677,Z6986,Z2677,Z2677⟩,⟨Z3620,(R Z7736 u118 118),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3679,Z7768,(R u65 Z62 65)⟩,⟨Z1180,Z5058,Z1180,Z1180⟩,⟨Z1994,Z6128,Z1994,Z1994⟩,⟨(R Z2759 u50 50),Z7008,(R Z2759 u50 50),(R Z2759 u50 50)⟩⟩,⟨⟨(R Z326 u3 3),Z3863,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1394,Z5429,Z1394,Z1394⟩,⟨(R Z2186 u74 74),(R Z6556 u119 119),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨Z3047,Z7139,Z3047,Z3047⟩⟩,⟨⟨(R Z563 u67 67),Z4295,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1561 96),Z5668,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u101 (R u77 Z2336 77) 101),Z6730,(R u101 (R u77 Z2336 77) 101),(R u101 (R u77 Z2336 77) 101)⟩,⟨Z3256,Z7326,Z3256,Z3256⟩⟩,⟨⟨(R u82 (R Z932 u81 81) 82),Z4687,(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨Z1796,Z5842,Z1796,Z1796⟩,⟨(R u112 Z2482 112),(R Z6869 u118 118),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3437,(R Z7612 u41 41),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z179,Z3760,(R Z7793 u119 119),Z179⟩,⟨(R u32 Z1221 32),Z5229,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2032 48),(R (R Z6208 u41 41) u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2887 u118 118) u119 119),(R Z7033 u119 119),(R (R Z2887 u118 118) u119 119),(R (R Z2887 u118 118) u119 119)⟩⟩,⟨⟨Z377,Z3987,Z377,Z377⟩,⟨Z1411,Z5508,Z1411,Z1411⟩,⟨Z2226,(R Z6588 u119 119),Z2226,Z2226⟩,⟨Z3092,Z7162,Z3092,Z3092⟩⟩,⟨⟨(R u77 Z651 77),Z4379,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨(R u96 Z1607 96),Z5712,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2375 112),(R (R Z6757 u41 41) u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3318,(R Z7358 u119 119),Z3318,Z3318⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z4746,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨Z1841,Z5871,Z1841,Z1841⟩,⟨(R u113 (R u82 Z2552 82) 113),Z6900,(R u113 (R u82 Z2552 82) 113),(R u113 (R u82 Z2552 82) 113)⟩,⟨Z3510,(R Z7690 u41 41),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3811,(R Z7832 u41 41),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1281,Z5334,Z1281,Z1281⟩,⟨(R u112 Z2074 112),Z6292,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2958,(R Z7061 u41 41),Z2958,Z2958⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z4067,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨(R u96 Z1456 96),Z5547,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2243 48),(R Z6652 u41 41),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3139,(R Z7238 u74 74),Z3139,Z3139⟩⟩,⟨⟨(R Z723 u74 74),Z4511,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1654 96),Z5750,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2407 48),Z6809,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3341,Z7386,Z3341,Z3341⟩⟩,⟨⟨(R u82 Z1028 82),Z4820,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1860,Z6006,Z1860,Z1860⟩,⟨(R (R Z2649 u50 50) u51 51),Z6931,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3557,(R Z7715 u41 41),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z292,Z3831,Z292,Z292⟩,⟨Z1337,Z5389,Z1337,Z1337⟩,⟨Z2154,Z6511,Z2154,Z2154⟩,⟨Z3005,Z7118,Z3005,Z3005⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4179,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1519,Z5581,Z1519,Z1519⟩,⟨(R u112 Z2286 112),Z6704,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3180,(R (R Z7260 u74 74) u118 118),Z3180,Z3180⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4611,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1753,Z5801,Z1753,Z1753⟩,⟨(R u48 Z2456 48),(R Z6841 u41 41),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3394,Z7587,Z3394,Z3394⟩⟩,⟨⟨(R u21 Z1104 21),Z4955,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1924,Z6078,Z1924,Z1924⟩,⟨Z2681,Z6990,Z2681,Z2681⟩,⟨Z3641,Z7740,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3708,(R Z7779 u41 41),(R u65 Z68 65)⟩,⟨(R (R Z1197 u85 85) u119 119),Z5106,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R Z1999 u37 37),Z6148,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2796,(R Z7019 u41 41),Z2796,Z2796⟩⟩,⟨⟨Z346,Z3870,Z346,Z346⟩,⟨Z1399,Z5459,Z1399,Z1399⟩,⟨Z2198,Z6566,Z2198,Z2198⟩,⟨Z3051,Z7143,Z3051,Z3051⟩⟩,⟨⟨Z588,Z4311,Z588,Z588⟩,⟨(R u32 Z1579 32),Z5681,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u101 (R u77 Z2341 77) 101),Z6737,(R u101 (R u77 Z2341 77) 101),(R u101 (R u77 Z2341 77) 101)⟩,⟨(R Z3261 u119 119),Z7330,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z941,Z4703,Z941,Z941⟩,⟨(R Z1812 u97 97),Z5857,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u112 Z2487 112),(R Z6878 u119 119),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3454,(R Z7616 u41 41),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z183,Z3765,(R Z7820 u41 41),Z183⟩,⟨(R u96 Z1236 96),Z5254,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2045 48),(R (R Z6220 u74 74) u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u113 Z2921 113),(R Z7042 u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z383,Z4007,Z383,Z383⟩,⟨(R u32 Z1420 32),Z5526,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2230,(R Z6630 u41 41),Z2230,Z2230⟩,⟨Z3101,(R Z7167 u119 119),Z3101,Z3101⟩⟩,⟨⟨(R u77 Z660 77),Z4395,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u32 Z1642 32),Z5724,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2385 112),Z6766,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3322,(R Z7363 u41 41),Z3322,Z3322⟩⟩,⟨⟨Z998,Z4762,Z998,Z998⟩,⟨Z1846,(R Z5938 u119 119),Z1846,Z1846⟩,⟨(R u113 Z2603 113),(R (R Z6910 u41 41) u74 74),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3517,Z7694,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z263,Z3817,(R Z7837 u119 119),Z263⟩,⟨(R Z1302 u81 81),Z5338,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2116,(R Z6422 u41 41),Z2116,Z2116⟩,⟨(R (R Z2970 u50 50) u57 57),Z7066,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z475,Z4099,Z475,Z475⟩,⟨(R u21 Z1475 21),Z5558,(R u21 Z1475 21),(R u21 Z1475 21)⟩,⟨(R u48 Z2254 48),Z6664,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3147,(R (R Z7243 u74 74) u118 118),Z3147,Z3147⟩⟩,⟨⟨(R Z745 u13 13),Z4539,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨(R u96 Z1658 96),Z5764,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2411 48),Z6816,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3355,(R Z7391 u118 118),Z3355,Z3355⟩⟩,⟨⟨Z1040,Z4860,Z1040,Z1040⟩,⟨Z1868,(R Z6014 u119 119),Z1868,Z1868⟩,⟨Z2664,(R Z6964 u41 41),Z2664,Z2664⟩,⟨Z3564,Z7721,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3848,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u82 Z1348 82),Z5407,(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R Z2159 u41 41),Z6524,(R Z2159 u41 41),(R Z2159 u41 41)⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7124 u119 119),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z541,Z4223,Z541,Z541⟩,⟨(R u32 Z1533 32),Z5586,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R (R (R Z2317 u13 13) u37 37) u41 41),(R Z6714 u74 74),(R (R (R Z2317 u13 13) u37 37) u41 41),(R (R (R Z2317 u13 13) u37 37) u41 41)⟩,⟨(R Z3205 u118 118),(R (R (R Z7274 u41 41) u74 74) u119 119),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4627,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1759 u97 97),Z5816,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u48 Z2465 48),Z6846,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3412,(R Z7592 u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u82 Z1138 82),Z4979,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R Z1946 u37 37),(R Z6086 u119 119),(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨(R u49 Z2692 49),Z6995,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3647,(R Z7751 u41 41),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3719,(R Z7783 u119 119),Z159⟩,⟨Z1201,Z5164,Z1201,Z1201⟩,⟨(R u101 Z2007 101),(R Z6156 u119 119),(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨(R Z2810 u51 51),Z7024,(R Z2810 u51 51),(R Z2810 u51 51)⟩⟩,⟨⟨(R Z351 u67 67),Z3874,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1403,Z5479,Z1403,Z1403⟩,⟨(R Z2211 u41 41),(R Z6574 u41 41),(R Z2211 u41 41),(R Z2211 u41 41)⟩,⟨Z3075,(R (R Z7154 u41 41) u119 119),Z3075,Z3075⟩⟩,⟨⟨(R Z613 u74 74),Z4335,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1599 96),Z5693,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2351 48),Z6742,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7346 u41 41),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4719,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1817 u67 67) u97 97),Z5862,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R u113 Z2507 113),Z6890,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3467,(R (R Z7623 u118 118) u119 119),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z187,Z3773,(R (R Z7824 u41 41) u118 118),Z187⟩,⟨(R u96 Z1244 96),Z5277,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2058 112),Z6244,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2930 113),(R Z7047 u74 74),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z401,Z4023,Z401,Z401⟩,⟨(R u32 Z1432 32),Z5534,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2235,(R (R Z6637 u41 41) u119 119),Z2235,Z2235⟩,⟨Z3108,Z7172,Z3108,Z3108⟩⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z4411,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨(R u96 Z1646 96),Z5730,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2389 112),(R Z6772 u41 41),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3326,Z7369,Z3326,Z3326⟩⟩,⟨⟨(R Z1015 u18 18),Z4775,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨Z1851,(R Z5964 u74 74),Z1851,Z1851⟩,⟨(R u113 Z2616 113),Z6921,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3524,Z7699,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3823,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1307,Z5360,Z1307,Z1307⟩,⟨(R Z2130 u97 97),(R Z6434 u119 119),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2991,Z7098,Z2991,Z2991⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4115,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u77 Z1498 77),Z5564,(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨(R u112 Z2269 112),(R (R Z6676 u118 118) u119 119),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3155,(R (R Z7250 u41 41) u74 74),Z3155,Z3155⟩⟩,⟨⟨Z749,Z4571,Z749,Z749⟩,⟨Z1723,Z5778,Z1723,Z1723⟩,⟨(R u112 Z2431 112),(R Z6832 u41 41),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3375,Z7397,Z3375,Z3375⟩⟩,⟨⟨(R u21 Z1058 21),Z4900,(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨(R u101 Z1900 101),Z6030,(R u101 Z1900 101),(R u101 Z1900 101)⟩,⟨Z2673,Z6970,Z2673,Z2673⟩,⟨Z3615,(R Z7728 u119 119),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z300,Z3854,Z300,Z300⟩,⟨Z1374,Z5412,Z1374,Z1374⟩,⟨Z2167,(R Z6541 u41 41),Z2167,Z2167⟩,⟨Z3031,(R Z7130 u41 41),Z3031,Z3031⟩⟩,⟨⟨Z548,Z4243,Z548,Z548⟩,⟨(R u96 Z1547 96),Z5624,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u101 Z2326 101),Z6721,(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨(R Z3210 u118 118),(R Z7282 u74 74),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u82 Z922 82),Z4643,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R Z1763 u97 97),Z5827,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u112 Z2474 112),(R Z6852 u119 119),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3422,Z7596,Z3422,Z3422⟩⟩,⟨⟨(R u21 Z1151 21),Z5017,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1954 101),Z6096,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨Z2736,Z6999,Z2736,Z2736⟩,⟨Z3653,Z7757,Z3653,Z3653⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3672,(R Z7763 u119 119),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R u21 Z1164 21),Z5053,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1968,Z6106,Z1968,Z1968⟩,⟨(R Z2755 u50 50),(R Z7005 u119 119),(R Z2755 u50 50),(R Z2755 u50 50)⟩⟩,⟨⟨Z320,Z3860,Z320,Z320⟩,⟨Z1388,Z5422,Z1388,Z1388⟩,⟨Z2183,(R Z6550 u118 118),Z2183,Z2183⟩,⟨Z3044,Z7135,Z3044,Z3044⟩⟩,⟨⟨(R Z559 u67 67),Z4275,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1558 96),Z5659,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u101 Z2332 101),(R Z6727 u119 119),(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨Z3229,Z7322,Z3229,Z3229⟩⟩,⟨⟨(R u82 Z928 82),Z4675,(R u82 Z928 82),(R u82 Z928 82)⟩,⟨(R (R Z1788 u3 3) u51 51),Z5834,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u112 Z2479 112),(R Z6866 u41 41),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3433,Z7602,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3756,(R Z7790 u118 118),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1216 32),Z5211,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2021,(R Z6184 u74 74),Z2021,Z2021⟩,⟨Z2853,(R Z7030 u118 118),Z2853,Z2853⟩⟩,⟨⟨Z357,Z3975,Z357,Z357⟩,⟨Z1408,Z5501,Z1408,Z1408⟩,⟨Z2223,(R Z6582 u118 118),Z2223,Z2223⟩,⟨Z3082,(R Z7159 u119 119),Z3082,Z3082⟩⟩,⟨⟨(R u77 Z647 77),Z4363,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u96 Z1604 96),Z5704,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2362 48),(R Z6753 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7355 u41 41),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z4736,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1832,Z5868,Z1832,Z1832⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z6897 u119 119),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3505,(R Z7629 u119 119),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3799,(R (R Z7829 u41 41) u119 119),(R Z192 u67 67)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5329,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2070 112),(R Z6280 u119 119),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2939 113),Z7057,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4043,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 Z1450 96),Z5541,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2240,(R Z6646 u41 41),Z2240,Z2240⟩,⟨(R Z3127 u57 57),(R (R Z7222 u74 74) u118 118),(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨(R Z695 u13 13),Z4499,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u96 Z1651 96),Z5746,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2404 48),Z6778,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3335,(R Z7381 u41 41),Z3335,Z3335⟩⟩,⟨⟨Z1021,Z4816,Z1021,Z1021⟩,⟨Z1857,(R Z6002 u41 41),Z1857,Z1857⟩,⟨Z2646,(R Z6927 u118 118),Z2646,Z2646⟩,⟨Z3533,(R Z7712 u41 41),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z289,Z3828,Z289,Z289⟩,⟨Z1330,Z5376,Z1330,Z1330⟩,⟨Z2136,Z6496,Z2136,Z2136⟩,⟨Z2997,Z7104,Z2997,Z2997⟩⟩,⟨⟨Z522,Z4155,Z522,Z522⟩,⟨(R u77 Z1508 77),Z5577,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u112 Z2280 112),(R Z6696 u119 119),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3166,(R Z7256 u74 74),Z3166,Z3166⟩⟩,⟨⟨Z775,Z4591,Z775,Z775⟩,⟨Z1749,Z5786,Z1749,Z1749⟩,⟨(R u112 Z2436 112),Z6837,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3388,(R Z7584 u119 119),Z3388,Z3388⟩⟩,⟨⟨(R u21 (R Z1068 u17 17) 21),Z4924,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨(R u101 (R (R Z1920 u69 69) u97 97) 101),Z6066,(R u101 (R (R Z1920 u69 69) u97 97) 101),(R u101 (R (R Z1920 u69 69) u97 97) 101)⟩,⟨Z2678,(R Z6987 u118 118),Z2678,Z2678⟩,⟨Z3632,(R Z7737 u119 119),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3680,(R Z7776 u41 41),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1191,Z5064,Z1191,Z1191⟩,⟨Z1995,(R Z6142 u41 41),Z1995,Z1995⟩,⟨Z2789,(R Z7016 u41 41),Z2789,Z2789⟩⟩,⟨⟨Z334,Z3866,Z334,Z334⟩,⟨Z1395,Z5430,Z1395,Z1395⟩,⟨(R Z2187 u74 74),Z6560,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3048,(R Z7140 u118 118),Z3048,Z3048⟩⟩,⟨⟨(R Z564 u67 67),Z4299,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1575 32),Z5669,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u101 Z2338 101),(R Z6731 u74 74),(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨(R Z3258 u119 119),(R Z7327 u118 118),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R u82 (R Z933 u81 81) 82),Z4691,(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨Z1797,Z5848,Z1797,Z1797⟩,⟨(R u112 Z2483 112),(R (R Z6874 u118 118) u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3439,(R (R Z7613 u41 41) u118 118),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z180,Z3761,Z7796,Z180⟩,⟨(R u96 Z1229 96),Z5234,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2038 48),(R Z6212 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2888 u118 118) u119 119),Z7036,(R (R Z2888 u118 118) u119 119),(R (R Z2888 u118 118) u119 119)⟩⟩,⟨⟨Z378,Z3991,Z378,Z378⟩,⟨Z1412,Z5513,Z1412,Z1412⟩,⟨Z2227,Z6592,Z2227,Z2227⟩,⟨Z3093,(R (R Z7163 u118 118) u119 119),Z3093,Z3093⟩⟩,⟨⟨(R u77 Z654 77),Z4383,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u96 Z1608 96),Z5715,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2376 112),(R Z6758 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3319,Z7359,Z3319,Z3319⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z4751,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨Z1843,Z5872,Z1843,Z1843⟩,⟨(R u113 Z2556 113),(R Z6906 u74 74),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3512,Z7691,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z247,Z3813,(R (R Z7833 u118 118) u119 119),Z247⟩,⟨Z1283,Z5335,Z1283,Z1283⟩,⟨(R u112 Z2076 112),Z6408,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2959,Z7062,Z2959,Z2959⟩⟩,⟨⟨(R u65 Z452 65),Z4075,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 Z1457 96),Z5548,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2248 48),(R Z6654 u118 118),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3141,(R Z7239 u74 74),Z3141,Z3141⟩⟩,⟨⟨Z724,Z4519,Z724,Z724⟩,⟨(R u96 Z1655 96),Z5751,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2408 48),(R Z6811 u41 41),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3351,Z7387,Z3351,Z3351⟩⟩,⟨⟨(R u82 Z1029 82),Z4824,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1865,Z6008,Z1865,Z1865⟩,⟨(R (R Z2650 u50 50) u51 51),Z6960,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3559,(R Z7716 u41 41),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z293,Z3832,Z293,Z293⟩,⟨(R u82 Z1338 82),Z5391,(R u82 Z1338 82),(R u82 Z1338 82)⟩,⟨Z2155,Z6512,Z2155,Z2155⟩,⟨Z3006,Z7119,Z3006,Z3006⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4187,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u32 Z1522 32),Z5582,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2287 112),Z6708,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3181,(R (R Z7261 u74 74) u119 119),Z3181,Z3181⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4615,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1755,Z5810,Z1755,Z1755⟩,⟨(R u48 Z2457 48),Z6842,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3395,Z7588,Z3395,Z3395⟩⟩,⟨⟨(R u21 Z1105 21),Z4957,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1941,Z6080,Z1941,Z1941⟩,⟨(R u49 Z2682 49),Z6991,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3642,(R Z7748 u41 41),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3710,(R Z7780 u41 41),(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R Z1198 u85 85) u119 119),Z5107,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R Z2001 u37 37),(R Z6150 u118 118),(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨Z2797,(R Z7020 u41 41),Z2797,Z2797⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z3871,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1400,Z5462,Z1400,Z1400⟩,⟨Z2208,Z6567,Z2208,Z2208⟩,⟨Z3052,Z7144,Z3052,Z3052⟩⟩,⟨⟨Z590,Z4315,Z590,Z590⟩,⟨(R u32 Z1580 32),Z5684,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2348,Z6738,Z2348,Z2348⟩,⟨(R Z3262 u119 119),Z7331,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4707,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5858,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u49 Z2500 49),(R Z6880 u119 119),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3456,(R Z7617 u41 41),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z184,Z3767,(R Z7821 u41 41),Z184⟩,⟨(R u96 Z1238 96),Z5257,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2047 48),(R Z6224 u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2924 113),(R Z7043 u74 74),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z389,Z4011,Z389,Z389⟩,⟨(R u32 Z1425 32),Z5528,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2231,(R Z6632 u41 41),Z2231,Z2231⟩,⟨Z3103,(R Z7168 u119 119),Z3103,Z3103⟩⟩,⟨⟨(R u77 Z663 77),Z4399,(R u77 Z663 77),(R u77 Z663 77)⟩,⟨(R u96 Z1643 96),Z5726,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2386 112),Z6768,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3323,Z7364,Z3323,Z3323⟩⟩,⟨⟨Z999,Z4767,Z999,Z999⟩,⟨Z1847,Z5956,Z1847,Z1847⟩,⟨(R u113 Z2604 113),(R (R Z6913 u74 74) u119 119),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3519,Z7695,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z267,Z3818,(R Z7839 u119 119),Z267⟩,⟨(R Z1304 u81 81),Z5339,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2119,(R Z6424 u41 41),Z2119,Z2119⟩,⟨(R (R Z2971 u50 50) u57 57),Z7067,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z478,Z4103,Z478,Z478⟩,⟨Z1479,Z5560,Z1479,Z1479⟩,⟨(R u48 Z2255 48),Z6668,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3152,(R (R Z7244 u74 74) u119 119),Z3152,Z3152⟩⟩,⟨⟨(R Z746 u13 13),Z4547,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5767,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2428 112),Z6817,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3357,(R Z7392 u119 119),Z3357,Z3357⟩⟩,⟨⟨(R u21 Z1050 21),Z4868,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z1869,(R Z6016 u119 119),Z1869,Z1869⟩,⟨Z2668,(R Z6966 u118 118),Z2668,Z2668⟩,⟨Z3566,(R (R Z7723 u118 118) u119 119),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3849,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u82 Z1351 82),Z5409,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2162,Z6528,Z2162,Z2162⟩,⟨(R (R Z3021 u51 51) u57 57),Z7125,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z542,Z4227,Z542,Z542⟩,⟨(R u32 Z1534 32),Z5592,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R (R Z2318 u13 13) u41 41),Z6715,(R (R Z2318 u13 13) u41 41),(R (R Z2318 u13 13) u41 41)⟩,⟨(R Z3206 u118 118),(R (R Z7276 u41 41) u74 74),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4631,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1760 u97 97),Z5824,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u48 Z2471 48),Z6847,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3417,(R Z7593 u119 119),Z3417,Z3417⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z4985,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R Z1948 u37 37),(R Z6088 u119 119),(R Z1948 u37 37),(R Z1948 u37 37)⟩,⟨(R u49 (R u21 Z2694 21) 49),(R Z6996 u118 118),(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩,⟨Z3649,(R Z7752 u41 41),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3724,Z7786,Z160⟩,⟨(R u32 Z1203 32),Z5182,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2010,Z6160,Z2010,Z2010⟩,⟨(R Z2813 u51 51),Z7025,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3875,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1404,Z5480,Z1404,Z1404⟩,⟨(R Z2212 u41 41),(R Z6575 u41 41),(R Z2212 u41 41),(R Z2212 u41 41)⟩,⟨Z3077,(R Z7155 u41 41),Z3077,Z3077⟩⟩,⟨⟨(R Z614 u74 74),Z4339,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1600 96),Z5694,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2352 48),Z6745,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7347,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z967,Z4723,Z967,Z967⟩,⟨Z1818,Z5864,Z1818,Z1818⟩,⟨(R u113 Z2508 113),Z6891,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3498,(R Z7624 u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3774,(R (R Z7825 u41 41) u118 118),(R Z188 u67 67)⟩,⟨(R u96 Z1245 96),Z5284,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2061 112),(R Z6266 u41 41),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2933 113),(R (R Z7049 u74 74) u119 119),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z403,Z4027,Z403,Z403⟩,⟨(R u96 Z1440 96),Z5537,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2236,(R (R Z6638 u41 41) u119 119),Z2236,Z2236⟩,⟨Z3109,(R Z7178 u74 74),Z3109,Z3109⟩⟩,⟨⟨(R u77 (R Z669 u69 69) 77),Z4415,(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨(R u96 Z1647 96),Z5731,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2390 112),Z6773,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3327,(R Z7377 u41 41),Z3327,Z3327⟩⟩,⟨⟨(R u82 Z1016 82),Z4799,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1852,Z5980,Z1852,Z1852⟩,⟨(R u113 Z2617 113),Z6922,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3525,(R Z7700 u118 118),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z284,Z3824,Z284,Z284⟩,⟨Z1311,Z5362,Z1311,Z1311⟩,⟨(R Z2131 u97 97),(R Z6436 u119 119),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2993,(R Z7100 u41 41),Z2993,Z2993⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4119,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1499,Z5565,Z1499,Z1499⟩,⟨(R u112 Z2273 112),(R Z6680 u118 118),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3156,(R Z7251 u74 74),Z3156,Z3156⟩⟩,⟨⟨(R u77 Z761 77),Z4575,(R u77 Z761 77),(R u77 Z761 77)⟩,⟨(R Z1734 u2 2),Z5780,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u112 Z2432 112),Z6833,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3378,Z7578,Z3378,Z3378⟩⟩,⟨⟨(R u21 Z1062 21),Z4903,(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨(R u101 Z1905 101),(R Z6034 u74 74),(R u101 Z1905 101),(R u101 Z1905 101)⟩,⟨Z2674,Z6982,Z2674,Z2674⟩,⟨Z3616,(R Z7729 u119 119),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z303,Z3855,Z303,Z303⟩,⟨Z1375,Z5414,Z1375,Z1375⟩,⟨Z2168,(R Z6542 u41 41),Z2168,Z2168⟩,⟨Z3035,Z7131,Z3035,Z3035⟩⟩,⟨⟨Z550,Z4251,Z550,Z550⟩,⟨(R u96 Z1548 96),Z5649,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2327,Z6722,Z2327,Z2327⟩,⟨Z3211,(R (R (R Z7283 u74 74) u118 118) u119 119),Z3211,Z3211⟩⟩,⟨⟨(R u82 Z923 82),Z4647,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨Z1765,Z5830,Z1765,Z1765⟩,⟨(R u112 Z2475 112),Z6853,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3424,(R Z7598 u41 41),Z3424,Z3424⟩⟩,⟨⟨(R u21 Z1159 21),Z5028,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u101 Z1955 101),Z6098,(R u101 Z1955 101),(R u101 Z1955 101)⟩,⟨Z2748,Z7000,Z2748,Z2748⟩,⟨Z3654,Z7758,Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3675,(R Z7764 u119 119),(R u65 Z21 65)⟩,⟨Z1167,Z5055,Z1167,Z1167⟩,⟨(R Z1976 u118 118),Z6118,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R Z2756 u50 50),Z7006,(R Z2756 u50 50),(R Z2756 u50 50)⟩⟩,⟨⟨(R Z322 u3 3),Z3861,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1389,Z5423,Z1389,Z1389⟩,⟨(R Z2184 u74 74),(R Z6552 u118 118),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3045,Z7136,Z3045,Z3045⟩⟩,⟨⟨(R Z560 u67 67),Z4279,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1559 96),Z5661,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2333,Z6728,Z2333,Z2333⟩,⟨Z3250,Z7323,Z3250,Z3250⟩⟩,⟨⟨(R u82 (R Z930 u81 81) 82),Z4679,(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨(R (R Z1789 u3 3) u51 51),Z5836,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u112 Z2480 112),(R Z6867 u41 41),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3434,Z7603,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3758,(R Z7791 u119 119),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1218 32),Z5213,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2028 u119 119),(R Z6200 u74 74),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2865,(R Z7031 u119 119),Z2865,Z2865⟩⟩,⟨⟨Z359,Z3979,Z359,Z359⟩,⟨Z1409,Z5505,Z1409,Z1409⟩,⟨Z2224,(R Z6584 u118 118),Z2224,Z2224⟩,⟨Z3086,Z7160,Z3086,Z3086⟩⟩,⟨⟨(R u77 Z648 77),Z4367,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u96 Z1605 96),Z5706,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2363 48),(R Z6754 u74 74),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7356,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z984 u81 81),Z4740,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1834,Z5869,Z1834,Z1834⟩,⟨(R u113 Z2550 113),Z6898,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3506,Z7631,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3800,(R Z7830 u41 41),(R u1 Z195 1)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5330,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2071 112),Z6284,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2942,Z7058,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z447 65),Z4047,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u96 Z1451 96),Z5543,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2241,(R Z6648 u41 41),Z2241,Z2241⟩,⟨(R Z3130 u57 57),(R Z7224 u74 74),(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z697,Z4503,Z697,Z697⟩,⟨(R u96 Z1652 96),Z5748,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2405 48),Z6807,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3337,(R Z7382 u41 41),Z3337,Z3337⟩⟩,⟨⟨Z1025,Z4817,Z1025,Z1025⟩,⟨Z1858,(R Z6003 u41 41),Z1858,Z1858⟩,⟨Z2647,(R Z6928 u119 119),Z2647,Z2647⟩,⟨Z3553,(R (R Z7713 u41 41) u118 118),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z290,Z3829,Z290,Z290⟩,⟨(R Z1333 u18 18),Z5377,(R Z1333 u18 18),(R Z1333 u18 18)⟩,⟨Z2151,(R Z6506 u41 41),Z2151,Z2151⟩,⟨Z2998,Z7105,Z2998,Z2998⟩⟩,⟨⟨Z531,Z4167,Z531,Z531⟩,⟨(R u77 Z1511 77),Z5579,(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨(R u112 Z2281 112),(R Z6698 u119 119),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3167,(R (R Z7258 u41 41) u74 74),Z3167,Z3167⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4603,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1750,Z5787,Z1750,Z1750⟩,⟨(R u112 Z2437 112),Z6838,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3392,Z7585,Z3392,Z3392⟩⟩,⟨⟨Z1095,Z4933,Z1095,Z1095⟩,⟨(R u101 (R (R Z1922 u69 69) u97 97) 101),(R Z6074 u41 41),(R u101 (R (R Z1922 u69 69) u97 97) 101),(R u101 (R (R Z1922 u69 69) u97 97) 101)⟩,⟨Z2679,(R Z6988 u119 119),Z2679,Z2679⟩,⟨Z3635,Z7738,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3684,(R (R Z7777 u41 41) u118 118),(R u65 Z65 65)⟩,⟨(R Z1195 u85 85),Z5065,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z1996,(R Z6144 u41 41),Z1996,Z1996⟩,⟨Z2790,(R (R Z7017 u41 41) u118 118),Z2790,Z2790⟩⟩,⟨⟨Z335,Z3868,Z335,Z335⟩,⟨Z1397,Z5453,Z1397,Z1397⟩,⟨(R Z2188 u74 74),Z6564,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3049,(R Z7141 u119 119),Z3049,Z3049⟩⟩,⟨⟨Z565,Z4303,Z565,Z565⟩,⟨(R u32 Z1577 32),Z5671,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u101 (R u77 Z2339 77) 101),Z6732,(R u101 (R u77 Z2339 77) 101),(R u101 (R u77 Z2339 77) 101)⟩,⟨(R Z3259 u119 119),(R Z7328 u119 119),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R u82 (R Z934 u81 81) 82),Z4695,(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨Z1799,Z5849,Z1799,Z1799⟩,⟨(R u112 Z2484 112),(R Z6875 u118 118),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3451,(R (R Z7614 u41 41) u119 119),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z181,Z3763,(R (R Z7818 u41 41) u118 118),Z181⟩,⟨(R u96 Z1232 96),Z5235,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2039 48),(R (R Z6216 u74 74) u118 118),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2890 u118 118) u119 119),(R Z7037 u74 74),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩⟩,⟨⟨Z379,Z3995,Z379,Z379⟩,⟨(R u32 Z1414 32),Z5521,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2228,Z6596,Z2228,Z2228⟩,⟨Z3099,(R Z7164 u118 118),Z3099,Z3099⟩⟩,⟨⟨(R u77 Z656 77),Z4387,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨(R u32 Z1629 32),Z5721,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2377 112),(R (R Z6759 u74 74) u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3320,Z7360,Z3320,Z3320⟩⟩,⟨⟨Z989,Z4754,Z989,Z989⟩,⟨Z1844,Z5930,Z1844,Z1844⟩,⟨(R u113 (R u82 Z2557 82) 113),(R Z6907 u74 74),(R u113 (R u82 Z2557 82) 113),(R u113 (R u82 Z2557 82) 113)⟩,⟨Z3514,(R Z7692 u118 118),Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z261,Z3814,(R Z7835 u118 118),Z261⟩,⟨Z1287,Z5336,Z1287,Z1287⟩,⟨Z2110,Z6412,Z2110,Z2110⟩,⟨Z2962,(R Z7064 u119 119),Z2962,Z2962⟩⟩,⟨⟨Z471,Z4091,Z471,Z471⟩,⟨(R u96 Z1458 96),Z5550,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2249 48),(R Z6656 u118 118),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3144,(R (R Z7241 u41 41) u74 74),Z3144,Z3144⟩⟩,⟨⟨Z741,Z4523,Z741,Z741⟩,⟨(R u96 Z1656 96),Z5752,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2409 48),(R Z6813 u118 118),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3352,(R (R Z7388 u118 118) u119 119),Z3352,Z3352⟩⟩,⟨⟨(R u82 Z1030 82),Z4825,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨Z1866,(R Z6010 u118 118),Z1866,Z1866⟩,⟨(R (R Z2651 u50 50) u51 51),Z6961,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3560,(R Z7717 u41 41),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3842,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1340,Z5404,Z1340,Z1340⟩,⟨Z2156,(R Z6516 u118 118),Z2156,Z2156⟩,⟨Z3009,(R Z7121 u41 41),Z3009,Z3009⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4195,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u32 Z1531 32),Z5583,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2295,Z6712,Z2295,Z2295⟩,⟨Z3184,(R (R Z7272 u41 41) u74 74),Z3184,Z3184⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4619,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1756,Z5813,Z1756,Z1756⟩,⟨(R u48 Z2458 48),(R Z6843 u118 118),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3397,(R Z7590 u41 41),Z3397,Z3397⟩⟩,⟨⟨(R Z1121 u18 18),Z4965,(R Z1121 u18 18),(R Z1121 u18 18)⟩,⟨Z1943,(R Z6082 u118 118),Z1943,Z1943⟩,⟨(R u49 Z2686 49),Z6992,(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3644,(R (R Z7749 u41 41) u118 118),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3712,(R Z7781 u41 41),Z141⟩,⟨(R Z1199 u119 119),Z5113,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2002,(R Z6152 u118 118),Z2002,Z2002⟩,⟨Z2807,(R Z7021 u41 41),Z2807,Z2807⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z3872,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1401,Z5463,Z1401,Z1401⟩,⟨Z2209,Z6568,Z2209,Z2209⟩,⟨Z3054,(R Z7152 u41 41),Z3054,Z3054⟩⟩,⟨⟨Z591,Z4327,Z591,Z591⟩,⟨(R u32 Z1581 32),Z5686,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2349 48),Z6739,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3264,Z7343,Z3264,Z3264⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4711,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1814 u67 67) u97 97),Z5859,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R Z6884 u74 74),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,⟨Z3460,(R Z7619 u119 119),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z185,Z3769,(R Z7822 u41 41),Z185⟩,⟨(R u96 Z1241 96),Z5264,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2048 48),(R Z6228 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2927 113),(R Z7044 u74 74),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z392,Z4015,Z392,Z392⟩,⟨(R u32 Z1426 32),Z5529,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2232,(R (R Z6634 u41 41) u118 118),Z2232,Z2232⟩,⟨Z3104,Z7170,Z3104,Z3104⟩⟩,⟨⟨(R u77 (R Z665 u69 69) 77),Z4403,(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨(R u96 Z1644 96),Z5727,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2387 112),Z6769,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3324,(R Z7365 u118 118),Z3324,Z3324⟩⟩,⟨⟨(R Z1010 u18 18),Z4769,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z1848,Z5958,Z1848,Z1848⟩,⟨(R u113 Z2605 113),(R Z6916 u74 74),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3521,Z7696,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z268 u2 2),Z3820,(R (R Z7845 u118 118) u119 119),(R Z268 u2 2)⟩,⟨(R Z1305 u81 81),Z5353,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z2122,Z6428,Z2122,Z2122⟩,⟨Z2987,Z7096,Z2987,Z2987⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4107,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨(R u21 Z1481 21),Z5562,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u48 Z2259 48),Z6672,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3153,(R Z7247 u74 74),Z3153,Z3153⟩⟩,⟨⟨(R Z747 u13 13),Z4551,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5775,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2429 112),Z6829,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3359,(R Z7393 u119 119),Z3359,Z3359⟩⟩,⟨⟨(R u21 Z1056 21),Z4870,(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨Z1870,Z6020,Z1870,Z1870⟩,⟨Z2670,Z6968,Z2670,Z2670⟩,⟨Z3579,(R Z7724 u118 118),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3852,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1356 u74 74),Z5410,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2164,Z6532,Z2164,Z2164⟩,⟨(R (R Z3023 u51 51) u57 57),Z7126,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z544,Z4231,Z544,Z544⟩,⟨(R u32 Z1535 32),Z5597,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R (R Z2319 u13 13) u37 37),Z6718,(R (R Z2319 u13 13) u37 37),(R (R Z2319 u13 13) u37 37)⟩,⟨Z3207,(R (R Z7277 u41 41) u74 74),Z3207,Z3207⟩⟩,⟨⟨(R u82 Z920 82),Z4635,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R Z1761 u97 97),Z5825,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u112 Z2472 112),(R Z6849 u41 41),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3418,Z7594,Z3418,Z3418⟩⟩,⟨⟨Z1148,Z4998,Z1148,Z1148⟩,⟨Z1950,Z6090,Z1950,Z1950⟩,⟨(R u49 (R u21 Z2699 21) 49),(R Z6997 u119 119),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,⟨Z3651,(R Z7753 u41 41),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3733,(R (R Z7787 u118 118) u119 119),Z161⟩,⟨(R u32 Z1209 32),Z5189,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u101 Z2014 101),Z6164,(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨Z2840,Z7026,Z2840,Z2840⟩⟩,⟨⟨Z353,Z3877,Z353,Z353⟩,⟨Z1405,Z5484,Z1405,Z1405⟩,⟨Z2217,(R Z6576 u41 41),Z2217,Z2217⟩,⟨Z3078,(R Z7156 u41 41),Z3078,Z3078⟩⟩,⟨⟨Z616,Z4351,Z616,Z616⟩,⟨(R u96 Z1601 96),Z5696,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2359 48),Z6746,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7348 u118 118),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z969,Z4727,Z969,Z969⟩,⟨Z1821,Z5865,Z1821,Z1821⟩,⟨(R u113 Z2511 113),Z6892,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3500,(R Z7625 u118 118),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3793,(R (R Z7826 u41 41) u118 118),(R Z189 u67 67)⟩,⟨(R u96 Z1247 96),Z5299,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2064 112),(R Z6268 u41 41),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2934 113),(R Z7050 u74 74),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z404,Z4031,Z404,Z404⟩,⟨(R u96 Z1444 96),Z5538,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2237,(R (R Z6639 u41 41) u119 119),Z2237,Z2237⟩,⟨Z3115,(R (R Z7181 u41 41) u74 74),Z3115,Z3115⟩⟩,⟨⟨(R u77 (R Z670 u69 69) 77),Z4419,(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨(R u96 Z1648 96),Z5743,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2401,(R Z6775 u119 119),Z2401,Z2401⟩,⟨Z3328,(R (R Z7378 u41 41) u118 118),Z3328,Z3328⟩⟩,⟨⟨(R u82 Z1017 82),Z4805,(R u82 Z1017 82),(R u82 Z1017 82)⟩,⟨Z1853,Z5992,Z1853,Z1853⟩,⟨(R Z2626 u119 119),Z6923,(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3527,(R Z7701 u119 119),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z286,Z3825,Z286,Z286⟩,⟨Z1314,Z5368,Z1314,Z1314⟩,⟨(R Z2133 u97 97),Z6440,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2994,Z7101,Z2994,Z2994⟩⟩,⟨⟨Z512,Z4131,Z512,Z512⟩,⟨(R u77 Z1502 77),Z5573,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u112 Z2274 112),(R Z6684 u118 118),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3157,(R (R Z7252 u74 74) u118 118),Z3157,Z3157⟩⟩,⟨⟨(R u77 Z764 77),Z4579,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨(R (R Z1735 u2 2) u50 50),Z5781,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u112 Z2433 112),(R Z6834 u118 118),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3382,Z7579,Z3382,Z3382⟩⟩,⟨⟨(R u21 (R Z1064 u17 17) 21),Z4906,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨(R u101 Z1911 101),(R Z6036 u74 74),(R u101 Z1911 101),(R u101 Z1911 101)⟩,⟨Z2675,Z6983,Z2675,Z2675⟩,⟨Z3617,(R Z7734 u41 41),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z308,Z3856,Z308,Z308⟩,⟨Z1376,Z5415,Z1376,Z1376⟩,⟨Z2170,(R Z6543 u41 41),Z2170,Z2170⟩,⟨Z3038,(R Z7132 u118 118),Z3038,Z3038⟩⟩,⟨⟨Z551,Z4255,Z551,Z551⟩,⟨(R u96 Z1549 96),Z5652,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u77 Z2328 77),(R Z6724 u41 41),(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3222,(R (R Z7287 u74 74) u119 119),Z3222,Z3222⟩⟩,⟨⟨(R u82 Z924 82),Z4659,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1770,Z5831,Z1770,Z1770⟩,⟨(R u112 Z2476 112),(R Z6863 u41 41),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3427,Z7599,Z3427,Z3427⟩⟩,⟨⟨(R u21 Z1160 21),Z5035,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u101 Z1957 101),Z6100,(R u101 Z1957 101),(R u101 Z1957 101)⟩,⟨Z2749,(R Z7002 u41 41),Z2749,Z2749⟩,⟨Z3656,(R (R Z7759 u118 118) u119 119),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97),Z3677,(R Z7765 u119 119),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81) u97 97)⟩,⟨Z1168,Z5056,Z1168,Z1168⟩,⟨Z1977,Z6120,Z1977,Z1977⟩,⟨(R Z2757 u50 50),Z7007,(R Z2757 u50 50),(R Z2757 u50 50)⟩⟩,⟨⟨(R Z323 u3 3),Z3862,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1390,Z5427,Z1390,Z1390⟩,⟨(R Z2185 u74 74),(R Z6553 u119 119),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3046,(R Z7138 u41 41),Z3046,Z3046⟩⟩,⟨⟨(R Z562 u67 67),Z4283,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1560 96),Z5662,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u101 Z2335 101),Z6729,(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨Z3253,(R Z7325 u41 41),Z3253,Z3253⟩⟩,⟨⟨(R u82 (R Z931 u81 81) 82),Z4683,(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨(R (R Z1791 u3 3) u51 51),Z5837,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u112 Z2481 112),(R Z6868 u41 41),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3436,Z7604,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z178,Z3759,(R Z7792 u119 119),Z178⟩,⟨(R u32 Z1219 32),Z5225,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2030,(R (R Z6206 u41 41) u74 74),Z2030,Z2030⟩,⟨Z2866,(R Z7032 u119 119),Z2866,Z2866⟩⟩,⟨⟨Z366,Z3983,Z366,Z366⟩,⟨Z1410,Z5507,Z1410,Z1410⟩,⟨Z2225,(R Z6586 u119 119),Z2225,Z2225⟩,⟨Z3087,Z7161,Z3087,Z3087⟩⟩,⟨⟨(R u77 Z650 77),Z4375,(R u77 Z650 77),(R u77 Z650 77)⟩,⟨(R u96 Z1606 96),Z5707,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2364 48),(R Z6755 u74 74),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3317,(R Z7357 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z4742,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨Z1839,Z5870,Z1839,Z1839⟩,⟨(R u113 Z2551 113),Z6899,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3509,Z7688,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3810,(R Z7831 u41 41),(R u21 (R u1 Z200 1) 21)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5332,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2073 112),Z6288,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2946,Z7059,Z2946,Z2946⟩⟩,⟨⟨(R u77 (R u65 Z449 65) 77),Z4055,(R u77 (R u65 Z449 65) 77),(R u77 (R u65 Z449 65) 77)⟩,⟨(R u96 Z1452 96),Z5545,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2242,(R Z6650 u41 41),Z2242,Z2242⟩,⟨(R Z3131 u57 57),(R Z7226 u74 74),(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R u77 Z706 77),Z4507,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u96 Z1653 96),Z5749,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2406 48),Z6808,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3339,(R Z7384 u119 119),Z3339,Z3339⟩⟩,⟨⟨(R u82 Z1027 82),Z4819,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1859,(R Z6004 u41 41),Z1859,Z1859⟩,⟨Z2648,Z6930,Z2648,Z2648⟩,⟨Z3555,(R (R Z7714 u41 41) u119 119),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z291,Z3830,Z291,Z291⟩,⟨(R u82 Z1335 82),Z5381,(R u82 Z1335 82),(R u82 Z1335 82)⟩,⟨Z2153,(R Z6508 u41 41),Z2153,Z2153⟩,⟨Z2999,Z7106,Z2999,Z2999⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4175,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R Z1514 u85 85),Z5580,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u112 Z2285 112),(R Z6700 u119 119),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3176,(R Z7259 u74 74),Z3176,Z3176⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4607,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1751,Z5788,Z1751,Z1751⟩,⟨Z2453,Z6839,Z2453,Z2453⟩,⟨Z3393,Z7586,Z3393,Z3393⟩⟩,⟨⟨(R u21 Z1099 21),Z4942,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 (R (R Z1923 u69 69) u97 97) 101),(R Z6076 u41 41),(R u101 (R (R Z1923 u69 69) u97 97) 101),(R u101 (R (R Z1923 u69 69) u97 97) 101)⟩,⟨Z2680,Z6989,Z2680,Z2680⟩,⟨Z3639,Z7739,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3688,(R (R Z7778 u41 41) u119 119),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R Z1196 u85 85) u119 119),Z5101,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R Z1998 u37 37),Z6146,(R Z1998 u37 37),(R Z1998 u37 37)⟩,⟨Z2795,(R (R Z7018 u41 41) u119 119),Z2795,Z2795⟩⟩,⟨⟨Z336,Z3869,Z336,Z336⟩,⟨Z1398,Z5455,Z1398,Z1398⟩,⟨Z2189,Z6565,Z2189,Z2189⟩,⟨Z3050,Z7142,Z3050,Z3050⟩⟩,⟨⟨Z567,Z4307,Z567,Z567⟩,⟨(R u32 Z1578 32),Z5679,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u77 Z2340 77),Z6735,(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3260,Z7329,Z3260,Z3260⟩⟩,⟨⟨Z936,Z4699,Z936,Z936⟩,⟨Z1808,Z5852,Z1808,Z1808⟩,⟨(R u112 Z2485 112),(R Z6877 u118 118),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3452,(R Z7615 u41 41),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z182,Z3764,(R (R Z7819 u41 41) u119 119),Z182⟩,⟨(R u96 Z1235 96),Z5241,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2044 48),(R (R Z6218 u74 74) u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2892 u118 118),(R Z7040 u74 74),(R Z2892 u118 118),(R Z2892 u118 118)⟩⟩,⟨⟨Z380,Z3999,Z380,Z380⟩,⟨(R u32 Z1419 32),Z5524,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2229,Z6600,Z2229,Z2229⟩,⟨Z3100,(R Z7165 u118 118),Z3100,Z3100⟩⟩,⟨⟨(R u77 Z657 77),Z4391,(R u77 Z657 77),(R u77 Z657 77)⟩,⟨(R u32 Z1633 32),Z5723,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2378 112),(R Z6763 u74 74),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3321,Z7361,Z3321,Z3321⟩⟩,⟨⟨Z995,Z4760,Z995,Z995⟩,⟨Z1845,(R Z5934 u118 118),Z1845,Z1845⟩,⟨(R u113 (R u82 Z2558 82) 113),(R Z6908 u74 74),(R u113 (R u82 Z2558 82) 113),(R u113 (R u82 Z2558 82) 113)⟩,⟨Z3515,(R Z7693 u119 119),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z262,Z3816,(R Z7836 u118 118),Z262⟩,⟨(R Z1301 u81 81),Z5337,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2113,Z6416,Z2113,Z2113⟩,⟨(R (R Z2968 u50 50) u57 57),Z7065,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z472,Z4095,Z472,Z472⟩,⟨Z1466,Z5557,Z1466,Z1466⟩,⟨(R u48 Z2253 48),(R Z6660 u119 119),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3146,(R Z7242 u74 74),Z3146,Z3146⟩⟩,⟨⟨Z742,Z4535,Z742,Z742⟩,⟨(R u96 Z1657 96),Z5760,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2410 48),Z6815,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3353,(R Z7390 u118 118),Z3353,Z3353⟩⟩,⟨⟨(R u82 Z1031 82),Z4848,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨Z1867,(R Z6012 u118 118),Z1867,Z1867⟩,⟨(R (R Z2652 u50 50) u51 51),Z6962,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3561,(R Z7719 u119 119),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3847,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u82 Z1342 82),Z5405,(R u82 Z1342 82),(R u82 Z1342 82)⟩,⟨(R Z2157 u41 41),(R Z6520 u119 119),(R Z2157 u41 41),(R Z2157 u41 41)⟩,⟨Z3018,Z7122,Z3018,Z3018⟩⟩,⟨⟨Z539,Z4199,Z539,Z539⟩,⟨(R u32 Z1532 32),Z5585,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R (R Z2316 u37 37) u41 41),Z6713,(R (R Z2316 u37 37) u41 41),(R (R Z2316 u37 37) u41 41)⟩,⟨Z3190,(R (R (R Z7273 u41 41) u74 74) u118 118),Z3190,Z3190⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4623,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1757,Z5815,Z1757,Z1757⟩,⟨(R u48 Z2462 48),(R Z6844 u119 119),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3399,Z7591,Z3399,Z3399⟩⟩,⟨⟨(R u82 Z1133 82),Z4977,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R Z1945 u37 37),(R Z6084 u118 118),(R Z1945 u37 37),(R Z1945 u37 37)⟩,⟨(R u49 (R u21 Z2688 21) 49),(R Z6994 u41 41),(R u49 (R u21 Z2688 21) 49),(R u49 (R u21 Z2688 21) 49)⟩,⟨Z3645,(R (R Z7750 u41 41) u119 119),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3716,(R Z7782 u118 118),Z158⟩,⟨(R (R Z1200 u85 85) u119 119),Z5137,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u101 Z2004 101),(R Z6154 u119 119),(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨(R Z2809 u51 51),(R Z7023 u119 119),(R Z2809 u51 51),(R Z2809 u51 51)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z3873,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1402,Z5473,Z1402,Z1402⟩,⟨(R Z2210 u41 41),(R Z6573 u41 41),(R Z2210 u41 41),(R Z2210 u41 41)⟩,⟨Z3066,(R (R Z7153 u41 41) u118 118),Z3066,Z3066⟩⟩,⟨⟨(R Z612 u74 74),Z4331,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u32 Z1582 32),Z5692,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2350 48),(R Z6741 u41 41),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7344,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4715,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1815 u67 67) u97 97),Z5861,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u113 Z2506 113),Z6888,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3462,Z7622,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z186,Z3771,(R (R (R Z7823 u41 41) u118 118) u119 119),Z186⟩,⟨(R u96 Z1242 96),Z5269,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2050 48),(R Z6232 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2928 113),(R (R Z7046 u41 41) u74 74),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z400,Z4019,Z400,Z400⟩,⟨(R u32 Z1431 32),Z5533,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2233,(R (R Z6636 u41 41) u118 118),Z2233,Z2233⟩,⟨Z3105,Z7171,Z3105,Z3105⟩⟩,⟨⟨(R u77 (R Z666 u69 69) 77),Z4407,(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨(R u96 Z1645 96),Z5728,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2388 112),Z6770,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3325,(R Z7366 u119 119),Z3325,Z3325⟩⟩,⟨⟨Z1014,Z4774,Z1014,Z1014⟩,⟨Z1850,Z5960,Z1850,Z1850⟩,⟨(R u113 Z2615 113),Z6919,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3522,(R Z7698 u41 41),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3821,(R Z7851 u119 119),(R Z270 u2 2)⟩,⟨(R Z1306 u81 81),Z5359,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2125,(R Z6432 u118 118),Z2125,Z2125⟩,⟨Z2988,Z7097,Z2988,Z2988⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4111,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨(R u21 Z1484 21),Z5563,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2261 48),(R (R Z6674 u118 118) u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3154,(R Z7248 u74 74),Z3154,Z3154⟩⟩,⟨⟨(R Z748 u13 13),Z4559,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨Z1712,Z5776,Z1712,Z1712⟩,⟨(R u112 Z2430 112),Z6830,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3372,(R Z7394 u119 119),Z3372,Z3372⟩⟩,⟨⟨(R u21 Z1057 21),Z4875,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u101 Z1899 101),Z6028,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2671,Z6969,Z2671,Z2671⟩,⟨Z3613,(R Z7727 u119 119),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z299,Z3853,Z299,Z299⟩,⟨Z1360,Z5411,Z1360,Z1360⟩,⟨Z2165,Z6536,Z2165,Z2165⟩,⟨(R (R Z3025 u51 51) u57 57),Z7128,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z545,Z4239,Z545,Z545⟩,⟨(R u96 Z1546 96),Z5606,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R (R (R Z2320 u13 13) u37 37) u41 41),Z6720,(R (R (R Z2320 u13 13) u37 37) u41 41),(R (R (R Z2320 u13 13) u37 37) u41 41)⟩,⟨(R Z3208 u118 118),(R (R Z7279 u74 74) u119 119),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u82 Z921 82),Z4639,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R Z1762 u97 97),Z5826,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u112 Z2473 112),(R Z6851 u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3420,Z7595,Z3420,Z3420⟩⟩,⟨⟨(R u21 Z1149 21),Z5001,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u101 Z1951 101),Z6092,(R u101 Z1951 101),(R u101 Z1951 101)⟩,⟨(R u113 (R u101 Z2724 101) 113),Z6998,(R u113 (R u101 Z2724 101) 113),(R u113 (R u101 Z2724 101) 113)⟩,⟨Z3652,(R Z7755 u119 119),Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3737,(R Z7788 u118 118),(R (R Z162 u2 2) u3 3)⟩,⟨(R u32 Z1210 32),Z5191,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u101 Z2016 101),Z6168,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨Z2841,(R (R Z7027 u118 118) u119 119),Z2841,Z2841⟩⟩,⟨⟨Z354,Z3878,Z354,Z354⟩,⟨Z1406,Z5487,Z1406,Z1406⟩,⟨Z2218,Z6578,Z2218,Z2218⟩,⟨Z3080,(R Z7157 u41 41),Z3080,Z3080⟩⟩,⟨⟨(R Z617 u74 74),Z4355,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u96 Z1602 96),Z5701,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2360 48),Z6747,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7349 u119 119),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z971,Z4731,Z971,Z971⟩,⟨Z1822,Z5866,Z1822,Z1822⟩,⟨(R u113 Z2512 113),(R Z6894 u41 41),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3501,(R Z7627 u119 119),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3794,(R (R Z7827 u41 41) u119 119),(R Z190 u67 67)⟩,⟨Z1254,Z5309,Z1254,Z1254⟩,⟨(R u112 Z2065 112),Z6272,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2936 113),(R Z7051 u74 74),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z405,Z4035,Z405,Z405⟩,⟨(R u96 Z1445 96),Z5539,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2238,(R (R Z6640 u41 41) u119 119),Z2238,Z2238⟩,⟨Z3121,(R Z7218 u74 74),Z3121,Z3121⟩⟩,⟨⟨Z671,Z4455,Z671,Z671⟩,⟨(R u96 Z1649 96),Z5744,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2402 48),Z6776,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3331,(R (R Z7379 u41 41) u119 119),Z3331,Z3331⟩⟩,⟨⟨(R u82 Z1018 82),Z4807,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1854,Z5994,Z1854,Z1854⟩,⟨Z2628,(R Z6925 u41 41),Z2628,Z2628⟩,⟨Z3528,Z7702,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z287,Z3826,Z287,Z287⟩,⟨Z1317,Z5371,Z1317,Z1317⟩,⟨(R Z2134 u97 97),Z6444,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z2995,(R Z7102 u118 118),Z2995,Z2995⟩⟩,⟨⟨Z518,Z4135,Z518,Z518⟩,⟨(R u77 Z1504 77),Z5574,(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨(R u112 Z2275 112),(R Z6688 u118 118),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3158,(R (R Z7253 u74 74) u119 119),Z3158,Z3158⟩⟩,⟨⟨(R u77 Z765 77),Z4583,(R u77 Z765 77),(R u77 Z765 77)⟩,⟨(R (R Z1736 u2 2) u50 50),Z5782,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u112 Z2434 112),(R Z6835 u119 119),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3384,(R Z7581 u41 41),Z3384,Z3384⟩⟩,⟨⟨(R u21 (R Z1065 u17 17) 21),Z4912,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨(R u101 (R Z1918 u97 97) 101),Z6040,(R u101 (R Z1918 u97 97) 101),(R u101 (R Z1918 u97 97) 101)⟩,⟨Z2676,(R Z6985 u41 41),Z2676,Z2676⟩,⟨Z3619,Z7735,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z309,Z3858,Z309,Z309⟩,⟨Z1380,Z5416,Z1380,Z1380⟩,⟨Z2176,(R Z6544 u41 41),Z2176,Z2176⟩,⟨Z3041,(R Z7133 u119 119),Z3041,Z3041⟩⟩,⟨⟨Z554,Z4259,Z554,Z554⟩,⟨(R u96 Z1556 96),Z5655,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u101 Z2329 101),Z6725,(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨Z3223,(R (R Z7289 u74 74) u119 119),Z3223,Z3223⟩⟩,⟨⟨(R u82 Z926 82),Z4663,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨(R Z1786 u51 51),Z5832,(R Z1786 u51 51),(R Z1786 u51 51)⟩,⟨(R u112 Z2477 112),(R (R Z6864 u41 41) u118 118),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3428,(R Z7600 u118 118),Z3428,Z3428⟩⟩,⟨⟨(R u21 Z1161 21),Z5043,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u101 Z1959 101),(R Z6102 u74 74),(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨Z2750,Z7003,Z2750,Z2750⟩,⟨Z3658,(R Z7761 u118 118),Z3658,Z3658⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38447 ok38447)
